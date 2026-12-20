//! The pinned line reader bundle, behind the reader seam.
//!
//! Core verifies a local bundle against compiled-in SHA-256 pins, turns the
//! grouped line ink from `line_input` into the bundle's 512x256 tensor,
//! greedily step-decodes LaTeX through a small session trait, and maps the
//! per-token softmax confidences onto a line [`Read`]. A session failure, a
//! degenerate decode, missing confidence or a low minimum probability all
//! stay grey: only a confident transcript reaches the exact checker, in the
//! declared LaTeX format. No ONNX Runtime lives here; tests fake the trait.
//!
//! Alongside each chosen token the decode keeps the runner-up token and
//! its probability. From those, at contested positions, it builds a
//! small bounded set of alternative transcripts
//! ([`Detailed::alternatives`], at most four): forced-runner-up
//! continuations that re-decode the suffix after one contested token,
//! plus single-token substitutions at positions where the runner-up was
//! itself plausible ([`ALT_RUNNER_MIN`]). A sure read carries them to
//! the checker agreement check in `reader.rs`, so a line is shown right
//! or wrong only when every plausible reading gets the same verdict.

use crate::line_input::Input;
use crate::reader::{Confidence, LineReader, Read, Span};
use crate::transcript::TextFormat;
use std::path::{Component, Path, PathBuf};

pub const TARGET_W: usize = 512;
pub const TARGET_H: usize = 256;
pub const VOCAB: usize = 710;
pub const BOS: i64 = 0;
pub const PAD: i64 = 1;
pub const EOS: i64 = 2;
pub const UNK: i64 = 3;
pub const MAX_TOKENS: usize = 128;
const MAX_REPEAT: usize = 16;
/// Raw minimum-token-probability bound for a readable line. The bundle was
/// trained with label smoothing, which caps raw probabilities well below
/// one; 0.90 is the measured operating point for this bundle.
pub const READABLE_BOUND: f64 = 0.90;
/// Lowest runner-up probability at which substituting the runner-up token
/// for the chosen one counts as a plausible alternative reading of the
/// line. On a sure line every chosen token already has probability at
/// least [`READABLE_BOUND`], so a runner-up at or above this floor is a
/// genuinely contested position, not background probability mass.
pub const ALT_RUNNER_MIN: f64 = 0.03;
/// Lowest seed runner-up probability for a forced continuation: replace
/// the contested token, then re-decode the suffix greedily. The seed
/// floor is lower than [`ALT_RUNNER_MIN`] because the continuation as a
/// whole must still detokenize to a complete, distinct line; at most
/// three seeds (the most plausible positions) are continued.
pub const CONTINUATION_RUNNER_MIN: f64 = 0.04;
const MAX_CONTINUATION_SEEDS: usize = 3;
/// Platt calibration fitted on held-out generated rows for the previous
/// bundle (same architecture and tokenizer); not refitted. It only
/// reports a calibrated correctness probability; the gate below
/// compares the raw minimum with the verified calibration bound, or with
/// [`READABLE_BOUND`] when no calibration is supplied.
pub const PLATT_SLOPE: f64 = 0.913646;
pub const PLATT_INTERCEPT: f64 = -0.895486;
const MEAN: f32 = 0.7931;
const STD: f32 = 0.1738;
const PAD_VALUE: f32 = (0.0 - MEAN) / STD;
const MIN_CONTRAST: i32 = 56;
const MIN_INK: usize = 48;
const MIN_EXTENT: i32 = 12;
const MAX_RULE_THICK: i32 = 14;
const MIN_RULE_ASPECT: i32 = 20;
pub const CROSS_LEN: usize = 8 * 16 * 512 * 24;
pub const SELF_LEN: usize = 8 * 16 * 24;

/// Compiled-in pins for the one supported bundle. Anything else is refused,
/// so a foreign or altered bundle simply leaves every line grey.
pub const PINNED: [(&str, &str); 4] = [
    ("config.json", "52579f0f77838a20f0b33c51993cb3019ab50333271c01d9bad59dd665a27213"),
    ("decoder_step_int8.onnx", "29396d2ebd6b5c42fc03d04aef71cde1079c0ce6b425a8237b8a27200986c6df"),
    ("encoder_int8.onnx", "a323e9f5ceeb68d4602cf11605a42a4abd31331dd6bcd7a23a12885513410aaf"),
    ("tokenizer.json", "3218172b62f33d8e13d115c31f3aaea7d1df9eaf660d073cf2244c8efb0d4669"),
];
pub const ENCODER_FILE: &str = "encoder_int8.onnx";
pub const DECODER_FILE: &str = "decoder_step_int8.onnx";
pub const TOKENIZER_FILE: &str = "tokenizer.json";
pub const CONFIG_FILE: &str = "config.json";
pub const MANIFEST_FILE: &str = "MANIFEST.json";
pub const CALIBRATION_FILE: &str = "tablet-reading-calibration.json";
/// Compiled pin for the one supported calibration file, if any. A bundle
/// that carries a calibration file must match this digest and list it in
/// its manifest; a modified file refuses to load. Bundles without the file
/// fall back to [`READABLE_BOUND`].
///
/// No calibration has been fitted for the pinned bundle yet. The previous
/// bundle's file (sha256 `cc33ddf1…`) is stamped for digest `3200bce7…`,
/// so it could only ever refuse every line here; with no pin, a bundle
/// that still carries it fails to load with a calibration mismatch
/// instead of loading and leaving every line grey. Refit a calibration
/// for this digest, then pin its file here.
pub const CALIBRATION_SHA256: Option<&str> = None;
/// Hard floor for any file-supplied confidence gate. The pinned
/// calibration file's own threshold equals [`READABLE_BOUND`], so this
/// floor never weakens the genuine calibration; it only stops a crafted
/// file from lowering the gate toward zero. Calibration may tighten the
/// gate past the floor, never loosen it below the compiled bound.
pub const CALIBRATION_FLOOR: f64 = READABLE_BOUND;

/// Resource caps for bundle files. The SHA-256 pins above are the
/// authority on content; these caps only stop an oversized offer or
/// installed file from exhausting storage while staging or memory
/// while loading. They claim no measured genuine size: each cap is
/// generous headroom over what the file's role in code allows (a
/// 710-entry tokenizer table, small JSON documents, int8 line-reader
/// models), and anything past a cap is refused whole.
pub const MAX_MODEL_FILE_BYTES: u64 = 128 * 1024 * 1024;
pub const MAX_TOKENIZER_FILE_BYTES: u64 = 4 * 1024 * 1024;
pub const MAX_JSON_FILE_BYTES: u64 = 1024 * 1024;
/// Cap on the whole staged bundle: the candidate files' caps summed.
pub const MAX_BUNDLE_BYTES: u64 =
    2 * MAX_MODEL_FILE_BYTES + MAX_TOKENIZER_FILE_BYTES + 3 * MAX_JSON_FILE_BYTES;

fn file_byte_limit(name: &str) -> u64 {
    match name {
        ENCODER_FILE | DECODER_FILE => MAX_MODEL_FILE_BYTES,
        TOKENIZER_FILE => MAX_TOKENIZER_FILE_BYTES,
        _ => MAX_JSON_FILE_BYTES,
    }
}

/// The bundle digest: SHA-256 over `name:sha256\n` lines in name order.
pub fn bundle_digest() -> String {
    let mut text = String::new();
    let mut names: Vec<&str> = PINNED.iter().map(|(n, _)| *n).collect();
    names.sort_unstable();
    for name in names {
        let hash = PINNED.iter().find(|(n, _)| *n == name).expect("pinned").1;
        text.push_str(&format!("{name}:{hash}\n"));
    }
    sha256_hex(text.as_bytes())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BundleError {
    Missing(&'static str),
    Mismatch(&'static str),
    /// A file past its byte cap. Definite invalidity: the pinned
    /// digest cannot belong to a file this large under the caps.
    Oversized(&'static str),
    BadManifest,
    BadConfig,
    BadTokenizer,
    /// Indeterminate: the file could not be read, so its validity is
    /// unknown. Callers must not treat this as definite invalidity.
    Io,
}

/// Serializes bundle loads against the provisioning transaction.
/// Overlapping provisioning calls (for example after an Activity is
/// recreated while its provisioning thread still runs) queue here
/// instead of sharing the staging and set-aside paths.
static INSTALL_LOCK: std::sync::OnceLock<std::sync::Mutex<()>> = std::sync::OnceLock::new();

fn install_lock() -> std::sync::MutexGuard<'static, ()> {
    INSTALL_LOCK
        .get_or_init(|| std::sync::Mutex::new(()))
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Runs `f` while holding the bundle provisioning lock so filesystem
/// swaps and deletions cannot interleave with bundle verification or open.
pub fn with_install_lock<T>(f: impl FnOnce() -> T) -> T {
    let _guard = install_lock();
    f()
}

#[derive(Debug, PartialEq, Eq)]
enum BoundedError {
    Io,
    Oversized,
}

/// Streams a file's SHA-256 in fixed chunks, refusing past `limit`
/// without ever holding the file in memory.
fn sha256_file_bounded(path: &Path, limit: u64) -> Result<String, BoundedError> {
    use std::io::Read as _;
    let mut file = std::fs::File::open(path).map_err(|_| BoundedError::Io)?;
    let mut hasher = Sha256::new();
    let mut buffer = [0u8; 8192];
    let mut total: u64 = 0;
    loop {
        let read = file.read(&mut buffer).map_err(|_| BoundedError::Io)?;
        if read == 0 {
            break;
        }
        total = total.saturating_add(read as u64);
        if total > limit {
            return Err(BoundedError::Oversized);
        }
        hasher.update(&buffer[..read]);
    }
    Ok(hasher.finalize())
}

/// Reads a whole small file, refusing past `limit` before the excess
/// is ever appended, so memory stays within the cap plus one chunk.
fn read_bounded(path: &Path, limit: u64) -> Result<Vec<u8>, BoundedError> {
    use std::io::Read as _;
    let mut file = std::fs::File::open(path).map_err(|_| BoundedError::Io)?;
    let mut out = Vec::new();
    let mut buffer = [0u8; 8192];
    loop {
        let read = file.read(&mut buffer).map_err(|_| BoundedError::Io)?;
        if read == 0 {
            break;
        }
        if out.len() as u64 + read as u64 > limit {
            return Err(BoundedError::Oversized);
        }
        out.extend_from_slice(&buffer[..read]);
    }
    Ok(out)
}

fn map_bounded(error: BoundedError, name: &'static str) -> BundleError {
    match error {
        BoundedError::Io => BundleError::Io,
        BoundedError::Oversized => BundleError::Oversized(name),
    }
}

/// Reads a bundle text file within its cap. Invalid UTF-8 is definite
/// invalidity (`bad`); a failed read stays indeterminate (`Io`).
fn read_bounded_string(path: &Path, name: &'static str, bad: BundleError) -> Result<String, BundleError> {
    let bytes = read_bounded(path, file_byte_limit(name)).map_err(|e| map_bounded(e, name))?;
    String::from_utf8(bytes).map_err(|_| bad)
}

/// A verified bundle: tokenizer table plus the model identity. File paths
/// stay with the shell session; core only needs the words and the digest.
#[derive(Clone, Debug, PartialEq)]
pub struct Bundle {
    pub id_to_token: Vec<String>,
    pub digest: String,
}

impl Bundle {
    pub fn load(dir: &Path) -> Result<Bundle, BundleError> {
        let _guard = install_lock();
        Self::load_inner(dir)
    }

    /// Loads `dir` and invokes `f` while continuously holding the provisioning
    /// lock so `Session::open` and calibration reads cannot TOCTOU-race a
    /// concurrent `install_bundle` or deletion.
    pub fn load_with<T>(dir: &Path, f: impl FnOnce(Bundle) -> Result<T, String>) -> Result<T, String> {
        let _guard = install_lock();
        let bundle = Self::load_inner(dir).map_err(|e| format!("bundle refused: {e:?}"))?;
        f(bundle)
    }

    /// The loader without the provisioning lock, for validation inside
    /// the transaction that already holds it. Every file is read
    /// within its byte cap: oversized files are refused from metadata
    /// before a byte is read and again while streaming, so neither
    /// storage nor memory follows an oversized file. A file that
    /// cannot be read reports `Io` (indeterminate), never a definite
    /// verdict the caller could act on by deleting a fallback.
    fn load_inner(dir: &Path) -> Result<Bundle, BundleError> {
        for (name, want) in PINNED {
            let path = dir.join(name);
            match std::fs::metadata(&path) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Err(BundleError::Missing(name)),
                Err(_) => return Err(BundleError::Io),
                Ok(m) if !m.is_file() => return Err(BundleError::Missing(name)),
                Ok(m) if m.len() > file_byte_limit(name) => return Err(BundleError::Oversized(name)),
                _ => {}
            }
            let got = sha256_file_bounded(&path, file_byte_limit(name)).map_err(|e| map_bounded(e, name))?;
            if got != want {
                return Err(BundleError::Mismatch(name));
            }
        }
        let manifest_path = dir.join(MANIFEST_FILE);
        match std::fs::metadata(&manifest_path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Err(BundleError::Missing(MANIFEST_FILE)),
            Err(_) => return Err(BundleError::Io),
            Ok(m) if !m.is_file() => return Err(BundleError::Missing(MANIFEST_FILE)),
            Ok(m) if m.len() > file_byte_limit(MANIFEST_FILE) => return Err(BundleError::Oversized(MANIFEST_FILE)),
            _ => {}
        }
        let text = read_bounded_string(&manifest_path, MANIFEST_FILE, BundleError::BadManifest)?;
        let value: serde_json::Value = serde_json::from_str(&text).map_err(|_| BundleError::BadManifest)?;
        let files = value.get("files").and_then(|f| f.as_object()).ok_or(BundleError::BadManifest)?;
        for (name, want) in PINNED {
            let got = files.get(name).and_then(|f| f.get("sha256")).and_then(|s| s.as_str());
            if got != Some(want) {
                return Err(BundleError::BadManifest);
            }
        }
        let calib_path = dir.join(CALIBRATION_FILE);
        let calib_sha = match std::fs::metadata(&calib_path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(_) => return Err(BundleError::Io),
            Ok(m) if !m.is_file() => None,
            Ok(m) if m.len() > file_byte_limit(CALIBRATION_FILE) => return Err(BundleError::Oversized(CALIBRATION_FILE)),
            Ok(_) => Some(
                sha256_file_bounded(&calib_path, file_byte_limit(CALIBRATION_FILE))
                    .map_err(|e| map_bounded(e, CALIBRATION_FILE))?,
            ),
        };
        let manifest_calib = files.get(CALIBRATION_FILE).and_then(|f| f.get("sha256")).and_then(|s| s.as_str());
        calibration_coverage(calib_sha.as_deref(), manifest_calib)?;
        let config_text = read_bounded_string(&dir.join(CONFIG_FILE), CONFIG_FILE, BundleError::BadConfig)?;
        let config: serde_json::Value = serde_json::from_str(&config_text).map_err(|_| BundleError::BadConfig)?;
        let dec = config.get("decoder").ok_or(BundleError::BadConfig)?;
        let ok = config.get("image_width").and_then(|v| v.as_u64()) == Some(TARGET_W as u64)
            && config.get("image_height").and_then(|v| v.as_u64()) == Some(TARGET_H as u64)
            && dec.get("vocab_size").and_then(|v| v.as_u64()) == Some(VOCAB as u64)
            && dec.get("bos_token_id").and_then(|v| v.as_i64()) == Some(BOS)
            && dec.get("eos_token_id").and_then(|v| v.as_i64()) == Some(EOS);
        if !ok {
            return Err(BundleError::BadConfig);
        }
        let tok_text = read_bounded_string(&dir.join(TOKENIZER_FILE), TOKENIZER_FILE, BundleError::BadTokenizer)?;
        let id_to_token = parse_tokenizer(&tok_text).ok_or(BundleError::BadTokenizer)?;
        Ok(Bundle { id_to_token, digest: bundle_digest() })
    }

    /// A reader version derived from the bundle digest, so cached reads and
    /// proofs never survive a model change.
    pub fn version(&self) -> u32 {
        let head = &self.digest[..8];
        u32::from_str_radix(head, 16).unwrap_or(1)
    }
}

/// What a bundle install did. `NoSource` still runs crash recovery, so a
/// bundle set aside by an interrupted swap is put back even when no new
/// import was offered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstallOutcome {
    NoSource,
    Installed,
}

/// Why a bundle install refused or failed. A refusal always leaves the
/// previously installed bundle in place, and the offered source is never
/// modified, so completing or fixing it and retrying can still succeed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InstallError {
    /// The staged copy failed the authoritative bundle checks.
    Refused(BundleError),
    /// Staging or the swap itself failed. The previous bundle was put
    /// back, or stays set aside for the next attempt to recover.
    Io,
    /// The source and install paths do not name distinct directories.
    InvalidPath,
}

fn required_files() -> Vec<&'static str> {
    let mut names: Vec<&'static str> = PINNED.iter().map(|(n, _)| *n).collect();
    names.push(MANIFEST_FILE);
    names
}

fn candidate_files() -> Vec<&'static str> {
    let mut names = required_files();
    names.push(CALIBRATION_FILE);
    names
}

/// Installs an offered reader bundle over `dst`, or keeps what is there.
///
/// The transaction is serialized in core, so overlapping callers queue
/// instead of sharing the staging paths. Caller paths are resolved
/// (symlinks, `.`/`..`, relative forms) and refused with
/// [`InstallError::InvalidPath`] before anything is mutated whenever the
/// source aliases or nests with the installed, staging or set-aside
/// directories, so recovery can never sweep the offer itself. Offered
/// files past their byte caps are refused whole before a byte is copied
/// and again while copying. The offer is then staged beside `dst`,
/// synced, and verified with the loader exactly as it will verify it
/// again; only then does it replace the installed bundle, by renaming
/// the old one aside, the staged one into place, and finally sweeping
/// the old one. A partial or corrupt offer is refused whole and the last
/// working bundle stays installed, so a later retry with a completed
/// offer still works. An interrupted swap is settled on the next call
/// before anything else: a bundle set aside with nothing installed is
/// restored, and leftover staging is swept. When validation cannot
/// complete (`BundleError::Io`, indeterminate), recovery preserves both
/// bundles untouched for the next attempt instead of deleting the
/// set-aside fallback. Only `dst` and its `.tmp`/`.old` siblings are ever
/// touched; `src` is read only, and notes beside the bundle are never
/// removed. Shells pass the paths in and out of this function; the
/// provisioning behaviour lives here.
pub fn install_bundle(src: Option<&Path>, dst: &Path) -> Result<InstallOutcome, InstallError> {
    install_bundle_with(src, dst, &|dir| Bundle::load_inner(dir).map(|_| ()))
}

fn staging_paths(dst: &Path) -> Result<(PathBuf, PathBuf, PathBuf), InstallError> {
    let name = dst
        .file_name()
        .ok_or(InstallError::InvalidPath)?
        .to_string_lossy()
        .into_owned();
    if name.is_empty() {
        return Err(InstallError::InvalidPath);
    }
    let parent = dst.parent().map(Path::to_path_buf).unwrap_or_default();
    let sibling = |suffix: &str| {
        let mut path = parent.clone();
        path.push(format!("{name}{suffix}"));
        path
    };
    let tmp = sibling(".tmp");
    let old = sibling(".old");
    Ok((parent, tmp, old))
}

/// Removes one staging path and nothing else. Symlinks are unlinked,
/// never followed, so a stray link cannot turn cleanup into deleting
/// the notes beside the bundle.
fn remove_all(path: &Path) {
    let metadata = match std::fs::symlink_metadata(path) {
        Ok(metadata) => metadata,
        Err(_) => return,
    };
    if metadata.is_dir() {
        if let Ok(entries) = std::fs::read_dir(path) {
            for entry in entries.flatten() {
                remove_all(&entry.path());
            }
        }
        let _ = std::fs::remove_dir(path);
    } else {
        let _ = std::fs::remove_file(path);
    }
}

fn sync_dir(path: &Path) {
    if path.as_os_str().is_empty() {
        return;
    }
    if let Ok(dir) = std::fs::File::open(path) {
        let _ = dir.sync_all();
    }
}

#[derive(Debug, PartialEq, Eq)]
enum StageError {
    Io,
    Oversized,
}

/// Copies one offered file into staging within `limit` (and the
/// remaining whole-bundle `budget`), refusing the moment either cap
/// is passed. The excess chunk is never written, so staging never
/// holds more than the caps even when the source grows mid-copy.
/// Returns the bytes copied.
fn stage_file_bounded(from: &Path, to: &Path, limit: u64, budget: u64) -> Result<u64, StageError> {
    use std::io::Read as _;
    use std::io::Write;
    let mut input = std::fs::File::open(from).map_err(|_| StageError::Io)?;
    let mut output = std::fs::File::create(to).map_err(|_| StageError::Io)?;
    let mut buffer = [0u8; 8192];
    let mut copied: u64 = 0;
    loop {
        let read = input.read(&mut buffer).map_err(|_| StageError::Io)?;
        if read == 0 {
            break;
        }
        copied = copied.saturating_add(read as u64);
        if copied > limit || copied > budget {
            return Err(StageError::Oversized);
        }
        output.write_all(&buffer[..read]).map_err(|_| StageError::Io)?;
    }
    output.sync_all().map_err(|_| StageError::Io)?;
    Ok(copied)
}

/// Resolves a caller path to the directory it finally names: made
/// absolute, then walked component by component, canonicalizing each
/// existing prefix so symlinks and `..` after a symlink follow the
/// filesystem's own meaning. A path through a broken symlink cannot
/// be resolved and is refused rather than guessed at.
fn resolved_path(path: &Path) -> Result<PathBuf, InstallError> {
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().map_err(|_| InstallError::InvalidPath)?.join(path)
    };
    let mut current = PathBuf::new();
    for component in absolute.components() {
        match component {
            Component::RootDir => current.push("/"),
            Component::Prefix(prefix) => current.push(prefix.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                current.pop();
            }
            Component::Normal(name) => {
                current.push(name);
                if std::fs::symlink_metadata(&current).is_ok() {
                    current = std::fs::canonicalize(&current).map_err(|_| InstallError::InvalidPath)?;
                }
            }
        }
    }
    Ok(current)
}

fn paths_overlap(a: &Path, b: &Path) -> bool {
    a == b || a.starts_with(b) || b.starts_with(a)
}

/// Refuses aliased caller paths before any mutation. The source must
/// not name, contain or live inside the installed, staging or
/// set-aside directories (under the resolved names), those three must
/// not alias each other, none of them may itself be a symlink, and no
/// symlinked bundle file in the source may name a protected
/// directory: recovery renames and sweeps these paths, so an alias
/// there could turn cleanup into deleting the offer or a note.
/// Symlinked bundle files naming harmless places are refused later,
/// before copying, once recovery has settled.
fn check_path_aliases(src: Option<&Path>, dst: &Path, tmp: &Path, old: &Path) -> Result<(), InstallError> {
    for path in [dst, tmp, old] {
        if let Ok(metadata) = std::fs::symlink_metadata(path) {
            if metadata.file_type().is_symlink() {
                return Err(InstallError::InvalidPath);
            }
        }
    }
    let resolved_dst = resolved_path(dst)?;
    let resolved_tmp = resolved_path(tmp)?;
    let resolved_old = resolved_path(old)?;
    let protected = [&resolved_dst, &resolved_tmp, &resolved_old];
    for i in 0..protected.len() {
        for j in (i + 1)..protected.len() {
            if paths_overlap(protected[i], protected[j]) {
                return Err(InstallError::InvalidPath);
            }
        }
    }
    if let Some(src) = src {
        let resolved_src = resolved_path(src)?;
        if protected.iter().any(|path| paths_overlap(&resolved_src, path)) {
            return Err(InstallError::InvalidPath);
        }
        for &name in &candidate_files() {
            let from = src.join(name);
            let is_link = std::fs::symlink_metadata(&from)
                .map(|metadata| metadata.file_type().is_symlink())
                .unwrap_or(false);
            if is_link {
                let target = resolved_path(&from)?;
                if protected.iter().any(|path| target == **path || target.starts_with(path.as_path())) {
                    return Err(InstallError::InvalidPath);
                }
            }
        }
    }
    Ok(())
}

/// Settles an interrupted earlier swap before anything new is offered. A
/// working bundle set aside with nothing installed is restored whole;
/// leftover staging is never authoritative and is swept. Only bundles
/// that passed validation are ever swapped in, so an installed bundle
/// beside a set-aside predecessor is the finished swap's cleanup still
/// owed, unless the installed one no longer verifies and the predecessor
/// still does. Validation that cannot complete (`BundleError::Io`) is
/// indeterminate, not invalid: recovery then preserves every bundle
/// byte-for-byte and fails, so the last-known-good set-aside survives
/// for the next attempt instead of being swept as if disproven. Only a
/// definite verdict (missing, mismatched, malformed or oversized) may
/// retire a bundle.
fn recover_install(
    dst: &Path,
    tmp: &Path,
    old: &Path,
    validate: &dyn Fn(&Path) -> Result<(), BundleError>,
) -> Result<(), InstallError> {
    let dst_there = std::fs::symlink_metadata(dst).is_ok();
    let old_there = std::fs::symlink_metadata(old).is_ok();
    if !dst_there && old_there {
        if matches!(validate(old), Err(BundleError::Io)) {
            return Err(InstallError::Io);
        }
        std::fs::rename(old, dst).map_err(|_| InstallError::Io)?;
        if let Some(parent) = dst.parent() {
            sync_dir(parent);
        }
        remove_all(tmp);
        return Ok(());
    }
    if dst_there && old_there {
        match validate(dst) {
            Ok(()) => {
                remove_all(old);
                remove_all(tmp);
                return Ok(());
            }
            Err(BundleError::Io) => return Err(InstallError::Io),
            Err(_) => {}
        }
        match validate(old) {
            Ok(()) => {
                remove_all(tmp);
                std::fs::rename(dst, tmp).map_err(|_| InstallError::Io)?;
                if std::fs::rename(old, dst).is_err() {
                    let _ = std::fs::rename(tmp, dst);
                    return Err(InstallError::Io);
                }
                remove_all(tmp);
                if let Some(parent) = dst.parent() {
                    sync_dir(parent);
                }
                Ok(())
            }
            Err(BundleError::Io) => Err(InstallError::Io),
            Err(_) => {
                // Neither verifies, so neither is a working bundle to preserve.
                remove_all(old);
                remove_all(tmp);
                Ok(())
            }
        }
    } else {
        remove_all(tmp);
        Ok(())
    }
}

fn install_bundle_with(
    src: Option<&Path>,
    dst: &Path,
    validate: &dyn Fn(&Path) -> Result<(), BundleError>,
) -> Result<InstallOutcome, InstallError> {
    // One transaction at a time in this process: overlapping callers
    // (recreated Activities, repeated launches) queue here instead of
    // interleaving staging, validation and the swap on shared paths.
    let _guard = install_lock();
    let (parent, tmp, old) = staging_paths(dst)?;
    // Aliases are resolved and refused before any mutation, including
    // recovery's renames and sweeps, so cleanup can never delete the
    // offer through a name it does not recognize as its own.
    check_path_aliases(src, dst, &tmp, &old)?;
    if !parent.as_os_str().is_empty() {
        std::fs::create_dir_all(&parent).map_err(|_| InstallError::Io)?;
    }
    recover_install(dst, &tmp, &old, validate)?;
    let src = match src {
        Some(src) => src,
        None => return Ok(InstallOutcome::NoSource),
    };
    let required = required_files();
    let candidates = candidate_files();
    if !candidates.iter().any(|name| src.join(name).is_file()) {
        return Ok(InstallOutcome::NoSource);
    }
    // A partial push is refused whole: installing half a bundle would
    // replace the working one with files the loader refuses anyway. The
    // source stays untouched, so completing the push and relaunching
    // still installs it.
    for &name in &required {
        if !src.join(name).is_file() {
            return Err(InstallError::Refused(BundleError::Missing(name)));
        }
    }
    // Byte caps are checked from metadata before a byte is copied, and
    // symlinked bundle files are refused as paths: a link could name
    // the installed bundle, a note, or an unbounded special file
    // behind an innocent bundle name. The copy below re-enforces the
    // caps while streaming, so a file grown after this check is still
    // refused whole with staging swept.
    let mut total: u64 = 0;
    for &name in &candidates {
        let from = src.join(name);
        let metadata = match std::fs::symlink_metadata(&from) {
            Ok(metadata) => metadata,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(_) => return Err(InstallError::Io),
        };
        if metadata.file_type().is_symlink() {
            return Err(InstallError::InvalidPath);
        }
        if !metadata.is_file() {
            continue;
        }
        if metadata.len() > file_byte_limit(name) {
            return Err(InstallError::Refused(BundleError::Oversized(name)));
        }
        total = total.checked_add(metadata.len()).ok_or(InstallError::Refused(BundleError::Oversized(name)))?;
        if total > MAX_BUNDLE_BYTES {
            return Err(InstallError::Refused(BundleError::Oversized(name)));
        }
    }
    remove_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(|_| InstallError::Io)?;
    let mut copied_total: u64 = 0;
    for &name in &candidates {
        let from = src.join(name);
        if !from.is_file() {
            if required.contains(&name) {
                remove_all(&tmp);
                return Err(InstallError::Refused(BundleError::Missing(name)));
            }
            continue;
        }
        let budget = MAX_BUNDLE_BYTES - copied_total;
        match stage_file_bounded(&from, &tmp.join(name), file_byte_limit(name), budget) {
            Ok(copied) => copied_total += copied,
            Err(StageError::Oversized) => {
                remove_all(&tmp);
                return Err(InstallError::Refused(BundleError::Oversized(name)));
            }
            Err(StageError::Io) => {
                remove_all(&tmp);
                return Err(InstallError::Io);
            }
        }
    }
    sync_dir(&tmp);
    // The verdict is read from the staged copy that would be installed,
    // never from the offer alone: a truncated copy refuses here, with
    // the working bundle still untouched.
    if let Err(error) = validate(&tmp) {
        remove_all(&tmp);
        return Err(InstallError::Refused(error));
    }
    let had_dst = std::fs::symlink_metadata(dst).is_ok();
    if had_dst && std::fs::rename(dst, &old).is_err() {
        remove_all(&tmp);
        return Err(InstallError::Io);
    }
    if std::fs::rename(&tmp, dst).is_err() {
        if had_dst {
            let _ = std::fs::rename(&old, dst);
        }
        remove_all(&tmp);
        return Err(InstallError::Io);
    }
    sync_dir(&parent);
    // The new bundle is in place. Sweeping its predecessor is best
    // effort; a leftover is settled by the next call's recovery.
    remove_all(&old);
    Ok(InstallOutcome::Installed)
}

/// Calibration coverage for a bundle directory. No calibration file and
/// no manifest entry is the legacy bundle shape and uses the compiled
/// bound. A carried file must match the compiled pin and be listed in
/// the manifest at that same pin; anything else refuses to load.
fn calibration_coverage(file_sha: Option<&str>, manifest_sha: Option<&str>) -> Result<(), BundleError> {
    match (file_sha, manifest_sha) {
        (None, None) => Ok(()),
        (Some(sha), Some(listed)) if Some(sha) == CALIBRATION_SHA256 && Some(listed) == CALIBRATION_SHA256 => Ok(()),
        (Some(sha), _) if Some(sha) != CALIBRATION_SHA256 => Err(BundleError::Mismatch(CALIBRATION_FILE)),
        _ => Err(BundleError::BadManifest),
    }
}

fn parse_tokenizer(text: &str) -> Option<Vec<String>> {
    let value: serde_json::Value = serde_json::from_str(text).ok()?;
    let vocab = value.get("model")?.get("vocab")?.as_object()?;
    if vocab.len() != VOCAB {
        return None;
    }
    let mut table = vec![String::new(); VOCAB];
    for (token, id) in vocab {
        let id = id.as_u64()? as usize;
        if id >= VOCAB || !table[id].is_empty() {
            return None;
        }
        table[id] = token.clone();
    }
    if table.iter().any(|t| t.is_empty())
        || table[BOS as usize] != "<s>"
        || table[PAD as usize] != "<pad>"
        || table[EOS as usize] != "</s>"
        || table[UNK as usize] != "<unk>"
    {
        return None;
    }
    Some(table)
}

/// One step session. `encode` maps a normalized `[3, H, W]` plane to the
/// flat cross-attention cache; `step` advances the decoder one token and
/// returns the logits plus the next flat self-attention cache. The self
/// cache is opaque and grows by one position per step: whatever `step`
/// returns is fed back unchanged on the next call. `None` means the session
/// failed and the line stays grey. Shells back this with ONNX Runtime;
/// tests fake it with scripted logits.
pub trait StepSession: Send {
    fn encode(&mut self, pixels: &[f32]) -> Option<Vec<f32>>;
    fn step(
        &mut self,
        token_id: i64,
        step_pos: i64,
        mask: &[f32],
        past_self: &[f32],
        cross: &[f32],
    ) -> Option<(Vec<f32>, Vec<f32>)>;
}

/// Why a detailed read stayed grey. Every variant is fail-closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    Blank,
    Session,
    NoEos,
    Degenerate,
    EmptyText,
    NoConfidence,
    LowConfidence,
    UnverifiedCalibration,
    BadInput,
    /// An unknown, out-of-vocabulary or special token (anything other
    /// than the final EOS) was emitted. Its probability still counts,
    /// but the line stays grey regardless of confidence.
    UnknownToken,
    /// The caller cancelled the decode between steps because the ink
    /// changed; the partial decode is discarded.
    Cancelled,
    /// The transcript claims a leading minus before a stacked fraction,
    /// but the ink's leftmost stroke is the fraction bar itself, with
    /// tall ink above and below it and no minus stroke to its left.
    /// The line stays grey; the decoded text and probabilities are kept
    /// as evidence.
    UnsupportedLeadingMinus,
}

/// One symbol of the transcript whose probability fell below the bound.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Uncertain {
    pub span: Span,
    pub prob: f64,
}

/// A full read with its evidence, before the `Read` gate is applied.
#[derive(Clone, Debug, PartialEq)]
pub struct Detailed {
    pub text: Option<String>,
    pub token_ids: Vec<i32>,
    pub probs: Vec<f64>,
    /// The runner-up token at each decoded step, aligned with
    /// `token_ids`: the highest-probability token other than the chosen
    /// one. `i32::MIN` where a step had no finite runner-up.
    pub runner_ids: Vec<i32>,
    /// The runner-up token's softmax probability at each step, aligned
    /// with `token_ids`.
    pub runner_probs: Vec<f64>,
    /// Bounded plausible alternative transcripts: forced-runner-up
    /// continuations first (replace one contested token by its runner-up,
    /// then let the decoder continue greedily from there, so a repeated
    /// glyph can change consistently), then single-token substitutions
    /// of a chosen content token by its runner-up at positions where the
    pub alternatives: Vec<String>,
    /// The forced-runner-up continuation transcripts alone, in seed
    /// order (descending seed runner-up probability, then position),
    /// before merging with the single-token substitutions. Evidence for
    /// the alternatives above; the main greedy read never depends on them.
    pub continuations: Vec<String>,
    pub min_prob: Option<f64>,
    pub calibrated: Option<f64>,
    pub uncertain: Vec<Uncertain>,
    pub why: Option<Why>,
}

impl Detailed {
    fn refused(why: Why) -> Detailed {
        Detailed {
            text: None,
            token_ids: Vec::new(),
            probs: Vec::new(),
            runner_ids: Vec::new(),
            runner_probs: Vec::new(),
            alternatives: Vec::new(),
            continuations: Vec::new(),
            min_prob: None,
            calibrated: None,
            uncertain: Vec::new(),
            why: Some(why),
        }
    }

    pub fn read(&self) -> Read {
        match (&self.text, self.why) {
            (Some(text), None) => {
                let mut read = Read::sure_with_alternatives(text.clone(), self.alternatives.clone());
                // The measured minimum token probability travels with
                // the sure read, so core can demand more of it for red
                // than for a readable line (see `RED_MIN_PROB`).
                read.min_prob = self.min_prob;
                read
            }
            (Some(_), Some(_)) => Read {
                text: self.text.clone(),
                confidence: Confidence::Unsure,
                unreadable: self.uncertain.first().map(|u| u.span),
                min_prob: self.min_prob,
                alternatives: Vec::new(),
            },
            _ => Read::unsure(),
        }
    }
}

/// A measured calibration bound. It is usable only when its recognizer
/// identity names this exact bundle digest.
#[derive(Clone, Debug, PartialEq)]
pub struct Calibration {
    pub threshold: f64,
    pub recognizer: String,
}

impl Calibration {
    pub fn parse(text: &str) -> Option<Calibration> {
        let value: serde_json::Value = serde_json::from_str(text).ok()?;
        let threshold = value.get("doubtfulThreshold")?.as_f64()?;
        let recognizer = value.get("recognizer")?.as_str()?.to_string();
        Some(Calibration { threshold, recognizer })
    }

    pub fn verified_for(&self, bundle: &Bundle) -> bool {
        // The recognizer must name this bundle as one whole
        // '|'-separated field, never as a substring of a longer string:
        // the truncated digest alone is public, so a substring check
        // would let any crafted file borrow this bundle's identity.
        // The full-digest field is accepted for future calibration
        // files. The file digest pin in `Bundle::load` binds the exact
        // recognizer bytes for bundled files.
        let short = format!("checkpoint=sha256-{}", &bundle.digest[..16]);
        let full = format!("checkpoint=sha256-{}", bundle.digest);
        self.threshold.is_finite()
            && self.threshold > 0.0
            && self.threshold <= 1.0
            && self.recognizer.split('|').any(|field| field == short || field == full)
    }
}

/// Platt-calibrated correctness probability for a raw minimum probability.
/// Invalid inputs have no calibration; callers fail closed.
pub fn calibrated(raw_min: f64) -> Option<f64> {
    if !raw_min.is_finite() || !(0.0..=1.0).contains(&raw_min) {
        return None;
    }
    let clamped = raw_min.clamp(1e-4, 1.0 - 1e-4);
    let logit = (clamped / (1.0 - clamped)).ln();
    let z = (PLATT_SLOPE * logit + PLATT_INTERCEPT).clamp(-30.0, 30.0);
    Some(1.0 / (1.0 + (-z).exp()))
}

/// The generated-line reader over a step session.
pub struct OnnxReader<S: StepSession> {
    pub bundle: Bundle,
    pub session: S,
    /// Supplied only when a shell found a calibration file. A supplied but
    /// unverified calibration refuses every line rather than being ignored.
    pub calibration: Option<Calibration>,
    /// Polled between decode steps; set by the shell when newer ink
    /// makes the in-flight batch stale. `None` never cancels.
    cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// Reused preprocessing buffers, grown once and kept across lines.
    plane: Vec<f32>,
    pixels: Vec<f32>,
}

impl<S: StepSession> OnnxReader<S> {
    pub fn new(bundle: Bundle, session: S) -> OnnxReader<S> {
        OnnxReader { bundle, session, calibration: None, cancel: None, plane: Vec::new(), pixels: Vec::new() }
    }

    /// Installs the cancellation flag the decode loop polls between
    /// steps. Shells share one flag per worker, set it when new ink
    /// arrives, and clear it before starting each fresh batch.
    pub fn set_cancel(&mut self, cancel: std::sync::Arc<std::sync::atomic::AtomicBool>) {
        self.cancel = Some(cancel);
    }

    fn bound(&self) -> Result<f64, Why> {
        match &self.calibration {
            None => Ok(READABLE_BOUND),
            // Defense in depth behind the digest pin: even a verified
            // file can never lower the gate below the compiled floor.
            Some(c) if c.verified_for(&self.bundle) => Ok(c.threshold.max(CALIBRATION_FLOOR)),
            Some(_) => Err(Why::UnverifiedCalibration),
        }
    }

    pub fn read_detailed(&mut self, input: &Input) -> Detailed {
        if input.width == 0 || input.height == 0 || input.pixels.len() != input.width * input.height {
            return Detailed::refused(Why::BadInput);
        }
        if !preprocess_into(&input.pixels, input.width, input.height, &mut self.plane) {
            return Detailed::refused(Why::Blank);
        }
        let bound = match self.bound() {
            Err(why) => return Detailed::refused(why),
            Ok(b) => b,
        };
        self.pixels.clear();
        self.pixels.resize(3 * self.plane.len(), 0.0);
        let plen = self.plane.len();
        for ch in 0..3 {
            self.pixels[ch * plen..(ch + 1) * plen].copy_from_slice(&self.plane);
        }
        let Some(cross) = self.session.encode(&self.pixels) else {
            return Detailed::refused(Why::Session);
        };
        if cross.len() != CROSS_LEN {
            return Detailed::refused(Why::Session);
        }
        let (mut out, snapshots) =
            decode(&mut self.session, &cross, self.cancel.as_deref(), &self.bundle.id_to_token);
        if matches!(out.why, Some(Why::Session | Why::Cancelled)) {
            return out;
        }
        let (text, spans) = detokenize(&out.token_ids, &out.probs, &self.bundle.id_to_token);
        out.text = Some(text.clone());
        out.min_prob = content_prob(&out.token_ids, &out.probs, &self.bundle.id_to_token);
        out.calibrated = out.min_prob.and_then(calibrated);
        // Fail closed on any emitted token the transcript cannot name:
        // an unknown glyph must never vanish and leave a shortened
        // line to be checked as if complete.
        if out.why.is_none() && has_unknown_token(&out.token_ids, &self.bundle.id_to_token) {
            out.why = Some(Why::UnknownToken);
        }
        if text.trim().is_empty() {
            if out.why.is_none() {
                out.why = Some(Why::EmptyText);
            }
            return out;
        }
        let first_span = spans.first().copied();
        for (span, prob) in spans {
            if prob < bound {
                out.uncertain.push(Uncertain { span, prob });
            }
        }
        if out.why.is_none() {
            match out.min_prob {
                None => out.why = Some(Why::NoConfidence),
                Some(p) if p < bound => out.why = Some(Why::LowConfidence),
                _ => {}
            }
        }
        // Refuse-only layout guard, before running continuation rollouts:
        // a refused read never returns alternatives anyway, so skipping
        // forced continuations on low-confidence/refused lines saves up to
        // 3x decoder work per unreadable line.
        if out.why.is_none() && leading_minus_fraction_conflict(input, &text) {
            out.why = Some(Why::UnsupportedLeadingMinus);
            let (span, prob) = first_span.unwrap_or((Span { from: 0, to: 1 }, out.min_prob.unwrap_or(1.0)));
            out.uncertain.push(Uncertain { span, prob });
        }
        if out.why.is_none() {
            if !snapshots.is_empty() {
                match continuations(
                    &mut self.session,
                    &cross,
                    self.cancel.as_deref(),
                    &self.bundle.id_to_token,
                    &out,
                    &snapshots,
                ) {
                    Ok(conts) => out.continuations = conts,
                    Err(why) => {
                        // Cancellation or session failure during forced
                        // continuations must fail closed rather than returning
                        // a Sure read stripped of its safety alternatives.
                        out.why = Some(why);
                        return out;
                    }
                }
            }
            out.alternatives = plausible_alternatives(&out, &self.bundle.id_to_token, &text);
        }
        out
    }
}

impl<S: StepSession> LineReader for OnnxReader<S> {
    fn version(&self) -> u32 {
        self.bundle.version()
    }

    fn format(&self) -> TextFormat {
        TextFormat::Latex
    }

    fn read(&mut self, line: &Input) -> Read {
        self.read_detailed(line).read()
    }
}

/// Greedy step decoding. The chosen token's softmax probability is exact
/// binary64 arithmetic over the f32 logits, matching the reference decoder.
/// The final EOS token and its probability are recorded like every other
/// step, so an unsure stop gates the line exactly as an unsure glyph does.
/// Each step also records the runner-up token (the highest-probability
/// token other than the chosen one) and its softmax probability, aligned
/// with the chosen ids; ties keep the first index, so the evidence is
/// deterministic. `cancel`, when present, is polled before each step.
/// A KV-cache snapshot saved only for the top [`MAX_CONTINUATION_SEEDS`]
/// contested greedy steps, avoiding cloning the growing KV cache on every
/// token step.
struct SeedSnapshot {
    rprob: f64,
    pos: usize,
    runner: i32,
    present: Vec<f32>,
}

fn seed_cmp(a_prob: f64, a_pos: usize, b_prob: f64, b_pos: usize) -> std::cmp::Ordering {
    b_prob
        .partial_cmp(&a_prob)
        .unwrap_or(std::cmp::Ordering::Equal)
        .then(a_pos.cmp(&b_pos))
}

fn decode<S: StepSession>(
    session: &mut S,
    cross: &[f32],
    cancel: Option<&std::sync::atomic::AtomicBool>,
    table: &[String],
) -> (Detailed, Vec<SeedSnapshot>) {
    let mut out = Detailed {
        text: None,
        token_ids: Vec::new(),
        probs: Vec::new(),
        runner_ids: Vec::new(),
        runner_probs: Vec::new(),
        alternatives: Vec::new(),
        continuations: Vec::new(),
        min_prob: None,
        calibrated: None,
        uncertain: Vec::new(),
        why: None,
    };
    // Retain KV-cache snapshots only for the top MAX_CONTINUATION_SEEDS
    // contested non-EOS positions, cutting memory from O(T^2) (~103 MiB at
    // MAX_TOKENS) to at most 3 snapshots.
    let mut snapshots: Vec<SeedSnapshot> = Vec::with_capacity(MAX_CONTINUATION_SEEDS + 1);
    let mut past = vec![0.0f32; SELF_LEN];
    let mut cur = BOS;
    let mut prev = -1i32;
    let mut run = 0usize;
    let mut reached_eos = false;
    for pos in 0..MAX_TOKENS {
        if cancel.is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed)) {
            out.why = Some(Why::Cancelled);
            return (out, Vec::new());
        }
        let mask_len = pos + 2;
        let mut mask = vec![0.0f32; mask_len];
        mask[0] = -1.0e9;
        let (logits, present) = match session.step(cur, pos as i64, &mask, &past, cross) {
            Some(v) => v,
            None => {
                out.why = Some(Why::Session);
                return (out, Vec::new());
            }
        };
        if logits.len() != VOCAB || present.is_empty() || present.len() % SELF_LEN != 0 {
            out.why = Some(Why::Session);
            return (out, Vec::new());
        }
        past = present;
        let mut best = 0usize;
        for i in 1..VOCAB {
            if logits[i] > logits[best] {
                best = i;
            }
        }
        let peak = logits[best] as f64;
        if !peak.is_finite() {
            out.why = Some(Why::Session);
            return (out, Vec::new());
        }
        let sum: f64 = logits.iter().map(|v| (*v as f64 - peak).exp()).sum();
        let prob = if sum > 0.0 && sum.is_finite() { (1.0 / sum).clamp(0.0, 1.0) } else { 0.0 };
        // Runner-up evidence for this step, from the same softmax: the
        // best logit among every token other than the chosen one. A
        // non-finite runner-up logit records no candidate (id MIN, prob 0).
        let mut runner = usize::MAX;
        for i in 0..VOCAB {
            if i != best && (runner == usize::MAX || logits[i] > logits[runner]) {
                runner = i;
            }
        }
        let (runner_id, runner_prob) = if runner != usize::MAX && (logits[runner] as f64).is_finite() && sum > 0.0 && sum.is_finite() {
            (runner as i32, ((logits[runner] as f64 - peak).exp() / sum).clamp(0.0, 1.0))
        } else {
            (i32::MIN, 0.0)
        };
        if best as i64 == EOS {
            out.token_ids.push(EOS as i32);
            out.probs.push(prob);
            out.runner_ids.push(runner_id);
            out.runner_probs.push(runner_prob);
            reached_eos = true;
            break;
        }
        if best as i64 == BOS || best as i64 == PAD || best as i64 == UNK {
            out.token_ids.push(best as i32);
            out.probs.push(prob);
            out.runner_ids.push(runner_id);
            out.runner_probs.push(runner_prob);
            out.why = Some(Why::UnknownToken);
            return (out, Vec::new());
        }
        let id = best as i32;
        if id == prev {
            run += 1;
            if run >= MAX_REPEAT {
                out.why = Some(Why::Degenerate);
                out.token_ids.push(id);
                out.probs.push(prob);
                out.runner_ids.push(runner_id);
                out.runner_probs.push(runner_prob);
                return (out, Vec::new());
            }
        } else {
            prev = id;
            run = 1;
        }
        if runner_prob.is_finite()
            && runner_prob >= CONTINUATION_RUNNER_MIN
            && nameable_content(table, runner_id)
        {
            let qualifies = snapshots.len() < MAX_CONTINUATION_SEEDS
                || snapshots.last().is_some_and(|worst| {
                    seed_cmp(runner_prob, pos, worst.rprob, worst.pos) == std::cmp::Ordering::Less
                });
            if qualifies {
                snapshots.push(SeedSnapshot {
                    rprob: runner_prob,
                    pos,
                    runner: runner_id,
                    present: past.clone(),
                });
                snapshots.sort_by(|a, b| seed_cmp(a.rprob, a.pos, b.rprob, b.pos));
                snapshots.truncate(MAX_CONTINUATION_SEEDS);
            }
        }
        out.token_ids.push(id);
        out.probs.push(prob);
        out.runner_ids.push(runner_id);
        out.runner_probs.push(runner_prob);
        cur = best as i64;
    }
    if !reached_eos {
        out.why = Some(Why::NoEos);
        snapshots.clear();
    }
    (out, snapshots)
}

/// Whether a token id names a content glyph an alternative may use: not
/// a special id and with a nonempty, non-special table entry.
fn nameable_content(table: &[String], id: i32) -> bool {
    if id < 0 || id == BOS as i32 || id == PAD as i32 || id == EOS as i32 || id == UNK as i32 {
        return false;
    }
    match table.get(id as usize).map(String::as_str) {
        Some(token) => !token.is_empty() && !matches!(token, "<s>" | "<pad>" | "</s>" | "<unk>"),
        None => false,
    }
}

/// Forced-runner-up continuation transcripts for one greedy decode. For
/// each of the most plausible contested positions (runner-up probability
/// at least [`CONTINUATION_RUNNER_MIN`], at most
/// [`MAX_CONTINUATION_SEEDS`] seeds), the runner-up token replaces the
/// chosen one and the suffix is re-decoded greedily from the state the
/// greedy prefix had reached, so a repeated glyph can change
/// consistently instead of one occurrence at a time. A continuation that
/// degenerates or never stops offers no alternative; cancellation or a
/// session failure propagates `Err(Why)` so the line fails closed instead
/// of returning a `Sure` read missing its safety alternatives.
fn continuations<S: StepSession>(
    session: &mut S,
    cross: &[f32],
    cancel: Option<&std::sync::atomic::AtomicBool>,
    table: &[String],
    greedy: &Detailed,
    snapshots: &[SeedSnapshot],
) -> Result<Vec<String>, Why> {
    let (main, _) = detokenize(&greedy.token_ids, &greedy.probs, table);
    let mut kept: Vec<String> = Vec::new();
    for seed in snapshots {
        let Some(ids) = continue_from(session, cross, cancel, greedy, seed)? else { continue };
        let dummy = vec![1.0f64; ids.len()];
        let (text, _) = detokenize(&ids, &dummy, table);
        if text.trim().is_empty() || text == main || kept.contains(&text) {
            continue;
        }
        kept.push(text);
    }
    Ok(kept)
}

/// Re-decodes the suffix after forcing `seed.runner` at `seed.pos`: the prefix
/// before `pos` and the decoder state at `pos` are the greedy ones, then
/// each next token is the greedy choice for the forced prefix. Returns
/// `Ok(Some(ids))` on EOS, `Ok(None)` when the continuation degenerates or
/// does not stop, and `Err(Why::Cancelled | Why::Session)` on abort/failure.
fn continue_from<S: StepSession>(
    session: &mut S,
    cross: &[f32],
    cancel: Option<&std::sync::atomic::AtomicBool>,
    greedy: &Detailed,
    seed: &SeedSnapshot,
) -> Result<Option<Vec<i32>>, Why> {
    let pos = seed.pos;
    let runner = seed.runner;
    let mut ids: Vec<i32> = greedy.token_ids[..pos].to_vec();
    ids.push(runner);
    let mut past = seed.present.clone();
    let mut cur = runner as i64;
    let mut prev = runner;
    let mut run = 1usize;
    for at in ids.iter().rev().skip(1) {
        if *at == runner {
            run += 1;
        } else {
            break;
        }
    }
    for next_pos in (pos + 1)..MAX_TOKENS {
        if cancel.is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed)) {
            return Err(Why::Cancelled);
        }
        let mut mask = vec![0.0f32; next_pos + 2];
        mask[0] = -1.0e9;
        let Some((logits, present)) = session.step(cur, next_pos as i64, &mask, &past, cross) else {
            return Err(Why::Session);
        };
        if logits.len() != VOCAB || present.is_empty() || present.len() % SELF_LEN != 0 {
            return Err(Why::Session);
        }
        past = present;
        let mut best = 0usize;
        for i in 1..VOCAB {
            if logits[i] > logits[best] {
                best = i;
            }
        }
        if !(logits[best] as f64).is_finite() {
            return Err(Why::Session);
        }
        if best as i64 == EOS {
            ids.push(EOS as i32);
            return Ok(Some(ids));
        }
        if best as i64 == BOS || best as i64 == PAD || best as i64 == UNK {
            return Ok(None);
        }
        let id = best as i32;
        if id == prev {
            run += 1;
            if run >= MAX_REPEAT {
                return Ok(None);
            }
        } else {
            prev = id;
            run = 1;
        }
        ids.push(id);
        cur = best as i64;
    }
    Ok(None)
}

/// Every emitted token counts toward the line confidence, including
/// the final EOS stop and any unknown or special token. Nothing is
/// dropped silently: an unknown emission still refuses the line
/// through [`Why::UnknownToken`], and its probability is in the minimum.
fn content_prob(ids: &[i32], probs: &[f64], _table: &[String]) -> Option<f64> {
    let mut min: Option<f64> = None;
    for prob in probs.iter().take(ids.len()) {
        if !prob.is_finite() || !(0.0..=1.0).contains(prob) {
            return None;
        }
        min = Some(min.map_or(*prob, |m: f64| m.min(*prob)));
    }
    min
}

/// True when any emitted id is not a nameable content token. The final
/// EOS stop is the one allowed special id, and only in last position.
fn has_unknown_token(ids: &[i32], table: &[String]) -> bool {
    for (at, id) in ids.iter().enumerate() {
        let id = *id;
        if id == EOS as i32 {
            if at + 1 != ids.len() {
                return true;
            }
            continue;
        }
        if id == BOS as i32 || id == PAD as i32 || id == UNK as i32 {
            return true;
        }
        let Some(token) = table.get(id as usize).map(String::as_str) else { return true };
        if token.is_empty() || matches!(token, "<s>" | "<pad>" | "</s>" | "<unk>") {
            return true;
        }
    }
    false
}

/// The bounded plausible alternative transcripts for one decoded line.
/// Forced continuations (see [`continuations`]) come first, in seed
/// order. Then single-token substitutions: each candidate substitutes
/// exactly one chosen content token with that step's runner-up and
/// detokenizes the whole sequence again, so spacing and token spellings
/// follow the same rules as the main text. A substitution position
/// counts only when its runner-up probability reaches
/// [`ALT_RUNNER_MIN`]; the stop step itself is never substituted (a
/// continuing reading has no complete transcript to offer), and a runner
/// that is a special id or has no nameable token is skipped, as is an
/// alternative that detokenizes to the main text or to nothing.
/// Substitution candidates are ordered by descending runner-up
fn plausible_alternatives(out: &Detailed, table: &[String], main: &str) -> Vec<String> {
    let mut kept: Vec<String> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for text in &out.continuations {
        if !text.trim().is_empty() && text != main && seen.insert(text.clone()) {
            kept.push(text.clone());
        }
    }
    let mut candidates: Vec<(f64, usize, String)> = Vec::new();
    for pos in 0..out.token_ids.len() {
        if out.token_ids[pos] == EOS as i32 {
            continue;
        }
        let Some(&runner) = out.runner_ids.get(pos) else { continue };
        let rprob = out.runner_probs.get(pos).copied().unwrap_or(0.0);
        if !rprob.is_finite() || rprob < ALT_RUNNER_MIN || !nameable_content(table, runner) {
            continue;
        }
        let mut ids = out.token_ids.clone();
        ids[pos] = runner;
        let (text, _) = detokenize(&ids, &out.probs, table);
        if text.trim().is_empty() || text == main {
            continue;
        }
        candidates.push((rprob, pos, text));
    }
    candidates.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal).then(a.1.cmp(&b.1)));
    for (_, _, text) in candidates {
        if seen.insert(text.clone()) {
            kept.push(text);
        }
    }
    kept
}

/// Detokenizes emitted ids and returns each kept token's byte span in the
/// text, so low-confidence symbols can be named. A control word followed by
/// a letter gains one separating space outside every token span. Special
/// ids add no characters here; the caller refuses such lines outright, so
/// this text never reaches the checker when a special id was emitted.
fn detokenize(ids: &[i32], probs: &[f64], table: &[String]) -> (String, Vec<(Span, f64)>) {
    fn is_control(word: &str) -> bool {
        word.len() > 1 && word.starts_with('\\') && word[1..].chars().all(|c| c.is_alphabetic())
    }
    let mut text = String::new();
    let mut spans = Vec::new();
    let mut prev: Option<String> = None;
    for (id, prob) in ids.iter().zip(probs) {
        let id = *id;
        if id == EOS as i32 {
            break;
        }
        if id == BOS as i32 || id == PAD as i32 {
            continue;
        }
        let token = table.get(id as usize).map(String::as_str).unwrap_or("");
        if token.is_empty() || matches!(token, "<s>" | "<pad>" | "</s>" | "<unk>") {
            continue;
        }
        let mapped = if token == "\\infin" { "\\infty" } else { token };
        if prev.as_deref().is_some_and(is_control) && mapped.chars().next().is_some_and(char::is_alphabetic) {
            text.push(' ');
        }
        let from = text.len();
        text.push_str(mapped);
        spans.push((Span { from, to: text.len() }, *prob));
        prev = Some(mapped.to_string());
    }
    (text, spans)
}

/// Whether a claimed leading minus conflicts with observed ink: the
/// transcript opens with `-\\frac`, and some stroke is a wide flat
/// fraction bar at the very start of the line — no stroke extends
/// materially left of it and none hides entirely left of it — with tall
/// ink overlapping the bar both above and below, and with the bar
/// overhanging that stacked ink by little, so no merged minus stroke
/// can hide in the bar. A genuine leading minus is a separate stroke
/// left of the bar and fails here, as does every geometry this check
/// cannot prove (no strokes, non-finite points, ink missing above or
/// below, a bar that is not line-initial). Stroke coordinates share
/// the bitmap's pixel space, so thresholds scale with the input width;
/// the scan is bounded like the line builder's own point cap.
fn leading_minus_fraction_conflict(input: &Input, text: &str) -> bool {
    if !text.starts_with("-\\frac") {
        return false;
    }
    let unit = input.width as f32 / 160.0;
    if !(unit.is_finite() && unit > 0.0) || input.strokes.is_empty() || input.strokes.len() > 512 {
        return false;
    }
    let mut boxes: Vec<[f32; 4]> = Vec::with_capacity(input.strokes.len());
    let mut total = 0usize;
    for stroke in &input.strokes {
        total += stroke.points.len();
        if total > 8192 {
            return false;
        }
        let mut bx = [f32::INFINITY, f32::INFINITY, f32::NEG_INFINITY, f32::NEG_INFINITY];
        for point in &stroke.points {
            if !point[0].is_finite() || !point[1].is_finite() {
                return false;
            }
            bx[0] = bx[0].min(point[0]);
            bx[1] = bx[1].min(point[1]);
            bx[2] = bx[2].max(point[0]);
            bx[3] = bx[3].max(point[1]);
        }
        if !stroke.points.is_empty() {
            boxes.push(bx);
        }
    }
    let (tall_min_h, line_tol, left_gap) = (5.0 * unit, 4.0 * unit, 2.0 * unit);
    for (i, bar) in boxes.iter().enumerate() {
        let bar_w = bar[2] - bar[0];
        let bar_h = bar[3] - bar[1];
        if bar_w < 10.0 * unit || bar_h > (2.0 * unit).max(0.08 * bar_w) {
            continue;
        }
        // Line-initial: nothing materially left of the bar, and no
        // stroke entirely left of it (a separate minus fails both).
        if boxes.iter().any(|b| b[0] < bar[0] - line_tol || b[2] < bar[0] - left_gap) {
            continue;
        }
        let (mut above, mut below) = (false, false);
        let (mut ux0, mut ux1) = (f32::INFINITY, f32::NEG_INFINITY);
        for (j, b) in boxes.iter().enumerate() {
            if j == i {
                continue;
            }
            let stroke_w = b[2] - b[0];
            let overlap = b[2].min(bar[2]) - b[0].max(bar[0]);
            let stacked = b[3] - b[1] >= tall_min_h && overlap >= 2.0 * unit && overlap >= 0.3 * stroke_w;
            if stacked && b[3] < bar[1] {
                above = true;
                ux0 = ux0.min(b[0]);
                ux1 = ux1.max(b[2]);
            } else if stacked && b[1] > bar[3] {
                below = true;
                ux0 = ux0.min(b[0]);
                ux1 = ux1.max(b[2]);
            }
        }
        if !above || !below {
            continue;
        }
        // A merged minus would stretch the bar far past the stacked ink.
        let slack = 0.35 * bar_w + 2.0 * unit;
        if bar[0] < ux0 - slack || bar[2] > ux1 + slack {
            continue;
        }
        return true;
    }
    false
}

/// Turns a grayscale line into the normalized `[H, W]` plane: crop to ink,
/// resize the short side to 256, thumbnail into 512x256, center-pad and
/// normalize. Returns None for blank, speck-only or flat-rule input. The
/// bilinear resampling follows the common PIL BILINEAR definition exactly.
pub fn preprocess(gray: &[u8], width: usize, height: usize) -> Option<Vec<f32>> {
    let mut out = Vec::new();
    preprocess_into(gray, width, height, &mut out).then_some(out)
}

/// Like `preprocess`, but writes into a caller-owned buffer whose capacity
/// is reused across lines.
pub fn preprocess_into(gray: &[u8], width: usize, height: usize, out: &mut Vec<f32>) -> bool {
    out.clear();
    if width == 0 || height == 0 || gray.len() != width.saturating_mul(height) {
        return false;
    }
    let mut lo = 255u8;
    let mut hi = 0u8;
    for &v in gray {
        lo = lo.min(v);
        hi = hi.max(v);
    }
    if (hi as i32 - lo as i32) < MIN_CONTRAST {
        return false;
    }
    let span = hi as f32 - lo as f32;
    let (mut bx0, mut by0) = (width, height);
    let (mut bx1, mut by1) = (-1i32, -1i32);
    let mut ink = 0usize;
    for y in 0..height {
        for x in 0..width {
            let scaled = (gray[y * width + x] - lo) as f32 * 255.0 / span;
            if scaled < 200.0 {
                ink += 1;
                bx0 = bx0.min(x);
                bx1 = bx1.max(x as i32);
                by0 = by0.min(y);
                by1 = by1.max(y as i32);
            }
        }
    }
    if bx1 < 0 || ink < MIN_INK {
        return false;
    }
    let (x1, y1) = (bx1 as usize + 1, by1 as usize + 1);
    let (cw, ch) = (x1 - bx0, y1 - by0);
    let (minor, major) = (cw.min(ch) as i32, cw.max(ch) as i32);
    if (cw < MIN_EXTENT as usize && ch < MIN_EXTENT as usize)
        || (minor <= MAX_RULE_THICK && major >= minor * MIN_RULE_ASPECT)
    {
        return false;
    }
    let mut cur: Vec<f32> = Vec::with_capacity(cw * ch);
    for y in by0..y1 {
        cur.extend(gray[y * width + bx0..y * width + x1].iter().map(|&v| v as f32));
    }
    let (mut cur_w, mut cur_h) = (cw, ch);
    let min_side = TARGET_H.min(TARGET_W);
    if cur_w < cur_h {
        let nh = ((cur_h as f64 * min_side as f64 / cur_w as f64).round_ties_even() as usize).max(1);
        cur = resample(&cur, cur_w, cur_h, min_side, nh, true);
        cur_w = min_side;
        cur_h = nh;
    } else {
        let nw = ((cur_w as f64 * min_side as f64 / cur_h as f64).round_ties_even() as usize).max(1);
        cur = resample(&cur, cur_w, cur_h, nw, min_side, true);
        cur_w = nw;
        cur_h = min_side;
    }
    if cur_w > TARGET_W || cur_h > TARGET_H {
        let aspect = cur_w as f64 / cur_h as f64;
        let (tw, th) = if TARGET_W as f64 / TARGET_H as f64 >= aspect {
            (round_aspect(TARGET_H as f64 * aspect, aspect, TARGET_H, true), TARGET_H)
        } else {
            (TARGET_W, round_aspect(TARGET_W as f64 / aspect, aspect, TARGET_W, false))
        };
        cur = resample(&cur, cur_w, cur_h, tw, th, true);
        cur_w = tw;
        cur_h = th;
    }
    out.resize(TARGET_W * TARGET_H, PAD_VALUE);
    let pad_w = (TARGET_W - cur_w.min(TARGET_W)) / 2;
    let pad_h = (TARGET_H - cur_h.min(TARGET_H)) / 2;
    for y in 0..cur_h.min(TARGET_H) {
        for x in 0..cur_w.min(TARGET_W) {
            let v = cur[y * cur_w + x].clamp(0.0, 255.0);
            let g = (v + 0.5).floor() / 255.0;
            out[(pad_h + y) * TARGET_W + pad_w + x] = (g - MEAN) / STD;
        }
    }
    true
}

fn round_aspect(number: f64, aspect: f64, fixed: usize, solve_x: bool) -> usize {
    let pick = |v: i64| -> f64 {
        if solve_x {
            (aspect - v as f64 / fixed as f64).abs()
        } else if v == 0 {
            0.0
        } else {
            (aspect - fixed as f64 / v as f64).abs()
        }
    };
    let lo = number.floor() as i64;
    let hi = number.ceil() as i64;
    let chosen = if pick(lo) <= pick(hi) { lo } else { hi };
    chosen.max(1) as usize
}

struct Kernel {
    xmin: Vec<usize>,
    count: Vec<usize>,
    offset: Vec<usize>,
    weights: Vec<f32>,
}

fn kernel(src_len: usize, dst_len: usize) -> Kernel {
    let scale = src_len as f64 / dst_len as f64;
    let filter = scale.max(1.0);
    let support = filter;
    let ksize = support.ceil() as usize * 2 + 2;
    let mut k = Kernel {
        xmin: vec![0; dst_len],
        count: vec![0; dst_len],
        offset: vec![0; dst_len],
        weights: vec![0.0; dst_len * ksize],
    };
    let mut cursor = 0usize;
    for i in 0..dst_len {
        let center = (i as f64 + 0.5) * scale;
        let mut xmin = (center - support + 0.5).floor() as i64;
        if xmin < 0 {
            xmin = 0;
        }
        let mut xmax = (center + support + 0.5).floor() as i64;
        if xmax > src_len as i64 {
            xmax = src_len as i64;
        }
        let mut count = (xmax - xmin).max(0) as usize;
        if count == 0 {
            xmin = (center.floor() as i64).clamp(0, src_len as i64 - 1);
            count = 1;
        }
        k.xmin[i] = xmin as usize;
        k.count[i] = count;
        k.offset[i] = cursor;
        let mut sum = 0.0f64;
        for j in 0..count {
            let dist = (((xmin as usize + j) as f64 + 0.5) - center).abs() / filter;
            let w = if dist < 1.0 { 1.0 - dist } else { 0.0 };
            k.weights[cursor + j] = w as f32;
            sum += w;
        }
        if sum > 0.0 {
            let inv = (1.0 / sum) as f32;
            for j in 0..count {
                k.weights[cursor + j] *= inv;
            }
        } else {
            k.weights[cursor] = 1.0;
        }
        cursor += count;
    }
    k
}

fn resample(src: &[f32], sw: usize, sh: usize, dw: usize, dh: usize, quantize: bool) -> Vec<f32> {
    let horiz: Vec<f32> = if dw == sw {
        src.to_vec()
    } else {
        let kx = kernel(sw, dw);
        let mut tmp = vec![0.0f32; dw * sh];
        for y in 0..sh {
            for x in 0..dw {
                let mut sum = 0.0f32;
                for j in 0..kx.count[x] {
                    sum += src[y * sw + kx.xmin[x] + j] * kx.weights[kx.offset[x] + j];
                }
                tmp[y * dw + x] = sum;
            }
        }
        tmp
    };
    let mut dst: Vec<f32> = if dh == sh {
        horiz
    } else {
        let ky = kernel(sh, dh);
        let mut out = vec![0.0f32; dw * dh];
        for y in 0..dh {
            for j in 0..ky.count[y] {
                let w = ky.weights[ky.offset[y] + j];
                let srow = (ky.xmin[y] + j) * dw;
                for x in 0..dw {
                    out[y * dw + x] += horiz[srow + x] * w;
                }
            }
        }
        out
    };
    if quantize {
        for v in &mut dst {
            *v = (*v + 0.5).floor().clamp(0.0, 255.0);
        }
    }
    dst
}

/// SHA-256 (FIPS 180-4), lowercase hex. Core needs bundle verification
/// without a hash dependency; the tests pin it against known answers.
pub fn sha256_hex(data: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hasher.finalize()
}

/// Incremental SHA-256, so files hash in fixed chunks under a byte cap
/// instead of being read whole into memory.
struct Sha256 {
    state: [u32; 8],
    pending: [u8; 64],
    pending_len: usize,
    total: u64,
}

impl Sha256 {
    fn new() -> Sha256 {
        Sha256 {
            state: [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
            pending: [0u8; 64],
            pending_len: 0,
            total: 0,
        }
    }

    fn update(&mut self, data: &[u8]) {
        self.total = self.total.wrapping_add(data.len() as u64);
        self.absorb(data);
    }

    fn absorb(&mut self, mut data: &[u8]) {
        if self.pending_len > 0 {
            let take = (64 - self.pending_len).min(data.len());
            self.pending[self.pending_len..self.pending_len + take].copy_from_slice(&data[..take]);
            self.pending_len += take;
            data = &data[take..];
            if self.pending_len == 64 {
                let block = self.pending;
                self.compress(&block);
                self.pending_len = 0;
            }
        }
        while data.len() >= 64 {
            let (block, rest) = data.split_at(64);
            let mut owned = [0u8; 64];
            owned.copy_from_slice(block);
            self.compress(&owned);
            data = rest;
        }
        if !data.is_empty() {
            self.pending[..data.len()].copy_from_slice(data);
            self.pending_len = data.len();
        }
    }

    fn compress(&mut self, chunk: &[u8]) {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
            0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
            0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
            0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
            0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
            0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
            0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
        ];
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (self.state[0], self.state[1], self.state[2], self.state[3], self.state[4], self.state[5], self.state[6], self.state[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (dst, src) in self.state.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(src);
        }
    }

    fn finalize(mut self) -> String {
        let bitlen = self.total.wrapping_mul(8);
        self.absorb(&[0x80]);
        while self.pending_len != 56 {
            self.absorb(&[0]);
        }
        self.absorb(&bitlen.to_be_bytes());
        let mut out = String::with_capacity(64);
        for v in self.state {
            out.push_str(&format!("{v:08x}"));
        }
        out
    }
}

/// Hashes a small file within the JSON cap, streaming. A missing,
/// unreadable or oversized file has no hash (`None`), so callers fail
/// closed instead of comparing a digest read without bound.
pub fn sha256_file_hex(path: &Path) -> Option<String> {
    sha256_file_bounded(path, MAX_JSON_FILE_BYTES).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::line_input::{Input, FORMAT as INPUT_FORMAT, HEIGHT, WIDTH};

    struct Fake {
        script: Vec<(i32, f64)>,
        at: usize,
        fail: bool,
        cycle: bool,
        cancel_at: Option<i64>,
        cancel_flag: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    }

    fn logits_for(id: i32, prob: f64) -> Vec<f32> {
        let other = (((1.0 / prob) - 1.0) / (VOCAB - 1) as f64).ln() as f32;
        let mut v = vec![other; VOCAB];
        v[id as usize] = 0.0;
        v
    }

    impl StepSession for Fake {
        fn encode(&mut self, pixels: &[f32]) -> Option<Vec<f32>> {
            assert_eq!(pixels.len(), 3 * TARGET_W * TARGET_H);
            if self.fail {
                None
            } else {
                Some(vec![0.0; CROSS_LEN])
            }
        }

        fn step(
            &mut self,
            _t: i64,
            pos: i64,
            mask: &[f32],
            past: &[f32],
            cross: &[f32],
        ) -> Option<(Vec<f32>, Vec<f32>)> {
            assert_eq!(mask[0], -1.0e9);
            assert_eq!(mask.len(), pos as usize + 2);
            assert_eq!(past.len(), SELF_LEN);
            assert_eq!(cross.len(), CROSS_LEN);
            if self.fail {
                return None;
            }
            if self.cancel_at == Some(pos) {
                if let Some(flag) = &self.cancel_flag {
                    flag.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            }
            let idx = if self.cycle {
                self.at % self.script.len()
            } else {
                self.at.min(self.script.len() - 1)
            };
            self.at += 1;
            let (id, p) = self.script[idx];
            Some((logits_for(id, p), vec![0.0; SELF_LEN]))
        }
    }

    /// A session whose steps name the runner-up explicitly, so tests can
    /// place a genuinely contested position at a chosen token. Each script
    /// entry is (chosen id, chosen prob, runner-up id, runner-up prob);
    /// the remaining mass spreads evenly over the rest of the vocabulary.
    struct Rigged {
        script: Vec<(i32, f64, i32, f64)>,
    }

    fn logits_rigged(id: i32, prob: f64, runner: i32, runner_prob: f64) -> Vec<f32> {
        assert!(prob > runner_prob && prob + runner_prob < 1.0);
        let rest = ((1.0 - prob - runner_prob) / (VOCAB - 2) as f64 / prob).ln() as f32;
        let mut v = vec![rest; VOCAB];
        v[id as usize] = 0.0;
        v[runner as usize] = (runner_prob / prob).ln() as f32;
        v
    }

    impl StepSession for Rigged {
        fn encode(&mut self, pixels: &[f32]) -> Option<Vec<f32>> {
            assert_eq!(pixels.len(), 3 * TARGET_W * TARGET_H);
            Some(vec![0.0; CROSS_LEN])
        }

        fn step(
            &mut self,
            _t: i64,
            pos: i64,
            mask: &[f32],
            past: &[f32],
            cross: &[f32],
        ) -> Option<(Vec<f32>, Vec<f32>)> {
            assert_eq!(mask[0], -1.0e9);
            assert_eq!(mask.len(), pos as usize + 2);
            assert_eq!(past.len(), SELF_LEN);
            assert_eq!(cross.len(), CROSS_LEN);
            // Indexed by output position, not by call order, so the
            // extra step calls a forced continuation makes at an
            // already-seen position replay the greedy logits there and
            // the continuation matches the single-token substitution.
            let idx = (pos as usize).min(self.script.len() - 1);
            let (id, p, runner, rp) = self.script[idx];
            Some((logits_rigged(id, p, runner, rp), vec![0.0; SELF_LEN]))
        }
    }

    fn rigged_reader(script: Vec<(i32, f64, i32, f64)>) -> OnnxReader<Rigged> {
        OnnxReader::new(bundle(), Rigged { script })
    }

    /// A session whose next token depends on the feeding token and on
    /// the state the previous step returned (the fake state is just the
    /// feeding token repeated), so a forced prefix re-decodes its suffix
    /// differently from the greedy one: after a forced 8 where x stood,
    /// the continuation goes on to = 2 and stops, not = 8.
    struct ContFake;

    impl StepSession for ContFake {
        fn encode(&mut self, pixels: &[f32]) -> Option<Vec<f32>> {
            assert_eq!(pixels.len(), 3 * TARGET_W * TARGET_H);
            Some(vec![0.0; CROSS_LEN])
        }

        fn step(
            &mut self,
            t: i64,
            pos: i64,
            mask: &[f32],
            past: &[f32],
            cross: &[f32],
        ) -> Option<(Vec<f32>, Vec<f32>)> {
            assert_eq!(mask[0], -1.0e9);
            assert_eq!(mask.len(), pos as usize + 2);
            assert_eq!(past.len(), SELF_LEN);
            assert_eq!(cross.len(), CROSS_LEN);
            let prev = past[0] as i64;
            let entry = match (pos, t, prev) {
                (0, 0, _) => (18, 0.99, 19, 0.001),
                (1, 18, _) => (678, 0.92, 24, 0.06),
                (2, 678, _) => (29, 0.99, 19, 0.001),
                (2, 24, _) => (29, 0.99, 19, 0.001),
                (3, 29, 678) => (24, 0.99, 18, 0.001),
                (3, 29, 24) => (18, 0.99, 19, 0.001),
                (4, 18, 29) => (2, 0.99, 19, 0.001),
                _ => (2, 0.99, 18, 0.001),
            };
            let (id, p, runner, rp) = entry;
            Some((logits_rigged(id, p, runner, rp), vec![t as f32; SELF_LEN]))
        }
    }

    fn table() -> Vec<String> {
        let mut t = vec![String::new(); VOCAB];
        t[0] = "<s>".into();
        t[1] = "<pad>".into();
        t[2] = "</s>".into();
        t[3] = "<unk>".into();
        for (i, slot) in t.iter_mut().enumerate().skip(4) {
            *slot = format!("t{i}");
        }
        for (id, s) in [(11, "+"), (12, "-"), (13, "{"), (14, "}"), (15, "^"), (16, "0"), (17, "1"), (18, "2"), (19, "3"), (20, "4"), (21, "5"), (22, "("), (23, ")"), (24, "8"), (25, "d"), (29, "="), (678, "x"), (279, "\\frac"), (317, "\\infin")] {
            t[id] = s.to_string();
        }
        t
    }

    fn bundle() -> Bundle {
        Bundle { id_to_token: table(), digest: bundle_digest() }
    }

    fn ink_input() -> Input {
        let (w, h) = (WIDTH, HEIGHT);
        let mut pixels = vec![255u8; w * h];
        for y in h * 11 / 32..h * 21 / 32 {
            for x in w * 3 / 16..w * 11 / 16 {
                pixels[y * w + x] = 0;
            }
        }
        Input { format: INPUT_FORMAT, width: w, height: h, pixels, strokes: Vec::new(), fingerprint: 1 }
    }

    fn reader(script: Vec<(i32, f64)>) -> OnnxReader<Fake> {
        OnnxReader::new(bundle(), Fake { script, at: 0, fail: false, cycle: false, cancel_at: None, cancel_flag: None })
    }

    #[test]
    fn sha256_matches_known_answers() {
        assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn bundle_digest_is_the_pinned_one() {
        assert_eq!(bundle_digest(), "67e3920a0fa4fa4c4d7c87f397eb743e75a2cf0086a28d3759dfc9077d27e5c2");
    }

    #[test]
    fn preprocess_rejects_blank_speck_and_rule() {
        assert!(preprocess(&vec![255u8; WIDTH * HEIGHT], WIDTH, HEIGHT).is_none());
        let mut speck = vec![255u8; WIDTH * HEIGHT];
        for y in HEIGHT / 2..HEIGHT / 2 + 2 {
            for x in WIDTH / 2..WIDTH / 2 + 2 {
                speck[y * WIDTH + x] = 0;
            }
        }
        assert!(preprocess(&speck, WIDTH, HEIGHT).is_none());
        let mut rule = vec![255u8; WIDTH * HEIGHT];
        for y in HEIGHT / 2..HEIGHT / 2 + 4 {
            for x in WIDTH / 8..WIDTH * 7 / 8 {
                rule[y * WIDTH + x] = 0;
            }
        }
        assert!(preprocess(&rule, WIDTH, HEIGHT).is_none());
        let plane = preprocess(&ink_input().pixels, WIDTH, HEIGHT).expect("real ink");
        assert_eq!(plane.len(), TARGET_W * TARGET_H);
        assert_eq!(plane[0], PAD_VALUE);
        assert!(plane.iter().all(|v| v.is_finite()));
    }

    #[test]
    fn confident_decode_is_sure_latex() {
        let mut r = reader(vec![(18, 0.99), (678, 0.99), (29, 0.99), (24, 0.99), (2, 0.99)]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("2x=8"));
        assert!(d.min_prob.unwrap() > 0.98);
        assert_eq!(d.read().text.as_deref(), Some("2x=8"));
        // The measured strength travels onto the sure read, so core can
        // hold red to a higher bar than green.
        assert_eq!(d.read().min_prob, d.min_prob);
        assert_eq!(r.format(), TextFormat::Latex);
        assert_eq!(r.version(), r.bundle.version());
    }

    #[test]
    fn a_contested_position_yields_its_runner_up_as_an_alternative() {
        // The x step is close: x at 0.92, the runner-up 8 at 0.06. The
        // sure main read is unchanged, and 28=8 rides along as the one
        // plausible alternative the agreement check will judge.
        let mut r = rigged_reader(vec![
            (18, 0.99, 19, 0.001),
            (678, 0.92, 24, 0.06),
            (29, 0.99, 19, 0.001),
            (24, 0.99, 18, 0.001),
            (2, 0.99, 18, 0.001),
        ]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("2x=8"));
        assert_eq!(d.runner_ids.len(), d.token_ids.len());
        assert_eq!(d.runner_probs.len(), d.token_ids.len());
        assert_eq!(d.runner_ids[1], 24);
        assert!((d.runner_probs[1] - 0.06).abs() < 0.01, "{d:?}");
        assert_eq!(d.alternatives, ["28=8"]);
        assert_eq!(d.read().alternatives, ["28=8"]);
        assert_eq!(d.read().text.as_deref(), Some("2x=8"));
    }

    #[test]
    fn a_distant_runner_up_yields_no_alternative() {
        let mut r = reader(vec![(18, 0.99), (678, 0.99), (29, 0.99), (24, 0.99), (2, 0.99)]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.runner_ids.len(), d.token_ids.len());
        assert!(d.runner_probs.iter().all(|p| *p < ALT_RUNNER_MIN), "{d:?}");
        assert!(d.alternatives.is_empty(), "{d:?}");
        assert!(d.read().alternatives.is_empty());
    }

    #[test]
    fn alternatives_are_ordered_by_runner_up_probability() {
        // Two contested positions: the last token's runner-up (0.09) is
        // more plausible than the first token's (0.06), so its
        // alternative comes first regardless of position.
        let mut r = rigged_reader(vec![
            (18, 0.91, 19, 0.06),
            (678, 0.99, 19, 0.001),
            (29, 0.99, 19, 0.001),
            (24, 0.90, 18, 0.09),
            (2, 0.99, 18, 0.001),
        ]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("2x=8"));
        assert_eq!(d.alternatives, ["2x=2", "3x=8"], "{d:?}");
    }

    #[test]
    fn every_distinct_alternative_is_kept() {
        let mut script: Vec<(i32, f64, i32, f64)> = vec![(18, 0.92, 19, 0.06); 6];
        script.push((2, 0.99, 18, 0.001));
        let mut r = rigged_reader(script);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("222222"));
        assert_eq!(d.alternatives.len(), 6, "{d:?}");
        assert_eq!(d.alternatives[0], "322222");
    }

    #[test]
    fn special_runner_ups_and_the_stop_step_yield_no_alternative() {
        // An unknown runner-up names no glyph, an end-of-line runner-up
        // would only truncate, and substituting the stop step has no
        // complete transcript: none of them is an alternative.
        let mut r = rigged_reader(vec![
            (18, 0.99, 19, 0.001),
            (678, 0.92, 3, 0.06),
            (29, 0.99, 19, 0.001),
            (24, 0.92, 2, 0.06),
            (2, 0.99, 18, 0.001),
        ]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("2x=8"));
        assert_eq!(d.runner_ids[1], 3);
        assert_eq!(d.runner_ids[3], 2);
        assert!(d.alternatives.is_empty(), "{d:?}");
    }

    #[test]
    fn a_forced_continuation_redecodes_the_suffix() {
        // Forcing the runner-up 8 at the x position re-decodes the rest
        // of the line as 28 = 2, a complete alternative no single-token
        // substitution of the greedy suffix could produce.
        let mut r = OnnxReader::new(bundle(), ContFake);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("2x=8"));
        assert_eq!(d.continuations, ["28=2"], "{d:?}");
        assert_eq!(d.alternatives.first().map(String::as_str), Some("28=2"), "{d:?}");
        assert!(d.alternatives.contains(&"28=8".to_string()), "{d:?}");
    }

    #[test]
    fn low_confidence_stays_grey_with_spans() {
        let mut r = reader(vec![(18, 0.99), (678, 0.5), (29, 0.99), (24, 0.99), (2, 0.99)]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::LowConfidence));
        assert_eq!(d.uncertain.len(), 1);
        assert_eq!(&d.text.clone().unwrap()[d.uncertain[0].span.from..d.uncertain[0].span.to], "x");
        assert_eq!(d.read().confidence, Confidence::Unsure);
        assert!(crate::reader::transcript(&d.read(), TextFormat::Latex).is_none());
    }

    #[test]
    fn degenerate_no_eos_and_session_failure_stay_grey() {
        let mut r = reader(vec![(678, 0.99)]);
        assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::Degenerate));
        let mut cyc = OnnxReader::new(bundle(), Fake { script: vec![(17, 0.99), (18, 0.99)], at: 0, fail: false, cycle: true, cancel_at: None, cancel_flag: None });
        assert_eq!(cyc.read_detailed(&ink_input()).why, Some(Why::NoEos));
        let mut bad = reader(vec![(18, 0.99), (2, 0.99)]);
        bad.session.fail = true;
        assert_eq!(bad.read_detailed(&ink_input()).why, Some(Why::Session));
        let mut blank = ink_input();
        blank.pixels = vec![255u8; WIDTH * HEIGHT];
        assert_eq!(reader(vec![(18, 0.99), (2, 0.99)]).read_detailed(&blank).why, Some(Why::Blank));
    }

    #[test]
    fn calibration_gates_only_when_verified_for_this_bundle() {
        let good = format!("x|checkpoint=sha256-{}|state=ready", &bundle_digest()[..16]);
        let mut r = reader(vec![(18, 0.95), (2, 0.99)]);
        r.calibration = Some(Calibration { threshold: 0.99, recognizer: good.clone() });
        assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::LowConfidence));
        let mut r = reader(vec![(18, 0.95), (2, 0.99)]);
        r.calibration = Some(Calibration { threshold: 0.9, recognizer: good });
        assert_eq!(r.read_detailed(&ink_input()).why, None);
        let mut r = reader(vec![(18, 0.99), (2, 0.99)]);
        r.calibration = Some(Calibration { threshold: 0.9, recognizer: "checkpoint=sha256-0000000000000000".into() });
        assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::UnverifiedCalibration));
        let parsed = Calibration::parse("{\"doubtfulThreshold\":0.9,\"recognizer\":\"checkpoint=sha256-67e3920a0fa4fa4c\"}").unwrap();
        assert!(parsed.verified_for(&bundle()));
        // The Platt constants were fitted for the previous bundle and are not
        // refitted; this checks the mapping's formula, not this bundle's
        // calibrated correctness.
        assert!((calibrated(0.9).unwrap() - 0.752).abs() < 0.01);
        assert!(calibrated(2.0).is_none());
    }

    #[test]
    fn unknown_and_special_emissions_stay_grey() {
        // Review repro: every probability confident, yet the unknown
        // glyph must refuse the line instead of vanishing from it.
        let mut r = reader(vec![(18, 0.99), (3, 0.99), (29, 0.99), (24, 0.99), (2, 0.99)]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::UnknownToken), "{d:?}");
        assert!(d.min_prob.unwrap() > 0.98, "unk probability counts: {d:?}");
        assert_eq!(d.read().confidence, Confidence::Unsure);
        assert!(crate::reader::transcript(&d.read(), TextFormat::Latex).is_none());
        for special in [BOS as i32, PAD as i32] {
            let mut r = reader(vec![(18, 0.99), (special, 0.99), (2, 0.99)]);
            assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::UnknownToken));
        }
        // The unknown token's own probability is the line minimum.
        let mut r = reader(vec![(18, 0.99), (3, 0.5), (2, 0.99)]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::UnknownToken));
        assert!(d.min_prob.unwrap() < 0.6, "{d:?}");
    }

    #[test]
    fn unsure_stop_and_max_steps_stay_grey() {
        let mut r = reader(vec![(18, 0.99), (678, 0.99), (2, 0.05)]);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::LowConfidence), "{d:?}");
        assert!(d.min_prob.unwrap() < 0.1, "EOS probability gates: {d:?}");
        assert_eq!(d.read().confidence, Confidence::Unsure);
        let mut cyc = OnnxReader::new(bundle(), Fake { script: vec![(17, 0.99), (18, 0.99)], at: 0, fail: false, cycle: true, cancel_at: None, cancel_flag: None });
        assert_eq!(cyc.read_detailed(&ink_input()).why, Some(Why::NoEos));
        assert_eq!(cyc.session.at, MAX_TOKENS, "the cap stops the decode");
    }

    #[test]
    fn calibration_floor_and_exact_recognizer_hold() {
        let exact = format!("checkpoint=sha256-{}|state=ready", &bundle_digest()[..16]);
        // Review repro: a crafted threshold must not lower the gate.
        let mut r = reader(vec![(18, 0.5), (2, 0.99)]);
        r.calibration = Some(Calibration { threshold: 0.01, recognizer: exact.clone() });
        assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::LowConfidence));
        // Above the compiled floor the clamped gate still passes.
        let mut r = reader(vec![(18, 0.95), (2, 0.99)]);
        r.calibration = Some(Calibration { threshold: 0.01, recognizer: exact.clone() });
        assert_eq!(r.read_detailed(&ink_input()).why, None);
        // A substring borrow of the digest is not an identity.
        let borrowed = format!("anything checkpoint=sha256-{} x", &bundle_digest()[..16]);
        let mut r = reader(vec![(18, 0.99), (2, 0.99)]);
        r.calibration = Some(Calibration { threshold: 0.9, recognizer: borrowed });
        assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::UnverifiedCalibration));
        assert!(!Calibration { threshold: 0.9, recognizer: format!("x checkpoint=sha256-{}", &bundle_digest()[..16]) }.verified_for(&bundle()));
        assert!(Calibration { threshold: 0.9, recognizer: format!("checkpoint=sha256-{}", bundle_digest()) }.verified_for(&bundle()));
    }

    #[test]
    fn calibration_coverage_requires_pin_and_manifest_entry() {
        let zeros = "0000000000000000000000000000000000000000000000000000000000000000";
        // The previous bundle's calibration file, stamped for another digest.
        let previous = "cc33ddf19fa4d1aec38b0123fc0e3e5e90c09298d3420160f386ea400f14c005";
        assert_eq!(calibration_coverage(None, None), Ok(()));
        assert_eq!(calibration_coverage(Some(zeros), Some(zeros)), Err(BundleError::Mismatch(CALIBRATION_FILE)));
        assert_eq!(calibration_coverage(None, Some(zeros)), Err(BundleError::BadManifest));
        match CALIBRATION_SHA256 {
            Some(pin) => {
                assert_eq!(calibration_coverage(Some(pin), Some(pin)), Ok(()));
                assert_eq!(calibration_coverage(Some(zeros), Some(pin)), Err(BundleError::Mismatch(CALIBRATION_FILE)));
                assert_eq!(calibration_coverage(Some(pin), None), Err(BundleError::BadManifest));
                assert_eq!(calibration_coverage(Some(pin), Some(zeros)), Err(BundleError::BadManifest));
                assert_eq!(calibration_coverage(None, Some(pin)), Err(BundleError::BadManifest));
            }
            None => {
                // No calibration is fitted for this bundle, so the previous
                // bundle's file must refuse to load rather than load and
                // refuse every line.
                assert_eq!(calibration_coverage(Some(previous), Some(previous)), Err(BundleError::Mismatch(CALIBRATION_FILE)));
                assert_eq!(calibration_coverage(Some(previous), None), Err(BundleError::Mismatch(CALIBRATION_FILE)));
            }
        }
    }

    #[test]
    fn cancellation_between_steps_discards_the_decode() {
        let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let mut r = reader(vec![(18, 0.99), (678, 0.99), (29, 0.99), (24, 0.99), (2, 0.99)]);
        r.session.cancel_at = Some(1);
        r.session.cancel_flag = Some(flag.clone());
        r.set_cancel(flag);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::Cancelled), "{d:?}");
        assert_eq!(r.session.at, 2, "poll before step 2 stops the decode");
        assert_eq!(d.read().confidence, Confidence::Unsure);
        let preset = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true));
        let mut r = reader(vec![(18, 0.99), (2, 0.99)]);
        r.set_cancel(preset);
        assert_eq!(r.read_detailed(&ink_input()).why, Some(Why::Cancelled));
        assert_eq!(r.session.at, 0, "no step runs on a stale batch");
    }

    #[test]
    fn detokenize_spaces_after_control_words_and_maps_infin() {
        let (text, spans) = detokenize(&[279, 678], &[0.9, 0.8], &table());
        assert_eq!(text, "\\frac x");
        assert_eq!(spans.len(), 2);
        let (text, _) = detokenize(&[317], &[0.9], &table());
        assert_eq!(text, "\\infty");
        // An unknown token counts toward confidence; it is never dropped.
        assert_eq!(content_prob(&[3, 18], &[0.1, 0.7], &table()), Some(0.1));
        assert_eq!(content_prob(&[18, 2], &[0.7, 0.2], &table()), Some(0.2));
    }

    #[test]
    fn a_foreign_bundle_is_refused() {
        let dir = std::env::temp_dir().join(format!("smartnotes-bundle-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (name, _) in PINNED {
            std::fs::write(dir.join(name), b"wrong").unwrap();
        }
        std::fs::write(dir.join("MANIFEST.json"), "{}").unwrap();
        assert_eq!(Bundle::load(&dir).unwrap_err(), BundleError::Mismatch("config.json"));
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(Bundle::load(Path::new("/nonexistent-smartnotes-bundle")).unwrap_err(), BundleError::Missing("config.json"));
    }

    /// Token script for `text` at full confidence, plus the EOS stop.
    fn sure_script(ids: &[i32]) -> Vec<(i32, f64)> {
        let mut script: Vec<(i32, f64)> = ids.iter().map(|&id| (id, 0.99)).collect();
        script.push((EOS as i32, 0.99));
        script
    }

    /// `-\\frac{x+1}{2}=4` in the test table above.
    fn minus_frac_script() -> Vec<(i32, f64)> {
        sure_script(&[12, 279, 13, 678, 11, 17, 14, 13, 18, 14, 29, 20])
    }

    fn stroke_input(strokes: Vec<Vec<[f32; 2]>>) -> Input {
        let mut input = ink_input();
        input.strokes = strokes.into_iter().map(|points| crate::line_input::Stroke { points }).collect();
        input
    }

    /// Stroke geometry authored in the old 160-wide bitmap space, scaled
    /// into the native bitmap space the guard measures: its thresholds
    /// key on the input width, so the authored shape must move with it.
    fn scaled_to_native(strokes: Vec<Vec<[f32; 2]>>) -> Vec<Vec<[f32; 2]>> {
        let s = WIDTH as f32 / 160.0;
        strokes.into_iter().map(|stroke| stroke.into_iter().map(|p| [p[0] * s, p[1] * s]).collect()).collect()
    }

    /// A line-initial stacked fraction: tall numerator ink above a wide
    /// flat bar, tall denominator ink below it, nothing to its left.
    fn line_initial_frac_strokes() -> Vec<Vec<[f32; 2]>> {
        scaled_to_native(vec![
            vec![[32.0, 14.0], [64.0, 14.0], [64.0, 29.0], [32.0, 29.0]],
            vec![[24.0, 33.0], [82.0, 33.0]],
            vec![[47.0, 37.0], [61.0, 37.0], [61.0, 52.0], [47.0, 52.0]],
            vec![[88.0, 26.0], [108.0, 26.0]],
            vec![[88.0, 35.0], [108.0, 35.0]],
            vec![[116.0, 12.0], [136.0, 34.0]],
        ])
    }

    #[test]
    fn leading_minus_on_line_initial_fraction_stays_grey() {
        // The diagnostic pattern: a confident `-\\frac...` claim over ink
        // whose leftmost stroke is the fraction bar. The guard refuses
        // the line without touching the evidence: text and minimum
        // probability stay exactly as decoded.
        let mut r = reader(minus_frac_script());
        let input = stroke_input(line_initial_frac_strokes());
        let d = r.read_detailed(&input);
        assert_eq!(d.why, Some(Why::UnsupportedLeadingMinus), "{d:?}");
        assert_eq!(d.text.as_deref(), Some("-\\frac{x+1}{2}=4"));
        assert!(d.min_prob.unwrap() > 0.98, "confidence untouched: {d:?}");
        assert_eq!(d.uncertain.len(), 1);
        assert_eq!(&d.text.clone().unwrap()[d.uncertain[0].span.from..d.uncertain[0].span.to], "-");
        assert_eq!(d.read().confidence, Confidence::Unsure);
        assert!(crate::reader::transcript(&d.read(), TextFormat::Latex).is_none());
    }

    #[test]
    fn diagnostic_fraction_ink_with_leading_minus_stays_grey() {
        // The two confident-wrong lines from the frozen Calc I
        // diagnostic, replayed through a scripted session emitting the
        // exact diagnostic transcripts over the exact diagnostic ink.
        let cases = crate::bench::calc_i();
        let alg = cases.iter().find(|c| c.name == "alg-frac-stack").unwrap();
        let mut r = reader(minus_frac_script());
        let d = r.read_detailed(alg.input.as_ref().unwrap());
        assert_eq!(d.why, Some(Why::UnsupportedLeadingMinus), "{d:?}");
        assert_eq!(d.text.as_deref(), Some("-\\frac{x+1}{2}=4"));
        let der = cases.iter().find(|c| c.name == "der-poly").unwrap();
        let der_script = sure_script(&[12, 279, 13, 25, 14, 13, 25, 678, 14, 22, 678, 15, 13, 18, 14, 23, 29, 18, 678]);
        let mut r = reader(der_script);
        let d = r.read_detailed(der.input.as_ref().unwrap());
        assert_eq!(d.why, Some(Why::UnsupportedLeadingMinus), "{d:?}");
        assert_eq!(d.text.as_deref(), Some("-\\frac{d}{dx}(x^{2})=2x"));
    }

    #[test]
    fn authentic_minus_before_fraction_stays_sure() {
        // A genuine leading minus is its own stroke left of the bar, so
        // the bar is not line-initial and the guard must not fire.
        let mut strokes = scaled_to_native(vec![vec![[10.0, 33.0], [28.0, 33.0]]]);
        strokes.extend(line_initial_frac_strokes());
        let mut r = reader(minus_frac_script());
        let d = r.read_detailed(&stroke_input(strokes));
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.read().text.as_deref(), Some("-\\frac{x+1}{2}=4"));
        assert_eq!(d.read().confidence, Confidence::Sure);
    }

    #[test]
    fn leading_minus_without_fraction_and_fraction_without_minus_stay_sure() {
        // The guard needs both halves of the conflict: a claimed leading
        // minus and an observed line-initial stacked fraction.
        let mut r = reader(sure_script(&[12, 18, 678, 29, 24]));
        let d = r.read_detailed(&stroke_input(line_initial_frac_strokes()));
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("-2x=8"));
        let mut r = reader(sure_script(&[279, 13, 678, 11, 17, 14, 13, 18, 14, 29, 20]));
        let d = r.read_detailed(&stroke_input(line_initial_frac_strokes()));
        assert_eq!(d.why, None, "{d:?}");
        assert_eq!(d.text.as_deref(), Some("\\frac{x+1}{2}=4"));
    }

    #[test]
    fn inconclusive_fraction_geometry_preserves_the_read() {
        // No stroke geometry at all: nothing can be proved.
        let mut r = reader(minus_frac_script());
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, None, "{d:?}");
        // Ink below the bar missing: not a stacked fraction.
        let strokes = scaled_to_native(vec![
            vec![[32.0, 14.0], [64.0, 29.0]],
            vec![[24.0, 33.0], [82.0, 33.0]],
        ]);
        let mut r = reader(minus_frac_script());
        let d = r.read_detailed(&stroke_input(strokes));
        assert_eq!(d.why, None, "{d:?}");
        // Ink left of the bar: the fraction is not line-initial.
        let mut strokes = scaled_to_native(vec![vec![[4.0, 12.0], [14.0, 52.0]]]);
        strokes.extend(line_initial_frac_strokes());
        let mut r = reader(minus_frac_script());
        let d = r.read_detailed(&stroke_input(strokes));
        assert_eq!(d.why, None, "{d:?}");
    }

    fn install_root(tag: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!("smartnotes-install-test-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        root
    }

    /// Writes a structurally complete bundle directory. The encoder
    /// content doubles as the good marker the fake validator accepts;
    /// real pinned files cannot be forged here, so the swap logic is
    /// exercised against the same completeness rules with this stand-in
    /// while the public path below uses the real pinned checks.
    fn write_bundle(dir: &Path, encoder: &[u8], config: &[u8]) {
        std::fs::create_dir_all(dir).unwrap();
        for (name, _) in PINNED {
            let bytes = if name == ENCODER_FILE {
                encoder
            } else if name == CONFIG_FILE {
                config
            } else {
                b"file"
            };
            std::fs::write(dir.join(name), bytes).unwrap();
        }
        std::fs::write(dir.join(MANIFEST_FILE), b"{}").unwrap();
    }

    fn fake_validate(dir: &Path) -> Result<(), BundleError> {
        for &name in &required_files() {
            if !dir.join(name).is_file() {
                return Err(BundleError::Missing(name));
            }
        }
        if std::fs::read(dir.join(ENCODER_FILE)).unwrap_or_default().as_slice() != b"good-bundle".as_slice() {
            return Err(BundleError::Mismatch(ENCODER_FILE));
        }
        Ok(())
    }

    fn bundle_bytes(dir: &Path) -> Vec<(String, Vec<u8>)> {
        candidate_files()
            .iter()
            .filter_map(|name| std::fs::read(dir.join(name)).ok().map(|bytes| (name.to_string(), bytes)))
            .collect()
    }

    #[test]
    fn install_refuses_partial_and_corrupt_imports_and_keeps_the_working_bundle() {
        let root = install_root("refused");
        let dst = root.join("reader");
        let src = root.join("offered");
        // A note beside the bundle, as in the app's files dir.
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
        write_bundle(&dst, b"good-bundle", b"installed-config");
        let installed = bundle_bytes(&dst);

        // Partial: two files pushed, the rest not yet.
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(src.join(ENCODER_FILE), b"good-bundle").unwrap();
        std::fs::write(src.join(CONFIG_FILE), b"new-config").unwrap();
        assert_eq!(
            install_bundle_with(Some(&src), &dst, &fake_validate),
            Err(InstallError::Refused(BundleError::Missing("decoder_step_int8.onnx")))
        );
        assert_eq!(bundle_bytes(&dst), installed);
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());
        // The offered source is untouched, ready for the push to finish.
        assert_eq!(std::fs::read(src.join(ENCODER_FILE)).unwrap(), b"good-bundle".to_vec());

        // Complete but corrupt: every file present, encoder altered.
        write_bundle(&src, b"corrupt", b"new-config");
        assert_eq!(
            install_bundle_with(Some(&src), &dst, &fake_validate),
            Err(InstallError::Refused(BundleError::Mismatch(ENCODER_FILE)))
        );
        assert_eq!(bundle_bytes(&dst), installed);
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());

        // Retry with the offer fixed installs whole, bundle files only.
        write_bundle(&src, b"good-bundle", b"new-config");
        std::fs::write(src.join(CALIBRATION_FILE), b"calibration").unwrap();
        std::fs::write(src.join("stray.txt"), b"not a bundle file").unwrap();
        assert_eq!(install_bundle_with(Some(&src), &dst, &fake_validate), Ok(InstallOutcome::Installed));
        let now = bundle_bytes(&dst);
        assert!(now.contains(&(CONFIG_FILE.to_string(), b"new-config".to_vec())));
        assert!(now.contains(&(CALIBRATION_FILE.to_string(), b"calibration".to_vec())));
        assert!(!dst.join("stray.txt").exists());
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn install_recovers_an_interrupted_swap_and_no_source_keeps_the_bundle() {
        let root = install_root("recover");
        let dst = root.join("reader");
        let old = root.join("reader.old");
        let tmp = root.join("reader.tmp");
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();

        // Died between setting the working bundle aside and landing the
        // new one: the set-aside bundle is the last working one.
        write_bundle(&old, b"good-bundle", b"working-config");
        write_bundle(&tmp, b"good-bundle", b"staged-config");
        assert_eq!(install_bundle_with(None, &dst, &fake_validate), Ok(InstallOutcome::NoSource));
        assert_eq!(std::fs::read(dst.join(CONFIG_FILE)).unwrap(), b"working-config".to_vec());
        assert!(!tmp.exists());
        assert!(!old.exists());

        // No import offered (or offered from a place that is not there):
        // the recovered bundle stays exactly as it was.
        let working = bundle_bytes(&dst);
        assert_eq!(install_bundle_with(None, &dst, &fake_validate), Ok(InstallOutcome::NoSource));
        assert_eq!(install_bundle_with(Some(&root.join("absent")), &dst, &fake_validate), Ok(InstallOutcome::NoSource));
        assert_eq!(bundle_bytes(&dst), working);

        // Died after the new bundle landed: installed verifies, so the
        // set-aside predecessor is only cleanup still owed.
        write_bundle(&old, b"corrupt", b"predecessor-config");
        assert_eq!(install_bundle_with(None, &dst, &fake_validate), Ok(InstallOutcome::NoSource));
        assert_eq!(bundle_bytes(&dst), working);
        assert!(!old.exists());

        // Installed no longer verifies but its predecessor still does:
        // the predecessor goes back.
        write_bundle(&dst, b"corrupt", b"broken-config");
        write_bundle(&old, b"good-bundle", b"working-config");
        assert_eq!(install_bundle_with(None, &dst, &fake_validate), Ok(InstallOutcome::NoSource));
        assert_eq!(bundle_bytes(&dst), working);
        assert!(!old.exists());
        assert!(!tmp.exists());
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn install_into_an_empty_place_copies_only_bundle_files() {
        let root = install_root("fresh");
        let dst = root.join("reader");
        let src = root.join("offered");
        write_bundle(&src, b"good-bundle", b"only-config");
        std::fs::write(src.join("stray.txt"), b"not a bundle file").unwrap();
        assert_eq!(install_bundle_with(Some(&src), &dst, &fake_validate), Ok(InstallOutcome::Installed));
        assert_eq!(bundle_bytes(&dst), bundle_bytes(&src));
        assert!(!dst.join("stray.txt").exists());
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn install_with_the_pinned_validator_refuses_a_foreign_bundle() {
        let root = install_root("foreign");
        let dst = root.join("reader");
        let src = root.join("offered");
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
        write_bundle(&dst, b"installed-encoder", b"installed-config");
        let installed = bundle_bytes(&dst);

        // A complete-looking foreign bundle fails the pinned digests on
        // the staged copy, so the installed bundle is never replaced.
        write_bundle(&src, b"foreign-encoder", b"foreign-config");
        assert_eq!(
            install_bundle(Some(&src), &dst),
            Err(InstallError::Refused(BundleError::Mismatch(CONFIG_FILE)))
        );
        assert_eq!(bundle_bytes(&dst), installed);
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());

        // With nothing installed, a refusal installs nothing at all.
        let fresh = root.join("fresh");
        assert_eq!(
            install_bundle(Some(&src), &fresh),
            Err(InstallError::Refused(BundleError::Mismatch(CONFIG_FILE)))
        );
        assert!(!fresh.exists());
        assert!(!root.join("fresh.tmp").exists());
        assert!(!root.join("fresh.old").exists());

        // Offering the install dir itself is not an import.
        assert_eq!(install_bundle(Some(&dst), &dst), Err(InstallError::InvalidPath));
        assert_eq!(bundle_bytes(&dst), installed);
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Validator stand-in for recovery tests: `io-error` encoder bytes
    /// make validation indeterminate, exactly as a failed read does.
    fn io_or_fake_validate(dir: &Path) -> Result<(), BundleError> {
        for &name in &required_files() {
            if !dir.join(name).is_file() {
                return Err(BundleError::Missing(name));
            }
        }
        let encoder = std::fs::read(dir.join(ENCODER_FILE)).unwrap_or_default();
        if encoder.as_slice() == b"io-error".as_slice() {
            return Err(BundleError::Io);
        }
        if encoder.as_slice() != b"good-bundle".as_slice() {
            return Err(BundleError::Mismatch(ENCODER_FILE));
        }
        Ok(())
    }

    fn sparse_file(path: &Path, len: u64) {
        let file = std::fs::File::create(path).unwrap();
        file.set_len(len).unwrap();
    }

    #[test]
    fn overlapping_installs_are_serialized_in_core() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Arc, Barrier};
        let root = install_root("overlap");
        let dst = root.join("reader");
        let src = root.join("offered");
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
        write_bundle(&src, b"good-bundle", b"overlap-config");
        let current = Arc::new(AtomicUsize::new(0));
        let peak = Arc::new(AtomicUsize::new(0));
        let start = Arc::new(Barrier::new(4));
        let mut handles = Vec::new();
        for _ in 0..4 {
            let (current, peak, start) = (current.clone(), peak.clone(), start.clone());
            let (src, dst) = (src.clone(), dst.clone());
            handles.push(std::thread::spawn(move || {
                let validate = |dir: &Path| {
                    let now = current.fetch_add(1, Ordering::SeqCst) + 1;
                    peak.fetch_max(now, Ordering::SeqCst);
                    std::thread::sleep(std::time::Duration::from_millis(75));
                    current.fetch_sub(1, Ordering::SeqCst);
                    fake_validate(dir)
                };
                start.wait();
                install_bundle_with(Some(&src), &dst, &validate)
            }));
        }
        for handle in handles {
            assert_eq!(handle.join().unwrap(), Ok(InstallOutcome::Installed));
        }
        assert_eq!(peak.load(Ordering::SeqCst), 1, "validations overlapped");
        assert_eq!(bundle_bytes(&dst), bundle_bytes(&src));
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn install_refuses_source_path_aliases_before_touching_anything() {
        let root = install_root("alias");
        let dst = root.join("reader");
        let old = root.join("reader.old");
        let tmp = root.join("reader.tmp");
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
        write_bundle(&dst, b"good-bundle", b"installed-config");
        write_bundle(&old, b"good-bundle", b"set-aside-config");
        // The offer lives at the staging path: recovery would sweep
        // staging, and must never learn to see this as the offer.
        write_bundle(&tmp, b"good-bundle", b"offered-config");
        let (installed, set_aside, offered) = (bundle_bytes(&dst), bundle_bytes(&old), bundle_bytes(&tmp));

        // The same directory spelled through `..`.
        std::fs::create_dir_all(root.join("sub")).unwrap();
        let dotted = root.join("sub").join("..").join("reader");
        assert_eq!(install_bundle_with(Some(&dotted), &dst, &fake_validate), Err(InstallError::InvalidPath));
        assert_eq!(bundle_bytes(&dst), installed);
        assert_eq!(bundle_bytes(&old), set_aside);
        assert_eq!(bundle_bytes(&tmp), offered);

        // An offer nested inside the installed bundle.
        let nested = dst.join("offered");
        write_bundle(&nested, b"good-bundle", b"nested-config");
        assert_eq!(install_bundle_with(Some(&nested), &dst, &fake_validate), Err(InstallError::InvalidPath));
        assert_eq!(std::fs::read(nested.join(CONFIG_FILE)).unwrap(), b"nested-config".to_vec());
        assert_eq!(bundle_bytes(&dst), installed);

        // An offer containing the installed bundle.
        assert_eq!(install_bundle_with(Some(&root), &dst, &fake_validate), Err(InstallError::InvalidPath));
        assert_eq!(bundle_bytes(&dst), installed);
        assert_eq!(bundle_bytes(&old), set_aside);
        assert_eq!(bundle_bytes(&tmp), offered);
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn install_refuses_symlinked_aliases_and_symlinked_bundle_files() {
        use std::os::unix::fs::symlink;
        let root = install_root("linkalias");
        let dst = root.join("reader");
        let old = root.join("reader.old");
        let tmp = root.join("reader.tmp");
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
        write_bundle(&dst, b"good-bundle", b"installed-config");
        write_bundle(&old, b"good-bundle", b"sentinel-config");
        // Sentinel preservation: the offer is exactly where recovery
        // sweeps staging. Refusal must leave every byte in place.
        write_bundle(&tmp, b"good-bundle", b"offered-config");
        let (installed, sentinel, offered) = (bundle_bytes(&dst), bundle_bytes(&old), bundle_bytes(&tmp));
        for target in [&dst, &tmp, &old] {
            let link = root.join("offer-link");
            let _ = std::fs::remove_file(&link);
            symlink(target, &link).unwrap();
            assert_eq!(install_bundle_with(Some(&link), &dst, &fake_validate), Err(InstallError::InvalidPath));
            assert_eq!(bundle_bytes(&dst), installed);
            assert_eq!(bundle_bytes(&old), sentinel);
            assert_eq!(bundle_bytes(&tmp), offered);
        }
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);

        // A bundle file that is itself a link, behind a real offer dir.
        let root = install_root("linkfile");
        let dst = root.join("reader");
        let src = root.join("offered");
        write_bundle(&dst, b"good-bundle", b"installed-config");
        let installed = bundle_bytes(&dst);
        write_bundle(&src, b"good-bundle", b"real-config");
        let linked = root.join("linked-config.json");
        std::fs::write(&linked, b"linked-config").unwrap();
        std::fs::remove_file(src.join(CONFIG_FILE)).unwrap();
        symlink(&linked, src.join(CONFIG_FILE)).unwrap();
        assert_eq!(install_bundle_with(Some(&src), &dst, &fake_validate), Err(InstallError::InvalidPath));
        assert_eq!(bundle_bytes(&dst), installed);
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());
        assert!(std::fs::symlink_metadata(src.join(CONFIG_FILE)).unwrap().file_type().is_symlink());
        let _ = std::fs::remove_dir_all(&root);

        // A bundle file linked into staging: recovery would sweep the
        // link's target, so the alias is refused before it runs. The
        // installed-valid state below is exactly the one whose
        // recovery sweeps both staging and the set-aside bundle.
        let root = install_root("linktarget");
        let dst = root.join("reader");
        let old = root.join("reader.old");
        let tmp = root.join("reader.tmp");
        write_bundle(&dst, b"good-bundle", b"installed-config");
        write_bundle(&old, b"good-bundle", b"sentinel-config");
        write_bundle(&tmp, b"good-bundle", b"staged-target-config");
        let (installed, sentinel, staged) = (bundle_bytes(&dst), bundle_bytes(&old), bundle_bytes(&tmp));
        let src = root.join("offered");
        write_bundle(&src, b"good-bundle", b"real-config");
        std::fs::remove_file(src.join(CONFIG_FILE)).unwrap();
        symlink(tmp.join(CONFIG_FILE), src.join(CONFIG_FILE)).unwrap();
        assert_eq!(install_bundle_with(Some(&src), &dst, &fake_validate), Err(InstallError::InvalidPath));
        assert_eq!(bundle_bytes(&dst), installed);
        assert_eq!(bundle_bytes(&old), sentinel);
        assert_eq!(bundle_bytes(&tmp), staged);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn install_recovery_preserves_the_set_aside_bundle_on_validation_io() {
        // Installed definitely corrupt, set-aside sentinel unreadable:
        // indeterminate is not disproof, so nothing is swept or swapped.
        {
            let root = install_root("sentinel");
            let dst = root.join("reader");
            let old = root.join("reader.old");
            let tmp = root.join("reader.tmp");
            std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
            write_bundle(&dst, b"corrupt", b"broken-config");
            write_bundle(&old, b"io-error", b"sentinel-config");
            write_bundle(&tmp, b"good-bundle", b"staged-config");
            assert_eq!(install_bundle_with(None, &dst, &io_or_fake_validate), Err(InstallError::Io));
            assert_eq!(std::fs::read(old.join(CONFIG_FILE)).unwrap(), b"sentinel-config".to_vec());
            assert_eq!(std::fs::read(old.join(ENCODER_FILE)).unwrap(), b"io-error".to_vec());
            assert_eq!(std::fs::read(dst.join(CONFIG_FILE)).unwrap(), b"broken-config".to_vec());
            assert_eq!(std::fs::read(tmp.join(CONFIG_FILE)).unwrap(), b"staged-config".to_vec());
            // Once validation can complete again, definite handling resumes.
            write_bundle(&old, b"good-bundle", b"sentinel-config");
            assert_eq!(install_bundle_with(None, &dst, &io_or_fake_validate), Ok(InstallOutcome::NoSource));
            assert_eq!(std::fs::read(dst.join(CONFIG_FILE)).unwrap(), b"sentinel-config".to_vec());
            assert!(!old.exists());
            assert!(!tmp.exists());
            assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
            let _ = std::fs::remove_dir_all(&root);
        }
        // Installed indeterminate, set-aside valid: still no mutation.
        {
            let root = install_root("sentinel2");
            let dst = root.join("reader");
            let old = root.join("reader.old");
            let tmp = root.join("reader.tmp");
            write_bundle(&dst, b"io-error", b"indeterminate-config");
            write_bundle(&old, b"good-bundle", b"working-config");
            write_bundle(&tmp, b"good-bundle", b"staged-config");
            assert_eq!(install_bundle_with(None, &dst, &io_or_fake_validate), Err(InstallError::Io));
            assert_eq!(std::fs::read(dst.join(CONFIG_FILE)).unwrap(), b"indeterminate-config".to_vec());
            assert_eq!(std::fs::read(old.join(CONFIG_FILE)).unwrap(), b"working-config".to_vec());
            assert_eq!(std::fs::read(tmp.join(CONFIG_FILE)).unwrap(), b"staged-config".to_vec());
            let _ = std::fs::remove_dir_all(&root);
        }
        // Nothing installed, set-aside indeterminate: preserved at the
        // set-aside path rather than restored on a guess or deleted.
        {
            let root = install_root("sentinel3");
            let dst = root.join("reader");
            let old = root.join("reader.old");
            let tmp = root.join("reader.tmp");
            write_bundle(&old, b"io-error", b"sentinel-config");
            write_bundle(&tmp, b"good-bundle", b"staged-config");
            assert_eq!(install_bundle_with(None, &dst, &io_or_fake_validate), Err(InstallError::Io));
            assert_eq!(std::fs::read(old.join(CONFIG_FILE)).unwrap(), b"sentinel-config".to_vec());
            assert_eq!(std::fs::read(old.join(ENCODER_FILE)).unwrap(), b"io-error".to_vec());
            assert!(!dst.exists());
            assert_eq!(std::fs::read(tmp.join(CONFIG_FILE)).unwrap(), b"staged-config".to_vec());
            let _ = std::fs::remove_dir_all(&root);
        }
    }

    #[test]
    fn install_refuses_oversized_offers_before_copying_a_byte() {
        let root = install_root("oversized");
        let dst = root.join("reader");
        let src = root.join("offered");
        std::fs::write(root.join("a-note.json"), b"keep me").unwrap();
        write_bundle(&dst, b"good-bundle", b"installed-config");
        let installed = bundle_bytes(&dst);
        write_bundle(&src, b"good-bundle", b"offered-config");
        sparse_file(&src.join(ENCODER_FILE), MAX_MODEL_FILE_BYTES + 1);
        assert_eq!(
            install_bundle_with(Some(&src), &dst, &fake_validate),
            Err(InstallError::Refused(BundleError::Oversized(ENCODER_FILE)))
        );
        assert_eq!(bundle_bytes(&dst), installed);
        assert!(!root.join("reader.tmp").exists());
        assert!(!root.join("reader.old").exists());
        assert_eq!(std::fs::metadata(src.join(ENCODER_FILE)).unwrap().len(), MAX_MODEL_FILE_BYTES + 1);
        assert_eq!(std::fs::read(root.join("a-note.json")).unwrap(), b"keep me".to_vec());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn staged_copy_and_bounded_reads_stop_at_their_byte_caps() {
        let root = install_root("caps");
        let from = root.join("from.bin");
        let to = root.join("to.bin");
        std::fs::write(&from, b"0123456789ABCDEFGHIJ").unwrap();
        // Through-copy: the chunk past the cap is never written.
        assert_eq!(stage_file_bounded(&from, &to, 10, 10), Err(StageError::Oversized));
        assert!(std::fs::metadata(&to).unwrap().len() <= 10);
        // Within both caps the copy is whole.
        assert_eq!(stage_file_bounded(&from, &to, 64, 64), Ok(20));
        assert_eq!(std::fs::read(&to).unwrap(), b"0123456789ABCDEFGHIJ".to_vec());
        // Loader-side helpers refuse past their caps the same way.
        assert_eq!(read_bounded(&from, 10), Err(BoundedError::Oversized));
        assert_eq!(sha256_file_bounded(&from, 10), Err(BoundedError::Oversized));
        assert_eq!(sha256_file_bounded(&from, 64).unwrap(), sha256_hex(b"0123456789ABCDEFGHIJ"));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn loader_refuses_an_oversized_bundle_file_from_metadata() {
        let root = install_root("bigload");
        let dir = root.join("reader");
        std::fs::create_dir_all(&dir).unwrap();
        sparse_file(&dir.join(CONFIG_FILE), MAX_JSON_FILE_BYTES + 1);
        assert_eq!(Bundle::load(&dir).unwrap_err(), BundleError::Oversized(CONFIG_FILE));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn continuation_cancel_and_session_error_fail_closed_and_low_conf_skips_rollouts() {
        struct CountingContFake {
            steps: usize,
            cancel_on_cont: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
            fail_on_cont: bool,
            greedy_prob: f64,
        }
        impl StepSession for CountingContFake {
            fn encode(&mut self, _pixels: &[f32]) -> Option<Vec<f32>> {
                Some(vec![0.0; CROSS_LEN])
            }
            fn step(
                &mut self,
                token_id: i64,
                step_pos: i64,
                _mask: &[f32],
                _past: &[f32],
                _cross: &[f32],
            ) -> Option<(Vec<f32>, Vec<f32>)> {
                self.steps += 1;
                if step_pos >= 2 && token_id == 25 {
                    // We are inside the forced continuation after forcing runner-up '9' (id 25).
                    if self.fail_on_cont {
                        return None;
                    }
                    if let Some(flag) = &self.cancel_on_cont {
                        flag.store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                }
                let (id, p, runner, rprob) = match step_pos {
                    0 => (18, 0.99, 19, 0.001),                    // '2'
                    1 => (678, self.greedy_prob, 25, 0.08),        // 'x' vs '9'
                    2 => (29, 0.99, 19, 0.001),                    // '='
                    3 => (24, 0.99, 18, 0.001),                    // '8'
                    _ => (2, 0.99, 18, 0.001),                     // EOS
                };
                Some((logits_rigged(id, p, runner, rprob), vec![0.0; SELF_LEN]))
            }
        }

        // Cancellation during forced continuation fails closed with Why::Cancelled.
        let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let mut r = OnnxReader::new(
            bundle(),
            CountingContFake {
                steps: 0,
                cancel_on_cont: Some(flag.clone()),
                fail_on_cont: false,
                greedy_prob: 0.91,
            },
        );
        r.set_cancel(flag);
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::Cancelled));
        assert_eq!(d.read().confidence, Confidence::Unsure);

        // Session failure during forced continuation fails closed with Why::Session.
        let mut r = OnnxReader::new(
            bundle(),
            CountingContFake {
                steps: 0,
                cancel_on_cont: None,
                fail_on_cont: true,
                greedy_prob: 0.91,
            },
        );
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::Session));
        assert_eq!(d.read().confidence, Confidence::Unsure);

        // Low-confidence greedy read skips continuation rollouts completely (only 5 greedy steps).
        let mut r = OnnxReader::new(
            bundle(),
            CountingContFake {
                steps: 0,
                cancel_on_cont: None,
                fail_on_cont: true,
                greedy_prob: 0.50,
            },
        );
        let d = r.read_detailed(&ink_input());
        assert_eq!(d.why, Some(Why::LowConfidence));
        assert_eq!(r.session.steps, 5, "must skip continuations on low-confidence read");
    }
}
