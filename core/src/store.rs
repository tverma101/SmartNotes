//! Notes on disk: one file each, replaced whole so a crash can't leave half a note.
use crate::app::Kit;
use crate::model::{Id, Note};
use crate::settings::Prefs;
use crate::theme::Rgba;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::{fs, io};

const VERSION: u8 = 7;
const SHELF: &str = "library.json";
/// The highest number the app hands out. A corrupt or hand-made file name
/// must not wrap the next id around.
const MOST_IDS: Id = Id::MAX / 2;

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Folder {
    pub id: Id,
    pub name: String,
    pub color: Rgba,
    /// The folder it's inside.
    pub parent: Option<Id>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum Sort {
    #[default]
    Edited,
    Made,
    Name,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum View {
    #[default]
    Grid,
    List,
    Blocks,
}

/// Everything the library remembers besides the notes.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Shelf {
    pub folders: Vec<Folder>,
    pub next: Id,
    pub view: View,
    pub sort: Sort,
    /// The other way round.
    pub flipped: bool,
    pub kit: Kit,
    pub prefs: Prefs,
    /// Typed paragraphs each note's writer chose to leave grey, by content key.
    pub ignored: HashMap<Id, Vec<u64>>,
}

pub fn asset(dir: &Path, id: Id) -> PathBuf {
    dir.join(format!("asset-{id}.png"))
}

/// Whether a file name is exactly one of the Android explainer's handoff
/// files: the legacy `explain-save.json`, a consented step's
/// `explain-{id}.json`, or its `explain-{id}-result.json` reply. Exact
/// patterns only, so the sweep can never name a note file.
pub fn is_explainer_handoff(name: &str) -> bool {
    if name == "explain-save.json" {
        return true;
    }
    let Some(rest) = name.strip_prefix("explain-") else { return false };
    let Some(digits) = rest
        .strip_suffix("-result.json")
        .or_else(|| rest.strip_suffix(".json"))
    else {
        return false;
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// Removes leftover explainer handoff files from `dir` at startup. A call
/// killed mid-flight leaves its request (and maybe a reply) behind;
/// anything else in the folder is untouched.
pub fn sweep_explainer_handoffs(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if let Some(name) = name.to_str() {
            if is_explainer_handoff(name) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
}

fn note_file(dir: &Path, id: Id) -> PathBuf {
    dir.join(format!("note-{id}.bin"))
}

pub fn id_taken(dir: &Path, id: Id) -> bool {
    note_file(dir, id).exists() || asset(dir, id).exists() || clip(dir, id).exists()
}
/// Where a write goes before its rename into place: the final name plus `.new`.
fn fresh(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".new");
    PathBuf::from(name)
}

fn write_no_dir_sync(path: &Path, bytes: &[u8]) -> io::Result<()> {
    use io::Write;
    let fresh = fresh(path);
    let mut file = fs::File::create(&fresh)?;
    file.write_all(bytes)?;
    // The rename is atomic, but only a sync makes the bytes survive a power
    // loss before the old file is replaced.
    file.sync_all()?;
    drop(file);
    fs::rename(&fresh, path)?;
    Ok(())
}

/// Makes renames inside `dir` durable, where the platform allows.
pub fn sync_dir(dir: &Path) {
    let _ = fs::File::open(dir).and_then(|d| d.sync_all());
}

fn write(path: &Path, bytes: &[u8]) -> io::Result<()> {
    write_no_dir_sync(path, bytes)?;
    if let Some(dir) = path.parent() {
        sync_dir(dir);
    }
    Ok(())
}

fn png_readable(path: &Path) -> bool {
    let Ok(file) = fs::File::open(path) else { return false };
    let d = png::Decoder::new(io::BufReader::new(file));
    let Ok(mut r) = d.read_info() else { return false };
    let Some(size) = r.output_buffer_size() else { return false };
    let mut buf = vec![0u8; size];
    r.next_frame(&mut buf).is_ok()
}

/// A crash between writing a file and renaming it into place leaves the
/// complete version beside the old name. If the old name is gone, the new
/// one is the file.
fn recover_new(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    for e in entries.flatten() {
        let name = e.file_name();
        let Some(stem) = name.to_str().and_then(|s| s.strip_suffix(".new")) else { continue };
        // Transient export and shell handoff temps are never primary note
        // data; drop leftovers so an interrupted export cannot become a
        // stray extensionless `export-*` file.
        if stem.starts_with("export-") || stem.starts_with("ask-") {
            let _ = fs::remove_file(e.path());
            continue;
        }
        // The writer used to replace the extension ("note-5.new") and now
        // appends to it ("note-5.bin.new"). Both are the same file.
        let old = if Path::new(stem).extension().is_some() {
            dir.join(stem)
        } else if stem.starts_with("note-") {
            dir.join(format!("{stem}.bin"))
        } else if stem.starts_with("library") {
            dir.join(format!("{stem}.json"))
        } else {
            dir.join(stem)
        };
        // Only a `.new` with no committed file is renamed into place. Beside
        // a live file it is an uncommitted write (a crash, or a full disk)
        // that the file's reader decides on: it is dropped once the file
        // opens, and kept as the last good copy while the file does not.
        if !old.exists() {
            let _ = fs::rename(e.path(), old);
        } else if stem.starts_with("asset-") && stem.ends_with(".png") {
            if png_readable(&old) {
                let _ = fs::remove_file(e.path());
            } else if png_readable(&e.path()) {
                if set_aside(&old).is_ok() {
                    let _ = fs::rename(e.path(), &old);
                }
            } else {
                let _ = fs::remove_file(e.path());
            }
        } else if stem.starts_with("clip-") && stem.ends_with(".m4a") {
            let old_len = fs::metadata(&old).map_or(0, |m| m.len());
            let new_len = fs::metadata(e.path()).map_or(0, |m| m.len());
            if old_len > 0 || new_len == 0 {
                let _ = fs::remove_file(e.path());
            } else if set_aside(&old).is_ok() {
                let _ = fs::rename(e.path(), &old);
            }
        }
    }
}

/// Moves a file that will not open out of the way. A second file with the
/// same name must not replace the first, so the names gain `-2`, `-3`, and
/// so on. The first choice keeps the original file name and bytes.
pub(crate) fn set_aside(path: &Path) -> io::Result<()> {
    let mut at = path.with_extension("unreadable");
    let stem = path.file_stem().map_or_else(|| "note".into(), |s| s.to_string_lossy());
    let mut n = 1;
    while at.exists() {
        n += 1;
        at = path.with_file_name(format!("{stem}-{n}.unreadable"));
    }
    fs::rename(path, &at)
}

fn read_note(path: &Path) -> Option<Note> {
    let bytes = fs::read(path).ok()?;
    let mut note = match bytes.split_first()? {
        // What the writer said about misread lines rides after the note.
        (&VERSION, rest) => postcard::take_from_bytes::<Note>(rest).ok().map(|(mut n, trailer)| {
            n.corrections = crate::reading::parse_trailer(trailer);
            n
        }),
        // Version 6 notes had no invisible blank-page freeform regions.
        (6, rest) => postcard::from_bytes::<v6::Note>(rest).ok().map(Note::from),
        // Version 5 notes had no long-division scaffolds.
        (5, rest) => postcard::from_bytes::<v5::Note>(rest).ok().map(Note::from),
        // Version 4 notes had no printed premises or page text layers.
        (4, rest) => postcard::from_bytes::<v4::Note>(rest).ok().map(Note::from),
        // Version 3 notes had no typeset choice on their questions.
        (3, rest) => postcard::from_bytes::<v3::Note>(rest).ok().map(Note::from),
        // Version 2 notes had no completion mark on their questions.
        (2, rest) => postcard::from_bytes::<v2::Note>(rest).ok().map(Note::from),
        (1, rest) => postcard::from_bytes::<old::Note>(rest).ok().map(Note::from),
        _ => None,
    }?;
    // Older notes let typed lines run past the last page.
    note.cover();
    // A damaged, older or hand-made file can point ink at a question that
    // is not there. Keep the ink and leave it unassigned, as `place` does
    // for a stroke outside every frame, rather than losing the note.
    let count = note.questions.len();
    for item in note.items_mut() {
        if item.question.is_some_and(|q| q >= count) {
            item.question = None;
        }
    }
    // A damaged or hand-made file can have no pages. Give it a blank one,
    // so the note opens and can be exported instead of crashing.
    if note.pages.is_empty() {
        note.pages.push(Default::default());
    }
    crate::reading::know_ink(&mut note);
    Some(note)
}

fn read_shelf(dir: &Path) -> (Option<Shelf>, bool) {
    let bytes = match fs::read(dir.join(SHELF)) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            let bytes = match fs::read(dir.join("shelf.bin")) {
                Ok(bytes) => bytes,
                Err(e) if e.kind() == io::ErrorKind::NotFound => return (None, true),
                Err(_) => return (None, false),
            };
            let shelf = match bytes.split_first() {
                Some((1, rest)) => postcard::from_bytes::<old::Shelf>(rest).ok().map(Shelf::from),
                _ => None,
            };
            return (shelf, true);
        }
        Err(_) => return (None, false),
    };
    let path = dir.join(SHELF);
    let mut shelf = serde_json::from_slice(&bytes).ok();
    if shelf.is_some() {
        // The committed shelf opened, so a `.new` beside it is an
        // uncommitted write: dropping it cannot lose anything.
        let _ = fs::remove_file(fresh(&path));
    } else if let Ok(bytes) = fs::read(fresh(&path)) {
        // The committed shelf is the corrupt one, and a complete
        // uncommitted save may be the only copy that opens. It is set
        // aside like any file that won't open, then the save is promoted.
        shelf = serde_json::from_slice(&bytes).ok();
        if shelf.is_some() && set_aside(&path).is_ok() {
            let _ = fs::rename(fresh(&path), &path);
        }
    }
    if shelf.is_none() && set_aside(&path).is_err() {
        return (None, false);
    }
    (shelf, true)
}

/// What opening a folder of notes could not read.
#[derive(Clone, Copy, Debug)]
pub struct Opened {
    /// Everything there was read, so a file no note names is an orphan.
    pub complete: bool,
    /// Notes that would not open. Their files are kept, set aside.
    pub shut: usize,
}

pub fn load(dir: &Path) -> io::Result<Option<(Shelf, Vec<Note>, Opened)>> {
    fs::create_dir_all(dir)?;
    recover_new(dir);
    let (shelf, mut complete) = read_shelf(dir);
    let mut shut = 0;
    let mut notes = Vec::new();
    let mut highest = 0;
    for e in fs::read_dir(dir)? {
        let Ok(e) = e else {
            complete = false;
            continue;
        };
        let path = e.path();
        let file_name = e.file_name();
        // A name that is not valid UTF-8 still gets the lossy test main
        // gave it, so an unreadable note is set aside below, never skipped.
        let name = match file_name.to_str() {
            Some(s) => std::borrow::Cow::Borrowed(s),
            None => file_name.to_string_lossy(),
        };
        let id = name
            .strip_prefix("note-")
            .and_then(|s| s.strip_suffix(".bin"))
            .or_else(|| name.strip_prefix("asset-").and_then(|s| s.strip_suffix(".png")))
            .or_else(|| name.strip_prefix("clip-").and_then(|s| s.strip_suffix(".m4a")))
            .and_then(|s| s.parse::<Id>().ok());
        highest = highest.max(id.unwrap_or(0));
        if name.starts_with("note-") && name.ends_with(".bin") {
            // A complete uncommitted save may be the only copy that opens:
            // the committed file can be the corrupt one. It is preferred
            // over setting the note aside, and dropped only once a copy of
            // the note has opened - never before, or the good copy could
            // go with the bad one.
            let pending = fresh(&path);
            let read = read_note(&path).or_else(|| {
                let n = read_note(&pending)?;
                // The committed file won't open: set it aside, as
                // everywhere else, and promote the save only when that
                // works. A failed rename keeps the .new for the next start
                // instead of deleting the only copy that opens.
                set_aside(&path).ok()?;
                fs::rename(&pending, &path).ok()?;
                Some(n)
            });
            match read {
                Some(mut n) => {
                    // A copy of the note opened, so both uncommitted names
                    // are stale: the current one and the old writer's.
                    let _ = fs::remove_file(&pending);
                    let _ = fs::remove_file(path.with_extension("new"));
                    // The file name is where the note lives, so it is the
                    // note's number: a copied file must not save over the
                    // note it was copied from.
                    if let Some(file_id) = id {
                        n.id = file_id;
                    }
                    notes.push(n);
                }
                None => {
                    complete = false;
                    shut += 1;
                    let _ = set_aside(&path);
                }
            }
        }
    }
    if shelf.is_none() && notes.is_empty() {
        return Ok(None);
    }
    notes.sort_by_key(|n| n.id);
    let mut shelf = shelf.unwrap_or_default();
    let mut seen_folders = HashSet::new();
    shelf.folders.retain(|f| seen_folders.insert(f.id));
    let max_folder = shelf.folders.iter().map(|f| f.id).max().unwrap_or(0);
    highest = highest
        .max(notes.last().map_or(0, |n| n.id))
        .max(max_folder)
        .min(MOST_IDS - 1);
    shelf.next = shelf.next.min(MOST_IDS).max(highest + 1);
    Ok(Some((shelf, notes, Opened { complete, shut })))
}

pub fn save_shelf(dir: &Path, s: &Shelf) -> io::Result<()> {
    write(&dir.join(SHELF), &serde_json::to_vec_pretty(s).map_err(io::Error::other)?)
}

/// A note as it is saved: live items only. Serializing through this view
/// writes the same bytes as cloning a tidied note would, without holding
/// two copies of a large notebook in memory at once.
struct Save<'a>(&'a Note);

/// Live items, in order, as a sequence.
struct Alive<'a>(&'a [crate::model::Item]);

impl Serialize for Alive<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq as _;
        let count = self.0.iter().filter(|i| i.alive).count();
        let mut seq = serializer.serialize_seq(Some(count))?;
        for item in self.0.iter().filter(|i| i.alive) {
            seq.serialize_element(item)?;
        }
        seq.end()
    }
}

impl Serialize for Save<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct as _;
        let n = self.0;
        let mut s = serializer.serialize_struct("Note", 17)?;
        s.serialize_field("id", &n.id)?;
        s.serialize_field("name", &n.name)?;
        s.serialize_field("color", &n.color)?;
        s.serialize_field("folder", &n.folder)?;
        s.serialize_field("starred", &n.starred)?;
        s.serialize_field("edited", &n.edited)?;
        s.serialize_field("made", &n.made)?;
        s.serialize_field("tags", &n.tags)?;
        s.serialize_field("locked", &n.locked)?;
        s.serialize_field("trashed", &n.trashed)?;
        s.serialize_field("template", &n.template)?;
        s.serialize_field("tint", &n.tint)?;
        s.serialize_field("demo", &n.demo)?;
        s.serialize_field("pages", &n.pages)?;
        s.serialize_field("items", &Alive(n.items()))?;
        s.serialize_field("questions", &n.questions)?;
        s.serialize_field("clips", &n.clips)?;
        s.end()
    }
}

/// Saves a note file atomically without fsyncing the parent directory.
/// Callers saving a batch of notes should follow up with [`sync_dir`].
pub fn save_note_nosync_dir(dir: &Path, n: &Note) -> io::Result<()> {
    let mut bytes = postcard::to_extend(&Save(n), vec![VERSION]).map_err(io::Error::other)?;
    bytes.extend_from_slice(&crate::reading::trailer(&crate::reading::to_save(n)));
    write_no_dir_sync(&note_file(dir, n.id), &bytes)
}

pub fn save_note(dir: &Path, n: &Note) -> io::Result<()> {
    save_note_nosync_dir(dir, n)?;
    sync_dir(dir);
    Ok(())
}

fn pictures(n: &Note) -> Vec<Id> {
    use crate::model::Body;
    let on = n.items().iter().filter_map(|i| if let Body::Picture(id) = i.body { Some(id) } else { None });
    // Built-in pages have no file and keep their number.
    n.pages.iter().filter_map(|p| p.back).chain(on).filter(|&id| id < crate::demo::BUILT_IN).collect()
}

fn pictures_with_undo(n: &Note) -> impl Iterator<Item = Id> + '_ {
    pictures(n)
        .into_iter()
        .chain(n.undo_pictures().into_iter().filter(|&id| id < crate::demo::BUILT_IN))
}

/// Deletes picture files in `dir` that no page or picture item of any
/// note in `notes` references. This runs only when the notes are opened:
/// undo history does not survive reopening, so at that point the saved
/// pages are the only references anything can still hold, and a file no
/// saved page names is a true orphan (a replaced sheet, a canvas from a
/// refused press). While a session runs, replaced pictures stay on
/// disk, because its undo and redo entries may still name them and
/// deleting one would lose the printed page that undo restores.
///
/// A note that would not open is set aside, and nothing can tell which
/// pictures it names. While any note sits set aside nothing is collected,
/// so it can still be recovered whole.
pub fn collect_orphans(dir: &Path, notes: &[Note]) {
    let Ok(dir_entries) = fs::read_dir(dir) else { return };
    let mut entries = Vec::new();
    for e in dir_entries {
        let Ok(e) = e else { return };
        entries.push(e);
    }
    if entries.iter().any(|e| {
        let name = e.file_name().to_string_lossy().into_owned();
        name.starts_with("note-") && name.ends_with(".unreadable")
    }) {
        return;
    }
    let loaded: HashSet<Id> = notes.iter().map(|n| n.id).collect();
    if entries.iter().any(|e| {
        let name = e.file_name().to_string_lossy().into_owned();
        let id = name.strip_prefix("note-").and_then(|s| s.strip_suffix(".bin")).and_then(|s| s.parse::<Id>().ok());
        id.is_some_and(|id| !loaded.contains(&id))
    }) {
        return;
    }
    let kept: HashSet<Id> = notes.iter().flat_map(pictures).collect();
    let kept_clips: HashSet<Id> = notes.iter().flat_map(|n| n.clips.iter().map(|c| c.id)).collect();
    for e in entries {
        let name = e.file_name().to_string_lossy().into_owned();
        let base = name.strip_suffix(".new").unwrap_or(&name);
        if let Some(id) = base.strip_prefix("asset-").and_then(|s| s.strip_suffix(".png")).and_then(|s| s.parse::<Id>().ok()) {
            if id < crate::demo::BUILT_IN && !kept.contains(&id) {
                let _ = fs::remove_file(e.path());
            }
        } else if let Some(id) = base.strip_prefix("clip-").and_then(|s| s.strip_suffix(".m4a")).and_then(|s| s.parse::<Id>().ok()) {
            if !kept_clips.contains(&id) {
                let _ = fs::remove_file(e.path());
            }
        }
    }
}

fn clip(dir: &Path, id: Id) -> PathBuf {
    dir.join(format!("clip-{id}.m4a"))
}

/// Removes a recording and any uncommitted write beside it.
pub fn discard_clip(dir: &Path, id: Id) {
    let _ = fs::remove_file(fresh(&clip(dir, id)));
    let _ = fs::remove_file(clip(dir, id));
}

fn unlink_note_files(dir: &Path, id: Id) -> bool {
    let file = note_file(dir, id);
    // An uncommitted save of this note goes first. If it cannot be removed
    // the note stays (a delete that would come back is worse than none),
    // and if the process dies right after, the note is still there to be
    // deleted again. The other order would leave the leftover to rename
    // itself into place and bring the deleted note back. Both the current
    // name and the old writer's replaced-extension name.
    for leftover in [fresh(&file), file.with_extension("new")] {
        match fs::remove_file(&leftover) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(_) => return false,
        }
    }
    match fs::remove_file(&file) {
        Ok(()) => true,
        Err(e) if e.kind() == io::ErrorKind::NotFound => true,
        Err(_) => false,
    }
}

/// Deletes a note and its pictures and recordings, keeping any another note uses.
pub fn remove(dir: &Path, n: &Note, others: &[Note]) -> bool {
    remove_with_extra(dir, n, others, &[])
}

/// Deletes a note and its unshared pictures/recordings, also preserving any
/// picture IDs in `extra_pictures` (such as the clipboard) and any picture
/// referenced by another note's live content or undo stack.
pub fn remove_with_extra(dir: &Path, n: &Note, others: &[Note], extra_pictures: &[Id]) -> bool {
    if !unlink_note_files(dir, n.id) {
        return false;
    }
    let doomed_pictures: Vec<Id> = pictures_with_undo(n).collect();
    if !doomed_pictures.is_empty() {
        // Pictures and recordings have separate number spaces, so a recording
        // numbered 7 never keeps a picture numbered 7.
        let kept_pictures: HashSet<Id> = others
            .iter()
            .flat_map(pictures_with_undo)
            .chain(extra_pictures.iter().copied())
            .collect();
        let mut seen = HashSet::new();
        for id in doomed_pictures {
            if seen.insert(id) && !kept_pictures.contains(&id) {
                discard_picture(dir, id);
            }
        }
    }
    if !n.clips.is_empty() {
        let kept_clips: HashSet<Id> = others.iter().flat_map(|o| o.clips.iter().map(|c| c.id)).collect();
        for c in n.clips.iter().filter(|c| !kept_clips.contains(&c.id)) {
            discard_clip(dir, c.id);
        }
    }
    true
}

/// Deletes a batch of notes while scanning remaining notes at most once for
/// shared pictures and recordings. Returns a per-note deletion mask.
pub fn remove_many(dir: &Path, doomed: &[Note], kept_notes: &[Note], extra_pictures: &[Id]) -> Vec<bool> {
    let removed: Vec<bool> = doomed.iter().map(|n| unlink_note_files(dir, n.id)).collect();
    let mut doomed_pictures: HashSet<Id> = HashSet::new();
    let mut doomed_clips: HashSet<Id> = HashSet::new();
    for (n, &ok) in doomed.iter().zip(&removed) {
        if ok {
            doomed_pictures.extend(pictures_with_undo(n));
            doomed_clips.extend(n.clips.iter().map(|c| c.id));
        }
    }
    if !doomed_pictures.is_empty() {
        let kept_pictures: HashSet<Id> = kept_notes
            .iter()
            .chain(doomed.iter().zip(&removed).filter(|(_, &ok)| !ok).map(|(n, _)| n))
            .flat_map(pictures_with_undo)
            .chain(extra_pictures.iter().copied())
            .collect();
        for id in doomed_pictures {
            if !kept_pictures.contains(&id) {
                discard_picture(dir, id);
            }
        }
    }
    if !doomed_clips.is_empty() {
        let kept_clips: HashSet<Id> = kept_notes
            .iter()
            .chain(doomed.iter().zip(&removed).filter(|(_, &ok)| !ok).map(|(n, _)| n))
            .flat_map(|o| o.clips.iter().map(|c| c.id))
            .collect();
        for id in doomed_clips {
            if !kept_clips.contains(&id) {
                discard_clip(dir, id);
            }
        }
    }
    removed
}

/// Every picture the note names, in the order it first names one.
fn picture_order(n: &Note) -> Vec<Id> {
    let mut out: Vec<Id> = Vec::new();
    let mut add = |id: Id| {
        if !out.contains(&id) {
            out.push(id);
        }
    };
    for p in &n.pages {
        if let Some(id) = p.back {
            add(id);
        }
    }
    for i in n.live_items() {
        if let crate::model::Body::Picture(id) = i.body {
            add(id);
        }
    }
    for q in &n.questions {
        if let Some(p) = &q.premise {
            add(p.back);
        }
    }
    out
}

/// What makes two notes the same note: its name, its pages, its live items,
/// its question boxes and its recordings, with every picture and recording
/// number replaced by its place in the note's own lists. Two copies of one
/// note compare equal however their files were numbered, so a backup
/// restored twice is seen as the same note the second time.
#[derive(Serialize)]
struct Content<'a> {
    name: &'a str,
    pages: Vec<crate::model::Page>,
    items: Vec<crate::model::Item>,
    questions: Vec<crate::model::Question>,
}

/// A note's [`Content`], ready to compare.
#[derive(Debug, PartialEq)]
struct Told {
    key: u64,
    bytes: Vec<u8>,
    /// A hash of each recording's bytes, in the note's own clip order.
    clips: Vec<u64>,
    /// The bytes of each picture, in `picture_order`, so two notes that
    /// differ only in which picture they show are not called the same note.
    pictures: Vec<u64>,
}

impl Told {
    /// Whether `here` has everything this backup note has. A picture or
    /// recording missing from the backup (0) can't tell the two apart.
    fn kept_in(&self, here: &Told) -> bool {
        let all = |a: &[u64], b: &[u64]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| *a == 0 || a == b);
        self.bytes == here.bytes && all(&self.clips, &here.clips) && all(&self.pictures, &here.pictures)
    }
}

fn hash_file(path: &Path) -> u64 {
    use std::hash::{Hash, Hasher};
    let Ok(bytes) = fs::read(path) else { return 0 };
    let mut h = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut h);
    h.finish()
}

/// A key two equal contents must share: the name and the size of each
/// list. It rejects a non-match without reading the note's bytes, and the
/// full content still decides inside a bucket, so a collision cannot call
/// two different notes the same.
fn content_key(n: &Note) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (n.name.len(), n.pages.len(), n.items().len(), n.questions.len(), n.clips.len()).hash(&mut h);
    n.name.hash(&mut h);
    h.finish()
}

fn content(dir: &Path, n: &Note) -> Option<Told> {
    use crate::model::Body;
    let mut c = n.tidy();
    let pics = picture_order(&c);
    let clips: Vec<Id> = c.clips.iter().map(|k| k.id).collect();
    let clip_hashes: Vec<u64> = c.clips.iter().map(|k| hash_file(&clip(dir, k.id))).collect();
    // Built-in pages have no file and keep their number, so two notes that
    // show different built-in sheets stay different notes.
    let pic = |id: Id| {
        if id >= crate::demo::BUILT_IN {
            id
        } else {
            pics.iter().position(|&p| p == id).unwrap_or(usize::MAX) as u64
        }
    };
    let clip = |id: Id| clips.iter().position(|&k| k == id).unwrap_or(usize::MAX) as u64;
    let pictures = pics.iter().map(|&id| hash_file(&asset(dir, id))).collect();
    for p in &mut c.pages {
        p.back = p.back.map(pic);
    }
    for i in c.items_mut() {
        if let Body::Picture(id) = &mut i.body {
            *id = pic(*id);
        }
        if let Some(h) = &mut i.heard {
            h.0 = clip(h.0);
        }
    }
    // A premise binds to a picture and its fingerprint names that number,
    // so both follow the picture's place in the note.
    for q in &mut c.questions {
        if let Some(p) = q.premise.as_mut() {
            p.back = pic(p.back);
            p.fingerprint = crate::model::premise_hash(p.page, p.back, p.layer, p.region, &p.text);
        }
    }
    let key = content_key(&c);
    let items = std::mem::take(c.items_mut());
    let questions = std::mem::take(&mut c.questions);
    let bytes = postcard::to_stdvec(&Content { name: &c.name, pages: c.pages, items, questions }).ok()?;
    Some(Told { key, bytes, clips: clip_hashes, pictures })
}

/// The destination folder for a backup folder, making it and the folders
/// above it as needed and remembering every mapping in `folders`.
fn bring_folder(shelf: &mut Shelf, folders: &mut Vec<(Id, Id)>, theirs: &Shelf, id: Id, dir: &Path, visiting: &mut Vec<Id>) -> Option<Id> {
    if let Some(k) = folders.iter().find(|k| k.0 == id) {
        return Some(k.1);
    }
    let f = theirs.folders.iter().find(|o| o.id == id)?.clone();
    // A damaged backup can have a folder inside itself.
    if visiting.contains(&f.id) {
        return None;
    }
    visiting.push(f.id);
    let parent = f.parent.and_then(|p| bring_folder(shelf, folders, theirs, p, dir, visiting));
    visiting.pop();
    let id = fresh_id(shelf, dir);
    let old = f.id;
    shelf.folders.push(Folder { id, parent, ..f });
    folders.push((old, id));
    Some(id)
}

/// The next number that names nothing in `dir` or the shelf.
fn fresh_id(shelf: &mut Shelf, dir: &Path) -> Id {
    loop {
        shelf.next = shelf.next.saturating_add(1);
        if !id_taken(dir, shelf.next) && !shelf.folders.iter().any(|f| f.id == shelf.next) {
            return shelf.next;
        }
    }
}

/// Why a backup did not come back.
#[derive(Debug)]
pub enum RestoreError {
    /// The folder is not a SmartNotes backup.
    NotBackup,
    /// Locked notes cannot be brought into a library with no PIN, unless
    /// the backup supplies one.
    MissingPin,
    /// A file in it could not be copied.
    Copy(io::Error),
}

impl From<io::Error> for RestoreError {
    fn from(e: io::Error) -> Self {
        RestoreError::Copy(e)
    }
}

/// What came of a restore.
#[derive(Debug, Default)]
pub struct Restored {
    /// The notes that are new here.
    pub notes: Vec<Note>,
    /// Notes in the backup that would not open.
    pub shut: usize,
    /// Notes already here, but only in the trash.
    pub trashed: usize,
}

/// Brings notes from a backup unpacked in `from` into `dir`, beside the ones
/// already there.
pub fn restore(dir: &Path, from: &Path, shelf_out: &mut Shelf, have: &[Note]) -> Result<Restored, RestoreError> {
    use crate::model::Body;
    // Work on a copy: a restore that fails must leave the shelf as it was.
    let mut shelf = shelf_out.clone();
    let (theirs, notes, opened) = load(from)?.ok_or(RestoreError::NotBackup)?;
    if shelf.prefs.pin.is_none() && theirs.prefs.pin.is_none() && notes.iter().any(|n| n.locked) {
        return Err(RestoreError::MissingPin);
    }
    // Compare content, not file numbers: a note restored once has new
    // picture and recording numbers, so a second restore of the same
    // backup must still see it as the note it already has. Each note here
    // is canonicalised once, not once per backup note.
    let local_ids: Vec<Id> = have.iter().map(|n| n.id).collect();
    let mut progress_map: HashMap<u64, u64> = HashMap::new();
    let trash: Vec<bool> = have.iter().map(|n| n.trashed.is_some()).collect();
    let have: Vec<Option<Told>> = have.iter().map(|n| content(dir, n)).collect();
    // A bucket per key, so a backup note is only compared with the notes
    // that could be it. Without this every backup note is compared with
    // every existing one, which is quadratic in the library size.
    let mut by_key: HashMap<u64, Vec<usize>> = HashMap::new();
    for (i, c) in have.iter().enumerate() {
        if let Some(c) = c {
            by_key.entry(c.key).or_default().push(i);
        }
    }
    let mut folders: Vec<(Id, Id)> = Vec::new();
    let mut made = Restored { shut: opened.shut, ..Default::default() };
    let mut copied: Vec<PathBuf> = Vec::new();
    // Each existing note can account for only one backup copy, so a backup
    // with two identical notes adds the one the library lacks.
    let mut matched = vec![false; have.len()];
    for mut n in notes {
        let same = content(from, &n);
        let known = same.as_ref().and_then(|same| {
            let ids = by_key.get(&same.key)?;
            let pick = |wanted_trash: bool| {
                ids.iter().copied().find(|&i| {
                    !matched[i]
                        && trash[i] == wanted_trash
                        && have[i].as_ref().is_some_and(|h| same.kept_in(h))
                })
            };
            // Prefer a copy in the same Trash state as the backup note, so
            // an active note matches an active copy before a trashed one.
            let want_trash = n.trashed.is_some();
            let i = pick(want_trash).or_else(|| pick(!want_trash))?;
            matched[i] = true;
            Some(i)
        });
        if let Some(i) = known {
            // Trashed in the backup too is where the writer left it.
            made.trashed += (n.trashed.is_none() && trash[i]) as usize;
            progress_map.insert(crate::progress::note_key(n.id), crate::progress::note_key(local_ids[i]));
            continue;
        }
        if n.locked && shelf.prefs.pin.is_none() {
            // Keep the destination PIN if it has one; otherwise keep the
            // backup's screen lock instead of silently bypassing it.
            shelf.prefs.pin = theirs.prefs.pin;
        }
        let fresh = |shelf: &mut Shelf| fresh_id(shelf, dir);
        // Their numbers may mean something else here, so everything gets a new one.
        let mut swaps: Vec<(Id, Id)> = Vec::new();
        for old in pictures(&n) {
            if swaps.iter().all(|s| s.0 != old) {
                let id = fresh(&mut shelf);
                // A missing picture isn't worth losing the note over, but a
                // copy that fails (a full disk) must not leave a note that
                // points at nothing — or orphan assets copied earlier.
                if asset(from, old).exists() {
                    let dst = asset(dir, id);
                    if let Err(e) = fs::copy(asset(from, old), &dst) {
                        for p in &copied {
                            let _ = fs::remove_file(p);
                        }
                        return Err(e.into());
                    }
                    copied.push(dst);
                }
                swaps.push((old, id));
            }
        }
        let new = |old: Id| swaps.iter().find(|s| s.0 == old).map_or(old, |s| s.1);
        n.pages.iter_mut().for_each(|p| p.back = p.back.map(new));
        // A premise binds to its page picture's number, so it follows the
        // same renumbering (its fingerprint is recomputed to match).
        for q in &mut n.questions {
            if let Some(p) = q.premise.as_mut() {
                p.back = new(p.back);
                let (page, back, layer, region, text) =
                    (p.page, p.back, p.layer, p.region, p.text.clone());
                p.fingerprint = crate::model::premise_hash(page, back, layer, region, &text);
            }
        }
        for i in n.items_mut() {
            if let Body::Picture(id) = &mut i.body {
                *id = new(*id);
            }
        }
        // Remap clips in two passes (just like pictures) so a newly allocated
        // clip ID that matches a later source clip ID never collides with it.
        let mut clip_swaps: Vec<(Id, Id)> = Vec::new();
        for k in 0..n.clips.len() {
            let old = n.clips[k].id;
            let id = if let Some(&(_, mapped)) = clip_swaps.iter().find(|s| s.0 == old) {
                mapped
            } else {
                let id = fresh(&mut shelf);
                if clip(from, old).exists() {
                    let dst = clip(dir, id);
                    if let Err(e) = fs::copy(clip(from, old), &dst) {
                        for p in &copied {
                            let _ = fs::remove_file(p);
                        }
                        return Err(e.into());
                    }
                    copied.push(dst);
                }
                clip_swaps.push((old, id));
                id
            };
            n.clips[k].id = id;
        }
        if !clip_swaps.is_empty() {
            let new_clip = |old: Id| clip_swaps.iter().find(|s| s.0 == old).map_or(old, |s| s.1);
            for i in n.items_mut() {
                if let Some(h) = &mut i.heard {
                    h.0 = new_clip(h.0);
                }
            }
        }
        // A note keeps its folder, with the folders above it. A folder the
        // backup does not name leaves the note in All notes rather than
        // guessing a destination folder that shares its number.
        n.folder = n.folder.and_then(|f| bring_folder(&mut shelf, &mut folders, &theirs, f, dir, &mut Vec::new()));
        let backup_id = n.id;
        n.id = fresh(&mut shelf);
        progress_map.insert(crate::progress::note_key(backup_id), crate::progress::note_key(n.id));
        n.unsaved = true;
        made.notes.push(n);
    }
    *shelf_out = shelf;
    // The progress history travels with a backup, merged rather than
    // copied over: restoring must not lose lines counted since the
    // backup was made, nor count the same line twice. Events are moved to
    // the local note number each backup note ended up with.
    if from.join(crate::progress::FILE).exists() {
        let _ = crate::progress::merge_remapped(dir, from, &progress_map);
    }
    Ok(made)
}

/// How much room the notes take up, in bytes.
pub fn room(dir: &Path) -> u64 {
    fs::read_dir(dir).map_or(0, |d| d.flatten().filter_map(|e| e.metadata().ok()).map(|m| m.len()).sum())
}

/// How a note was kept in version 6, before questions could mark invisible
/// blank-page freeform regions (`auto`).
mod v6 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::{Deserialize, Serialize};

    #[derive(Serialize, Deserialize)]
    pub struct Question {
        pub frame: Rect,
        pub alive: bool,
        pub script: Option<Script>,
        pub completed: bool,
        pub formatted: bool,
        pub premise: Option<model::Premise>,
        pub division: Option<crate::scaffold::DivScaffold>,
    }

    #[derive(Serialize, Deserialize)]
    pub struct Note {
        pub id: Id,
        pub name: String,
        pub color: Rgba,
        pub folder: Option<Id>,
        pub starred: bool,
        pub edited: u64,
        pub made: u64,
        pub tags: Vec<String>,
        pub locked: bool,
        pub trashed: Option<u64>,
        pub template: Template,
        pub tint: u8,
        pub demo: bool,
        pub pages: Vec<model::Page>,
        pub items: Vec<model::Item>,
        pub questions: Vec<Question>,
        pub clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n.pages;
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question {
                    frame: q.frame,
                    alive: q.alive,
                    script: q.script,
                    completed: q.completed,
                    formatted: q.formatted,
                    premise: q.premise,
                    division: q.division,
                    auto: false,
                })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a note was kept in version 5, before questions could carry a
/// long-division scaffold.
mod v5 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::{Deserialize, Serialize};

    #[derive(Serialize, Deserialize)]
    pub struct Question {
        pub frame: Rect,
        pub alive: bool,
        pub script: Option<Script>,
        pub completed: bool,
        pub formatted: bool,
        pub premise: Option<model::Premise>,
    }

    #[derive(Serialize, Deserialize)]
    pub struct Note {
        pub id: Id,
        pub name: String,
        pub color: Rgba,
        pub folder: Option<Id>,
        pub starred: bool,
        pub edited: u64,
        pub made: u64,
        pub tags: Vec<String>,
        pub locked: bool,
        pub trashed: Option<u64>,
        pub template: Template,
        pub tint: u8,
        pub demo: bool,
        pub pages: Vec<model::Page>,
        pub items: Vec<model::Item>,
        pub questions: Vec<Question>,
        pub clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n.pages;
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question {
                    frame: q.frame,
                    alive: q.alive,
                    script: q.script,
                    completed: q.completed,
                    formatted: q.formatted,
                    premise: q.premise,
                    division: None,
                    auto: false,
                })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a note was kept in version 4, before questions could carry a
/// printed premise and pages a proven text layer.
mod v4 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::{Deserialize, Serialize};

    #[derive(Serialize, Deserialize)]
    pub struct Question { pub frame: Rect, pub alive: bool, pub script: Option<Script>, pub completed: bool, pub formatted: bool }

    #[derive(Serialize, Deserialize)]
    pub struct Page { pub back: Option<Id>, pub starred: bool }

    #[derive(Serialize, Deserialize)]
    pub struct Note {
        pub id: Id,
        pub name: String,
        pub color: Rgba,
        pub folder: Option<Id>,
        pub starred: bool,
        pub edited: u64,
        pub made: u64,
        pub tags: Vec<String>,
        pub locked: bool,
        pub trashed: Option<u64>,
        pub template: Template,
        pub tint: u8,
        pub demo: bool,
        pub pages: Vec<Page>,
        pub items: Vec<model::Item>,
        pub questions: Vec<Question>,
        pub clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: p.starred, text: None })
                .collect();
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script, completed: q.completed, formatted: q.formatted, premise: None, division: None, auto: false })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a note was kept in version 3, before each question saved whether it
/// is shown typeset or as ink.
mod v3 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::Deserialize;

    #[derive(Deserialize)]
    struct Question { frame: Rect, alive: bool, script: Option<Script>, completed: bool }

    #[derive(Deserialize)]
    struct Page { back: Option<Id>, starred: bool }

    #[derive(Deserialize)]
    pub struct Note {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        made: u64,
        tags: Vec<String>,
        locked: bool,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<Page>,
        items: Vec<model::Item>,
        questions: Vec<Question>,
        clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: p.starred, text: None })
                .collect();
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script, completed: q.completed, formatted: false, premise: None, division: None, auto: false })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How a question was kept before version 3, when completion was added.
mod v2 {
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Script, Template};
    use crate::theme::Rgba;
    use serde::Deserialize;

    #[derive(Deserialize)]
    struct Question { frame: Rect, alive: bool, script: Option<Script> }

    #[derive(Deserialize)]
    struct Page { back: Option<Id>, starred: bool }

    #[derive(Deserialize)]
    pub struct Note {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        made: u64,
        tags: Vec<String>,
        locked: bool,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<Page>,
        items: Vec<model::Item>,
        questions: Vec<Question>,
        clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.made;
            note.tags = n.tags;
            note.locked = n.locked;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: p.starred, text: None })
                .collect();
            *note.items_mut() = n.items;
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script, completed: false, formatted: false, premise: None, division: None, auto: false })
                .collect();
            note.clips = n.clips;
            note
        }
    }
}

/// How things were kept before version 2.
mod old {
    use crate::app;
    use crate::draw::Rect;
    use crate::model::{self, Clip, Id, Nib, Point, Reading, Template};
    use crate::shapes::Shape;
    use crate::store::View;
    use crate::theme::Rgba;
    use serde::Deserialize;

    #[derive(Deserialize)]
    enum Body {
        Ink { points: Vec<Point>, nib: Nib, color: Rgba },
        Words { text: String, size: f32, color: Rgba, bold: bool },
        Picture(Id),
    }
    #[derive(Deserialize)]
    struct Item {
        body: Body,
        bounds: Rect,
        alive: bool,
        question: Option<usize>,
        reading: Option<Reading>,
    }
    #[derive(Deserialize)]
    struct Script { lines: Vec<usize>, hint: String, ignored: bool }
    #[derive(Deserialize)]
    struct Question { frame: Rect, alive: bool, script: Option<Script> }
    #[derive(Deserialize)]
    struct Page { back: Option<Id> }
    #[derive(Deserialize)]
    pub struct Note {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<Page>,
        items: Vec<Item>,
        questions: Vec<Question>,
        clips: Vec<Clip>,
    }

    impl From<Note> for model::Note {
        fn from(n: Note) -> Self {
            let item = |i: Item| model::Item {
                body: match i.body {
                    Body::Ink { points, nib, color } => model::Body::Ink { points, nib, color },
                    Body::Words { text, size, color, bold } => model::Body::Words { text, size, color, look: model::Look { bold, ..Default::default() }, ticks: 0 },
                    Body::Picture(id) => model::Body::Picture(id),
                },
                bounds: i.bounds,
                alive: i.alive,
                question: i.question,
                reading: i.reading,
                heard: None,
            };
            let script = |s: Script| model::Script { lines: s.lines, hint: s.hint, answer: String::new(), ignored: s.ignored };
            let mut note = model::Note::blank(n.id, &n.name, n.color);
            note.folder = n.folder;
            note.starred = n.starred;
            note.edited = n.edited;
            note.made = n.edited;
            note.trashed = n.trashed;
            note.template = n.template;
            note.tint = n.tint;
            note.demo = n.demo;
            note.pages = n
                .pages
                .into_iter()
                .map(|p| model::Page { back: p.back, starred: false, text: None })
                .collect();
            *note.items_mut() = n.items.into_iter().map(item).collect();
            note.questions = n
                .questions
                .into_iter()
                .map(|q| model::Question { frame: q.frame, alive: q.alive, script: q.script.map(script), completed: false, formatted: false, premise: None, division: None, auto: false })
                .collect();
            note.clips = n.clips;
            note
        }
    }

    #[derive(Deserialize)]
    struct Folder {
        id: Id,
        name: String,
        color: Rgba,
    }
    #[derive(Deserialize)]
    struct Kit {
        nib: Nib,
        color: Rgba,
        sizes: [u8; 4],
        marker: Rgba,
        marker_size: u8,
        straight: bool,
        rub: bool,
        rub_size: u8,
        lasso_box: bool,
        shape: Shape,
        words: u8,
        bold: bool,
        finger: bool,
    }
    #[derive(Deserialize)]
    pub struct Shelf {
        folders: Vec<Folder>,
        next: Id,
        view: View,
        by_name: bool,
        kit: Kit,
    }

    impl From<Shelf> for super::Shelf {
        fn from(s: Shelf) -> Self {
            let k = s.kit;
            super::Shelf {
                folders: s.folders.into_iter().map(|f| super::Folder { id: f.id, name: f.name, color: f.color, parent: None }).collect(),
                next: s.next,
                view: s.view,
                sort: if s.by_name { super::Sort::Name } else { super::Sort::Edited },
                kit: app::Kit {
                    nib: k.nib,
                    color: k.color,
                    sizes: k.sizes,
                    marker: k.marker,
                    marker_size: k.marker_size,
                    straight: k.straight,
                    rub: k.rub,
                    rub_size: k.rub_size,
                    lasso_box: k.lasso_box,
                    shape: k.shape,
                    words: k.words,
                    look: model::Look { bold: k.bold, ..Default::default() },
                    finger: k.finger,
                    ..Default::default()
                },
                ..Default::default()
            }
        }
    }
}

#[derive(Clone)]
pub struct Bitmap {
    pub w: u32,
    pub h: u32,
    pub rgba: Vec<u8>,
}

impl Bitmap {
    /// Half the size, for drawing small.
    pub fn half(&self) -> Bitmap {
        let (w, h) = ((self.w / 2).max(1), (self.h / 2).max(1));
        let at = |x: u32, y: u32, c: u32| self.rgba[((y.min(self.h - 1) * self.w + x.min(self.w - 1)) * 4 + c) as usize] as u32;
        let mut rgba = Vec::with_capacity((w * h * 4) as usize);
        for y in 0..h {
            for x in 0..w {
                let (a, b) = (x * 2, y * 2);
                rgba.extend((0..4).map(|c| ((at(a, b, c) + at(a + 1, b, c) + at(a, b + 1, c) + at(a + 1, b + 1, c) + 2) / 4) as u8));
            }
        }
        Bitmap { w, h, rgba }
    }
}

/// Decodes a PNG file at an arbitrary path into an RGBA [`Bitmap`].
pub fn decode_png(path: &Path) -> Option<Bitmap> {
    let mut d = png::Decoder::new(io::BufReader::new(fs::File::open(path).ok()?));
    d.set_transformations(png::Transformations::normalize_to_color8() | png::Transformations::ALPHA);
    let mut r = d.read_info().ok()?;
    let mut raw = vec![0; r.output_buffer_size()?];
    let info = r.next_frame(&mut raw).ok()?;
    raw.truncate(info.buffer_size());
    let rgba = match info.color_type {
        png::ColorType::Rgba => raw,
        png::ColorType::Rgb => raw.chunks(3).flat_map(|p| [p[0], p[1], p[2], 255]).collect(),
        png::ColorType::GrayscaleAlpha => raw.chunks(2).flat_map(|p| [p[0], p[0], p[0], p[1]]).collect(),
        png::ColorType::Grayscale => raw.iter().flat_map(|&p| [p, p, p, 255]).collect(),
        png::ColorType::Indexed => return None,
    };
    Some(Bitmap { w: info.width, h: info.height, rgba })
}

pub fn picture(dir: &Path, id: Id) -> Option<Bitmap> {
    if id >= crate::demo::BUILT_IN {
        return crate::demo::built_in(id);
    }
    decode_png(&asset(dir, id))
}

/// Removes a staged picture that never became part of a note.
pub fn discard_picture(dir: &Path, id: Id) {
    let _ = fs::remove_file(fresh(&asset(dir, id)));
    let _ = fs::remove_file(asset(dir, id));
}

/// Keeps a picture as asset `id` without fsyncing the parent directory.
/// Callers saving a batch of pictures should follow up with [`sync_dir`].
pub fn save_picture_nosync_dir(dir: &Path, id: Id, b: &Bitmap) -> io::Result<()> {
    let mut bytes = Vec::new();
    let mut e = png::Encoder::new(&mut bytes, b.w, b.h);
    e.set_color(png::ColorType::Rgba);
    e.write_header().and_then(|mut w| w.write_image_data(&b.rgba)).map_err(io::Error::other)?;
    write_no_dir_sync(&asset(dir, id), &bytes)
}

/// Keeps a picture as asset `id`.
pub fn save_picture(dir: &Path, id: Id, b: &Bitmap) -> io::Result<()> {
    save_picture_nosync_dir(dir, id, b)?;
    sync_dir(dir);
    Ok(())
}

/// A photo of a page laid on a white page, as big as it fits without stretching.
pub fn on_page(b: &Bitmap) -> Bitmap {
    let (pw, ph) = crate::print::PAGE_PX;
    let k = (pw as f32 / b.w as f32).min(ph as f32 / b.h as f32);
    let (w, h) = ((b.w as f32 * k) as u32, (b.h as f32 * k) as u32);
    let (ox, oy) = ((pw - w) / 2, (ph - h) / 2);
    let mut rgba = vec![255u8; (pw * ph * 4) as usize];
    for y in 0..h {
        let sy = ((y as f32 / k) as u32).min(b.h - 1);
        for x in 0..w {
            let sx = ((x as f32 / k) as u32).min(b.w - 1);
            let (s, d) = (((sy * b.w + sx) * 4) as usize, (((y + oy) * pw + x + ox) * 4) as usize);
            let a = b.rgba[s + 3] as u32;
            for c in 0..3 {
                rgba[d + c] = (b.rgba[s + c] as u32 * a / 255 + 255 - a) as u8;
            }
        }
    }
    Bitmap { w: pw, h: ph, rgba }
}

pub fn picture_size(dir: &Path, id: Id) -> Option<(u32, u32)> {
    if id >= crate::demo::BUILT_IN {
        return Some(crate::print::PAGE_PX);
    }
    let r = png::Decoder::new(io::BufReader::new(fs::File::open(asset(dir, id)).ok()?)).read_info().ok()?;
    Some((r.info().width, r.info().height))
}

// ---- dates ----

pub fn now() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

static TZ_SET: AtomicBool = AtomicBool::new(false);
static TZ_MINUTES: AtomicI64 = AtomicI64::new(0);

/// Sets the local UTC offset in minutes without mutating the process
/// environment (avoiding POSIX `setenv`/`getenv` races on Android).
pub fn set_timezone_offset(minutes: i64) {
    TZ_MINUTES.store(minutes, Ordering::Relaxed);
    TZ_SET.store(true, Ordering::Release);
}

/// Minutes east of UTC. Shells prefer [`set_timezone_offset`]; falls back to `SMARTNOTES_TZ`.
fn zone() -> i64 {
    if TZ_SET.load(Ordering::Acquire) {
        return TZ_MINUTES.load(Ordering::Relaxed);
    }
    std::env::var("SMARTNOTES_TZ").ok().and_then(|s| s.parse().ok()).unwrap_or(0)
}

/// "5:56 PM" today, "Yesterday", or "Dec 3".
pub fn when(t: u64) -> String {
    let local = |t: u64| t as i64 + zone() * 60;
    let (day, today) = (local(t).div_euclid(86400), local(now()).div_euclid(86400));
    match today - day {
        0 => {
            let s = local(t).rem_euclid(86400);
            let (h, m) = (s / 3600, s / 60 % 60);
            format!("{}:{m:02} {}", (h + 11) % 12 + 1, if h < 12 { "AM" } else { "PM" })
        }
        1 => "Yesterday".into(),
        _ => date(t),
    }
}

/// "Dec 3", with the year if it's not recent.
pub fn date(t: u64) -> String {
    let day = (t as i64 + zone() * 60).div_euclid(86400);
    let today = (now() as i64 + zone() * 60).div_euclid(86400);
            // Howard Hinnant's days-to-date.
            let z = day + 719468;
            let era = z.div_euclid(146097);
            let doe = z.rem_euclid(146097);
            let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
            let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
            let mp = (5 * doy + 2) / 153;
            let d = doy - (153 * mp + 2) / 5 + 1;
            let m = if mp < 10 { mp + 3 } else { mp - 9 };
            let y = yoe + era * 400 + (m <= 2) as i64;
            let name = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][m as usize - 1];
            if today - day < 300 { format!("{name} {d}") } else { format!("{name} {d}, {y}") }
}

pub fn length(seconds: u32) -> String {
    format!("{}:{:02}", seconds / 60, seconds % 60)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::Rect;
    use crate::model::{Clip, Item, Nib, Point, Question, Script, Template};

    fn load(dir: &Path) -> io::Result<Option<(Shelf, Vec<Note>, bool)>> {
        Ok(super::load(dir)?.map(|(shelf, notes, opened)| (shelf, notes, opened.complete)))
    }

    fn restore(dir: &Path, from: &Path, shelf: &mut Shelf, have: &[Note]) -> Result<Vec<Note>, RestoreError> {
        super::restore(dir, from, shelf, have).map(|r| r.notes)
    }

    // The version 3 note shape, as files written before formatting existed.
    #[derive(Serialize)]
    struct OldQuestion { frame: Rect, alive: bool, script: Option<Script>, completed: bool }

    // Version 3 pages had no text layer field.
    #[derive(Serialize)]
    struct OldPage { back: Option<Id>, starred: bool }

    #[derive(Serialize)]
    struct OldNote {
        id: Id,
        name: String,
        color: Rgba,
        folder: Option<Id>,
        starred: bool,
        edited: u64,
        made: u64,
        tags: Vec<String>,
        locked: bool,
        trashed: Option<u64>,
        template: Template,
        tint: u8,
        demo: bool,
        pages: Vec<OldPage>,
        items: Vec<Item>,
        questions: Vec<OldQuestion>,
        clips: Vec<Clip>,
    }

    fn temp_folder(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("smartnotes-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn a_note_left_as_new_by_the_old_writer_is_recovered() {
        let dir = temp_folder("store-old-new");
        save_note(&dir, &Note::blank(5, "one", crate::theme::INK)).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        // The writer before this change replaced the extension.
        fs::rename(dir.join("note-5.bin"), dir.join("note-5.new")).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.len(), 1, "the old .new is still the note");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn an_uncommitted_new_beside_a_live_note_is_dropped() {
        let dir = temp_folder("store-live-new");
        save_note(&dir, &Note::blank(5, "one", crate::theme::INK)).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        // A save cut short (a full disk) leaves half a note beside the good
        // one: if it were renamed into place it would not open at all.
        let bytes = fs::read(dir.join("note-5.bin")).unwrap();
        fs::write(dir.join("note-5.bin.new"), &bytes[..bytes.len() / 2]).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.len(), 1, "the committed note is the one that counts");
        assert_eq!(notes[0].name, "one", "the committed note was not replaced");
        assert!(!dir.join("note-5.bin.new").exists(), "the uncommitted copy is dropped, not kept");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_corrupt_note_is_recovered_from_its_uncommitted_save() {
        let dir = temp_folder("store-corrupt-new");
        save_note(&dir, &Note::blank(5, "one", crate::theme::INK)).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        // The committed file is corrupt, and the only copy that opens is
        // the complete uncommitted one beside it.
        let good = fs::read(dir.join("note-5.bin")).unwrap();
        fs::write(dir.join("note-5.bin.new"), &good).unwrap();
        fs::write(dir.join("note-5.bin"), b"not a note").unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.len(), 1, "the uncommitted save is the only copy that opens");
        assert_eq!(notes[0].name, "one");
        // It was promoted into place, not just read once, and the corrupt
        // file was set aside rather than overwritten.
        assert_eq!(fs::read(dir.join("note-5.bin")).unwrap(), good);
        assert!(!dir.join("note-5.bin.new").exists());
        assert!(dir.join("note-5.unreadable").exists(), "the file that would not open is kept");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_save_that_cannot_be_promoted_is_kept() {
        let dir = temp_folder("store-kept-new");
        fs::create_dir(dir.join("note-5.bin")).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        let bytes = postcard::to_extend(&Save(&Note::blank(5, "one", crate::theme::INK)), vec![VERSION]).unwrap();
        fs::write(dir.join("note-5.bin.new"), &bytes).unwrap();
        // Nothing can be renamed in a read-only notes folder, so neither the
        // directory in the way nor the save can be moved.
        let original = fs::metadata(&dir).unwrap().permissions();
        let mut perms = original.clone();
        perms.set_readonly(true);
        fs::set_permissions(&dir, perms).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert!(notes.is_empty(), "nothing that cannot be placed is loaded");
        assert!(dir.join("note-5.bin.new").exists(), "the only copy that opens is kept");
        fs::set_permissions(&dir, original).unwrap();
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_readable_note_beats_its_uncommitted_save() {
        let dir = temp_folder("store-prefer-live");
        save_note(&dir, &Note::blank(5, "one", crate::theme::INK)).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        // Both open: the committed note is still the one that counts.
        let other = Note::blank(5, "two", crate::theme::INK);
        let bytes = postcard::to_extend(&Save(&other), vec![VERSION]).unwrap();
        fs::write(dir.join("note-5.bin.new"), bytes).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.len(), 1);
        assert_eq!(notes[0].name, "one");
        assert!(!dir.join("note-5.bin.new").exists());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_half_note_with_no_other_copy_is_set_aside_not_lost() {
        let dir = temp_folder("store-half-note");
        save_shelf(&dir, &Shelf::default()).unwrap();
        let bytes = postcard::to_extend(&Save(&Note::blank(5, "one", crate::theme::INK)), vec![VERSION]).unwrap();
        fs::write(dir.join("note-5.bin.new"), &bytes[..bytes.len() / 2]).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert!(notes.is_empty());
        assert!(dir.join("note-5.unreadable").exists(), "the bytes are kept for a person");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_new_that_cannot_be_removed_keeps_the_note() {
        let dir = temp_folder("store-stuck-new");
        let n = Note::blank(5, "one", crate::theme::INK);
        save_note(&dir, &n).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        // A directory in the .new's place cannot be unlinked as a file.
        fs::create_dir(dir.join("note-5.bin.new")).unwrap();
        assert!(!remove(&dir, &n, &[]), "the delete is refused");
        assert!(dir.join("note-5.bin").exists(), "the note stays");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn discarding_a_picture_takes_its_uncommitted_save() {
        let dir = temp_folder("store-discard");
        let pending = dir.join("asset-7.png.new");
        fs::write(asset(&dir, 7), b"png").unwrap();
        fs::write(&pending, b"png").unwrap();
        discard_picture(&dir, 7);
        assert!(!asset(&dir, 7).exists());
        assert!(!pending.exists(), "no leftover to be promoted next start");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_live_shelf_drops_its_uncommitted_save() {
        let dir = temp_folder("store-shelf-live");
        save_shelf(&dir, &Shelf::default()).unwrap();
        fs::write(dir.join(format!("{SHELF}.new")), b"not json").unwrap();
        let (loaded, complete) = read_shelf(&dir);
        assert!(complete);
        assert!(loaded.is_some(), "the committed shelf is the one that counts");
        assert!(!dir.join(format!("{SHELF}.new")).exists());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_corrupt_shelf_is_recovered_from_its_uncommitted_save() {
        let dir = temp_folder("store-shelf-new");
        let shelf = Shelf { sort: Sort::Name, ..Shelf::default() };
        save_shelf(&dir, &shelf).unwrap();
        let good = fs::read(dir.join(SHELF)).unwrap();
        fs::write(dir.join(format!("{SHELF}.new")), &good).unwrap();
        fs::write(dir.join(SHELF), b"not json").unwrap();
        let (loaded, complete) = read_shelf(&dir);
        assert!(complete);
        assert_eq!(loaded.map(|s| s.sort), Some(Sort::Name), "the uncommitted shelf is the one that opens");
        assert!(!dir.join(format!("{SHELF}.new")).exists(), "it was promoted, not left behind");
        assert!(dir.join("library.unreadable").exists(), "the corrupt shelf is kept");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn deleting_a_note_takes_its_uncommitted_save_with_it() {
        let dir = temp_folder("store-delete-new");
        let n = Note::blank(5, "one", crate::theme::INK);
        save_note(&dir, &n).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();
        fs::copy(dir.join("note-5.bin"), dir.join("note-5.bin.new")).unwrap();
        // The old writer replaced the extension instead of appending to it.
        fs::copy(dir.join("note-5.bin"), dir.join("note-5.new")).unwrap();
        assert!(remove(&dir, &n, &[]));
        // The next start must not read either leftover as the deleted note.
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert!(notes.is_empty(), "a deleted note came back from its .new");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_folder_cycle_in_a_backup_does_not_crash_the_restore() {
        let (from, to) = (temp_folder("cycle-from"), temp_folder("cycle-to"));
        let mut shelf = Shelf::default();
        shelf.folders.push(Folder { id: 7, name: "Loop".into(), color: crate::theme::INK, parent: Some(7) });
        let mut n = Note::blank(1, "sheet", crate::theme::INK);
        n.folder = Some(7);
        save_note(&from, &n).unwrap();
        save_shelf(&from, &shelf).unwrap();
        let mut into = Shelf::default();
        let made = restore(&to, &from, &mut into, &[]).unwrap();
        assert_eq!(made.len(), 1);
        let f = into.folders.iter().find(|f| Some(f.id) == made[0].folder).expect("the folder came too");
        assert_eq!(f.parent, None, "the cycle is cut, not followed");
        fs::remove_dir_all(from).unwrap();
        fs::remove_dir_all(to).unwrap();
    }

    #[test]
    fn a_capped_next_does_not_hand_out_a_taken_id() {
        let (from, to) = (temp_folder("cap-from"), temp_folder("cap-to"));
        let keeper = Note::blank(MOST_IDS + 1, "keeper", crate::theme::INK);
        save_note(&to, &keeper).unwrap();
        save_note(&from, &Note::blank(1, "backup", crate::theme::INK)).unwrap();
        let (mut shelf, _, _) = load(&to).unwrap().unwrap();
        let made = restore(&to, &from, &mut shelf, &[]).unwrap();
        assert_ne!(made[0].id, keeper.id, "the restored note must not take a file's number");
        fs::remove_dir_all(from).unwrap();
        fs::remove_dir_all(to).unwrap();
    }

    #[test]
    fn a_restored_note_keeps_its_own_tree_over_a_same_named_folder() {
        let (from, to) = (temp_folder("same-name-from"), temp_folder("same-name-to"));
        let mut theirs = Shelf::default();
        theirs.folders.push(Folder { id: 20, name: "Home".into(), color: crate::theme::INK, parent: None });
        theirs.folders.push(Folder { id: 21, name: "Math".into(), color: crate::theme::INK, parent: Some(20) });
        let mut n = Note::blank(1, "sheet", crate::theme::INK);
        n.folder = Some(21);
        save_note(&from, &n).unwrap();
        save_shelf(&from, &theirs).unwrap();
        let mut into = Shelf::default();
        into.folders.push(Folder { id: 1, name: "School".into(), color: crate::theme::INK, parent: None });
        into.folders.push(Folder { id: 2, name: "Math".into(), color: crate::theme::INK, parent: Some(1) });
        let made = restore(&to, &from, &mut into, &[]).unwrap();
        let f = into.folders.iter().find(|f| Some(f.id) == made[0].folder).expect("the note is filed");
        let parent = into.folders.iter().find(|p| Some(p.id) == f.parent).expect("its parent");
        assert_eq!(parent.name, "Home", "the note kept its own tree");
        fs::remove_dir_all(from).unwrap();
        fs::remove_dir_all(to).unwrap();
    }

    #[test]
    fn a_failed_restore_leaves_the_shelf_alone() {
        use crate::model::Body;
        let (from, to) = (temp_folder("fail-from"), temp_folder("fail-to"));
        let mut shelf = Shelf::default();
        shelf.folders.push(Folder { id: 10, name: "Math".into(), color: crate::theme::INK, parent: None });
        let mut good = Note::blank(1, "filed", crate::theme::INK);
        good.folder = Some(10);
        save_note(&from, &good).unwrap();
        let mut bad = Note::blank(2, "bad pic", crate::theme::INK);
        bad.items_mut().push(Item::new(Body::Picture(7), crate::draw::rect(0.0, 0.0, 10.0, 10.0)));
        save_note(&from, &bad).unwrap();
        fs::create_dir_all(asset(&from, 7)).unwrap();
        save_shelf(&from, &shelf).unwrap();
        let mut into = Shelf::default();
        assert!(restore(&to, &from, &mut into, &[]).is_err());
        assert!(into.folders.is_empty(), "a failed restore adds no folders");
        assert_eq!(into.next, 0, "and hands out no numbers");
        fs::remove_dir_all(from).unwrap();
        fs::remove_dir_all(to).unwrap();
    }

    #[test]
    fn a_backup_whose_picture_cannot_be_copied_is_an_error() {
        use crate::model::Body;
        let (from, to) = (temp_folder("copy-fail-from"), temp_folder("copy-fail-to"));
        let mut n = Note::blank(1, "sheet", crate::theme::INK);
        n.items_mut().push(Item::new(Body::Picture(7), crate::draw::rect(0.0, 0.0, 10.0, 10.0)));
        save_note(&from, &n).unwrap();
        // It exists, but it is a directory: the copy fails rather than
        // finding nothing to copy.
        fs::create_dir_all(asset(&from, 7)).unwrap();
        let mut shelf = Shelf::default();
        assert!(matches!(restore(&to, &from, &mut shelf, &[]), Err(RestoreError::Copy(_))));
        fs::remove_dir_all(from).unwrap();
        fs::remove_dir_all(to).unwrap();
    }

    #[test]
    fn a_restored_note_keeps_its_folder_tree_and_never_a_stranger() {
        let (from, to) = (temp_folder("tree-from"), temp_folder("tree-to"));
        let mut shelf = Shelf::default();
        shelf.folders.push(Folder { id: 10, name: "Math".into(), color: crate::theme::INK, parent: None });
        shelf.folders.push(Folder { id: 11, name: "Algebra".into(), color: crate::theme::INK, parent: Some(10) });
        let mut n = Note::blank(1, "sheet", crate::theme::INK);
        n.folder = Some(11);
        save_note(&from, &n).unwrap();
        save_shelf(&from, &shelf).unwrap();
        let mut into = Shelf::default();
        let made = restore(&to, &from, &mut into, &[]).unwrap();
        let child = into.folders.iter().find(|f| Some(f.id) == made[0].folder).expect("the note is filed");
        assert_eq!(child.name, "Algebra");
        let parent = into.folders.iter().find(|f| Some(f.id) == child.parent).expect("its parent came too");
        assert_eq!(parent.name, "Math");

        // A folder number the backup does not name is not guessed from here.
        let (from2, to2) = (temp_folder("tree-stray-from"), temp_folder("tree-stray-to"));
        let mut n = Note::blank(2, "stray", crate::theme::INK);
        n.folder = Some(10);
        save_note(&from2, &n).unwrap();
        let mut into = Shelf::default();
        into.folders.push(Folder { id: 10, name: "Personal".into(), color: crate::theme::INK, parent: None });
        let made = restore(&to2, &from2, &mut into, &[]).unwrap();
        assert_eq!(made[0].folder, None, "not filed into an unrelated folder with the same number");
        for dir in [from, to, from2, to2] {
            fs::remove_dir_all(dir).unwrap();
        }
    }

    #[test]
    fn a_huge_file_number_does_not_wrap_the_next_id() {
        let dir = temp_folder("store-huge");
        save_note(&dir, &Note::blank(1, "one", crate::theme::INK)).unwrap();
        fs::write(dir.join(format!("asset-{}.png", Id::MAX)), b"x").unwrap();
        let (shelf, _, _) = load(&dir).unwrap().unwrap();
        assert!(shelf.next > 1 && shelf.next <= MOST_IDS, "next stays usable: {}", shelf.next);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_recording_is_collected_by_its_own_number_space() {
        use crate::model::Body;
        let dir = temp_folder("store-orphans");
        // A stray recording no note names.
        fs::write(dir.join("clip-99.m4a"), b"gone").unwrap();
        collect_orphans(&dir, &[]);
        assert!(!dir.join("clip-99.m4a").exists(), "an unreferenced recording is collected");

        // A note with picture 7, and another with recording 7.
        let mut a = Note::blank(1, "a", crate::theme::INK);
        a.items_mut().push(Item::new(Body::Picture(7), crate::draw::rect(0.0, 0.0, 10.0, 10.0)));
        let mut b = Note::blank(2, "b", crate::theme::INK);
        b.clips.push(Clip { id: 7, seconds: 1 });
        save_note(&dir, &a).unwrap();
        save_note(&dir, &b).unwrap();
        fs::write(dir.join("asset-7.png"), b"pic").unwrap();
        fs::write(dir.join("clip-7.m4a"), b"clip").unwrap();
        assert!(remove(&dir, &a, std::slice::from_ref(&b)));
        assert!(!dir.join("asset-7.png").exists(), "a recording's number does not keep a picture");
        assert!(dir.join("clip-7.m4a").exists(), "the recording another note uses stays");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_copied_note_file_keeps_its_own_number() {
        let dir = temp_folder("store-copy");
        save_note(&dir, &Note::blank(5, "one", crate::theme::INK)).unwrap();
        fs::copy(dir.join("note-5.bin"), dir.join("note-9.bin")).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.iter().map(|n| n.id).collect::<Vec<_>>(), [5, 9], "each file keeps its own number");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_note_left_as_new_is_recovered() {
        let dir = temp_folder("store-new");
        save_note(&dir, &Note::blank(5, "one", crate::theme::INK)).unwrap();
        fs::rename(dir.join("note-5.bin"), dir.join("note-5.bin.new")).unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.len(), 1, "the .new is the note");
        assert!(dir.join("note-5.bin").exists(), "and it is back under its own name");
        assert!(!dir.join("note-5.bin.new").exists());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn notes_that_show_different_built_in_pages_are_not_the_same_note() {
        let dir = temp_folder("content-built-in");
        let note = |back: Id| {
            let mut n = Note::blank(1, "sheet", crate::theme::INK);
            n.pages = vec![crate::model::Page { back: Some(back), ..Default::default() }];
            n
        };
        let first = crate::demo::BUILT_IN;
        assert_ne!(content(&dir, &note(first)), content(&dir, &note(first + 1)));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn notes_that_show_different_pictures_are_not_the_same_note() {
        let dir = temp_folder("content-pictures");
        fs::write(asset(&dir, 500), b"one").unwrap();
        fs::write(asset(&dir, 501), b"two").unwrap();
        let note = |back: Id| {
            let mut n = Note::blank(1, "sheet", crate::theme::INK);
            n.pages = vec![crate::model::Page { back: Some(back), ..Default::default() }];
            n
        };
        // The same picture under another number is the same note.
        assert_eq!(content(&dir, &note(500)), content(&dir, &note(500)));
        // A different picture is not, even with the same layout.
        assert_ne!(content(&dir, &note(500)), content(&dir, &note(501)));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn version_three_notes_open_with_formatting_off() {
        let old = OldNote {
            id: 77,
            name: "old note".into(),
            color: crate::theme::INK,
            folder: None,
            starred: false,
            edited: 3,
            made: 2,
            tags: vec!["school".into()],
            locked: false,
            trashed: None,
            template: Template::Blank,
            tint: 0,
            demo: false,
            pages: vec![OldPage { back: None, starred: true }],
            items: vec![],
            questions: vec![OldQuestion { frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 }, alive: true, script: None, completed: true }],
            clips: vec![],
        };
        let mut bytes = vec![3u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        let dir = temp_folder("v3-note");
        let path = dir.join("77.note");
        fs::write(&path, &bytes).unwrap();
        let n = read_note(&path).expect("a version 3 note opens");
        assert_eq!(n.name, "old note");
        assert!(n.pages[0].starred);
        assert_eq!(n.tags, ["school"]);
        assert!(n.questions[0].completed);
        assert!(!n.questions[0].formatted, "old notes start as handwriting");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_format_choice_round_trips() {
        let dir = temp_folder("v4-note");
        let mut n = Note::blank(78, "new note", crate::theme::INK);
        n.questions.push(Question { frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
            alive: true,
            script: None,
            completed: false,
            formatted: true,
            premise: None,
            division: None,
            auto: false,
        });
        save_note(&dir, &n).unwrap();
        let path = note_file(&dir, 78);
        assert_eq!(fs::read(&path).unwrap()[0], VERSION);
        let back = read_note(&path).expect("the saved note reopens");
        assert!(back.questions[0].formatted, "the choice is kept");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_note_that_cannot_be_deleted_keeps_its_pictures() {
        let dir = temp_folder("delete-locked");
        let mut n = Note::blank(1, "kept", crate::theme::INK);
        n.pages[0].back = Some(50);
        fs::create_dir_all(note_file(&dir, 1)).unwrap();
        fs::write(asset(&dir, 50), b"picture").unwrap();
        assert!(!remove(&dir, &n, &[]), "the failed delete is reported");
        assert!(asset(&dir, 50).exists(), "the note may reopen, so its page stays");
        let _ = fs::remove_dir_all(&dir);
    }
    #[test]
    fn a_stale_library_counter_never_reuses_a_picture_or_clip_id() {
        let dir = temp_folder("stale-next");
        save_shelf(&dir, &Shelf { next: 1, ..Default::default() }).unwrap();
        save_note(&dir, &Note::blank(2, "kept", crate::theme::INK)).unwrap();
        fs::write(asset(&dir, 50), b"picture").unwrap();
        fs::write(clip(&dir, 60), b"sound").unwrap();
        let (shelf, notes, _) = load(&dir).unwrap().expect("the note opens");
        assert_eq!(notes[0].id, 2);
        assert_eq!(shelf.next, 61, "the next id clears every file on disk");
        let _ = fs::remove_dir_all(&dir);
    }
    #[test]
    fn a_version_4_note_opens_without_premises() {
        let dir = temp_folder("v4-file");
        let old = v4::Note {
            id: 55,
            name: "older".into(),
            color: crate::theme::INK,
            folder: None,
            starred: false,
            edited: 2,
            made: 1,
            tags: vec![],
            locked: false,
            trashed: None,
            template: crate::model::Template::Blank,
            tint: 0,
            demo: false,
            pages: vec![v4::Page { back: Some(9), starred: true }],
            items: vec![],
            questions: vec![v4::Question { frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
                alive: true,
                script: None,
                completed: true,
                formatted: true,
            }],
            clips: vec![],
        };
        let mut bytes = vec![4u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        fs::write(note_file(&dir, 55), bytes).unwrap();
        let back = read_note(&note_file(&dir, 55)).expect("the v4 note reopens");
        assert!(back.questions[0].completed && back.questions[0].formatted);
        assert!(back.questions[0].premise.is_none());
        assert!(back.pages[0].text.is_none() && back.pages[0].starred);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_version_5_note_opens_without_a_scaffold() {
        let dir = temp_folder("v5-file");
        let old = v5::Note {
            id: 56,
            name: "before scaffolds".into(),
            color: crate::theme::INK,
            folder: None,
            starred: false,
            edited: 2,
            made: 1,
            tags: vec![],
            locked: false,
            trashed: None,
            template: crate::model::Template::Blank,
            tint: 0,
            demo: false,
            pages: vec![crate::model::Page { back: Some(9), starred: true, text: None }],
            items: vec![],
            questions: vec![v5::Question {
                frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
                alive: true,
                script: None,
                completed: true,
                formatted: true,
                premise: None,
            }],
            clips: vec![],
        };
        let mut bytes = vec![5u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        fs::write(note_file(&dir, 56), bytes).unwrap();
        let back = read_note(&note_file(&dir, 56)).expect("the v5 note reopens");
        assert_eq!(back.name, "before scaffolds");
        assert!(back.questions[0].completed && back.questions[0].formatted);
        assert!(back.questions[0].division.is_none());
        assert!(!back.questions[0].auto);
        assert!(back.pages[0].starred);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_version_6_note_opens_without_loss_in_v7() {
        let dir = temp_folder("v6-file");
        let scaffold = crate::scaffold::DivScaffold {
            kind: crate::math::DivKind::Bracket,
            rel: Rect { x: 10.0, y: 10.0, w: 200.0, h: 100.0 },
        };
        let old = v6::Note {
            id: 57,
            name: "before freeform".into(),
            color: crate::theme::INK,
            folder: None,
            starred: true,
            edited: 5,
            made: 4,
            tags: vec!["algebra".into()],
            locked: false,
            trashed: None,
            template: crate::model::Template::Grid,
            tint: 1,
            demo: false,
            pages: vec![crate::model::Page { back: None, starred: true, text: None }],
            items: vec![Item::ink(
                vec![Point { x: 20.0, y: 30.0, r: 2.0 }, Point { x: 80.0, y: 32.0, r: 2.0 }],
                Nib::Ball,
                crate::theme::INK,
            )],
            questions: vec![v6::Question {
                frame: Rect { x: 10.0, y: 20.0, w: 300.0, h: 120.0 },
                alive: true,
                script: None,
                completed: true,
                formatted: false,
                premise: None,
                division: Some(scaffold),
            }],
            clips: vec![],
        };
        let mut bytes = vec![6u8];
        bytes.extend(postcard::to_stdvec(&old).unwrap());
        fs::write(note_file(&dir, 57), bytes).unwrap();
        let back = read_note(&note_file(&dir, 57)).expect("the v6 note reopens losslessly");
        assert_eq!(back.name, "before freeform");
        assert_eq!(back.items().len(), 1);
        assert!(back.questions[0].completed);
        assert_eq!(back.questions[0].division, Some(scaffold));
        assert!(!back.questions[0].auto);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_premise_and_page_text_round_trip() {
        let dir = temp_folder("v5-premise");
        let mut n = Note::blank(79, "worksheet", crate::theme::INK);
        n.pages[0].back = Some(42);
        n.pages[0].text = Some(crate::model::PageText { spans: vec![crate::model::SpanText { text: "2x = 4".into(), region: Rect { x: 10.0, y: 20.0, w: 200.0, h: 30.0 },
            }],
            fingerprint: 777,
        });
        n.questions.push(Question { frame: Rect { x: 0.0, y: 0.0, w: 400.0, h: 200.0 },
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        n.set_premise(0, 0).expect("the row is accepted");
        save_note(&dir, &n).unwrap();
        let back = read_note(&note_file(&dir, 79)).expect("the saved note reopens");
        let premise = back
            .valid_premise(0)
            .expect("the premise survives the round trip");
        assert_eq!(premise.text, "2x = 4");
        assert_eq!(premise.layer, 777);
        let _ = fs::remove_dir_all(&dir);
    }

    /// The clone-free save must write exactly what the tidied clone wrote,
    /// dead items and all the skipped fields included.
    #[test]
    fn saved_bytes_match_the_tidied_note() {
        let ink = |x: f32, alive: bool| {
            let mut i = Item::ink(vec![Point { x, y: 1.0, r: 2.0 }, Point { x: x + 1.0, y: 2.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
            i.alive = alive;
            i
        };
        let mut n = Note::blank(3, "t", crate::theme::INK);
        n.items_mut().push(ink(0.0, true));
        n.items_mut().push(ink(5.0, false));
        n.items_mut().push(ink(9.0, true));
        n.unsaved = true;
        let got = postcard::to_extend(&Save(&n), vec![VERSION]).unwrap();
        let mut want = vec![VERSION];
        want.extend(postcard::to_stdvec(&n.tidy()).unwrap());
        assert_eq!(got, want);
    }

    /// A note file whose name is not valid UTF-8 is matched by its lossy
    /// name and, unreadable, set aside with its bytes intact — never
    /// skipped forever (main's behaviour). Filesystems that refuse such
    /// names outright (APFS) end the test at creation instead.
    #[cfg(unix)]
    #[test]
    fn a_non_utf8_note_name_is_set_aside() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let dir = std::env::temp_dir().join(format!("smartnotes-nonutf8-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join(OsStr::from_bytes(b"note-\xff.bin"));
        if fs::write(&path, b"garbage").is_err() {
            let _ = fs::remove_dir_all(&dir);
            return;
        }
        let aside = path.with_extension("unreadable");
        assert!(load(&dir).unwrap().is_none(), "nothing readable was loaded");
        assert!(!path.exists(), "the unreadable file is set aside, not left in place");
        assert_eq!(fs::read(&aside).unwrap(), b"garbage");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_set_aside_name_skips_every_taken_one() {
        let dir = temp_folder("set-aside-names");
        let path = dir.join("note-1.bin");
        fs::write(&path, b"third").unwrap();
        fs::write(dir.join("note-1.unreadable"), b"first").unwrap();
        fs::write(dir.join("note-1-2.unreadable"), b"second").unwrap();
        set_aside(&path).unwrap();
        assert_eq!(fs::read(dir.join("note-1.unreadable")).unwrap(), b"first");
        assert_eq!(fs::read(dir.join("note-1-2.unreadable")).unwrap(), b"second");
        assert_eq!(fs::read(dir.join("note-1-3.unreadable")).unwrap(), b"third");
        fs::remove_dir_all(dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn an_unopenable_note_that_cannot_be_set_aside_leaves_the_others_and_its_files() {
        use std::os::unix::fs::PermissionsExt;
        let dir = temp_folder("partial-load-store");
        let n = Note::blank(1, "readable", crate::theme::INK);
        save_note(&dir, &n).unwrap();
        fs::write(note_file(&dir, 999), b"\x01nonsense").unwrap();
        fs::write(asset(&dir, 999), b"picture").unwrap();
        fs::write(clip(&dir, 999), b"sound").unwrap();
        let mut mode = fs::metadata(&dir).unwrap().permissions();
        mode.set_mode(0o555);
        fs::set_permissions(&dir, mode).unwrap();
        let got = load(&dir);
        let mut mode = fs::metadata(&dir).unwrap().permissions();
        mode.set_mode(0o755);
        fs::set_permissions(&dir, mode).unwrap();
        let (_, notes, complete) = got.unwrap().expect("readable notes still open");
        assert_eq!(notes.len(), 1);
        assert!(!complete, "the failed note is reported as incomplete");
        assert!(asset(&dir, 999).exists(), "the unread note's picture is kept");
        assert!(clip(&dir, 999).exists(), "the unread note's recording is kept");
        fs::remove_dir_all(dir).unwrap();
    }
    #[test]
    fn an_unreadable_library_does_not_hide_the_notes() {
        let dir = temp_folder("shelf-read-error");
        save_note(&dir, &Note::blank(1, "kept", crate::theme::INK)).unwrap();
        fs::create_dir_all(dir.join(SHELF)).unwrap();
        let (_, notes, complete) = load(&dir).unwrap().expect("the notes still open");
        assert_eq!(notes.len(), 1);
        assert!(!complete, "the shelf was not read, so cleanup stays off");
        fs::remove_dir_all(dir).unwrap();
    }

    /// Two notes with the same name and the same number of pages, items
    /// and clips share the restore key, so a bucket that already holds one
    /// must still tell the other apart by its bytes.
    #[test]
    fn a_shared_key_does_not_hide_a_different_note() {
        let (from, to) = (temp_folder("same-key-from"), temp_folder("same-key-to"));
        let ink = |x: f32| Item::ink(vec![Point { x, y: 1.0, r: 2.0 }, Point { x: x + 1.0, y: 2.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
        let mut a = Note::blank(1, "sheet", crate::theme::INK);
        a.items_mut().push(ink(10.0));
        let mut b = Note::blank(2, "sheet", crate::theme::INK);
        b.items_mut().push(ink(20.0));
        save_note(&from, &a).unwrap();
        save_note(&from, &b).unwrap();
        let mut shelf = Shelf::default();
        // The library already has `a`, so `b` lands in the same bucket.
        let made = restore(&to, &from, &mut shelf, &[a]).unwrap();
        assert_eq!(made.len(), 1, "only the note the library lacks comes back");
        assert_eq!(made[0].items()[0].points()[0].x, 20.0, "it is the other note");
        let _ = fs::remove_dir_all(from);
        let _ = fs::remove_dir_all(to);
    }

    #[test]
    fn restore_remaps_colliding_clip_ids_in_two_passes() {
        let (from, to) = (temp_folder("clip-remap-from"), temp_folder("clip-remap-to"));
        let mut n = Note::blank(1, "recorded", crate::theme::INK);
        n.clips.push(Clip { id: 1, seconds: 5 });
        n.clips.push(Clip { id: 2, seconds: 8 });
        let mut s1 = Item::ink(vec![Point { x: 10.0, y: 10.0, r: 2.0 }, Point { x: 20.0, y: 10.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
        s1.heard = Some((1, 0.5));
        let mut s2 = Item::ink(vec![Point { x: 10.0, y: 30.0, r: 2.0 }, Point { x: 20.0, y: 30.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
        s2.heard = Some((2, 1.5));
        n.items_mut().push(s1);
        n.items_mut().push(s2);
        save_note(&from, &n).unwrap();
        fs::write(clip(&from, 1), b"clip-one").unwrap();
        fs::write(clip(&from, 2), b"clip-two").unwrap();

        // Start shelf.next at 1 so fresh_id allocates 2 for old clip 1 and 3 for old clip 2.
        let mut shelf = Shelf { next: 1, ..Default::default() };
        let made = restore(&to, &from, &mut shelf, &[]).unwrap();
        assert_eq!(made.len(), 1);
        let restored = &made[0];
        assert_eq!(restored.clips[0].id, 2);
        assert_eq!(restored.clips[1].id, 3);
        assert_eq!(restored.items()[0].heard, Some((2, 0.5)), "first clip stroke must stay bound to clip 0");
        assert_eq!(restored.items()[1].heard, Some((3, 1.5)), "second clip stroke must stay bound to clip 1");
        assert_eq!(fs::read(clip(&to, 2)).unwrap(), b"clip-one");
        assert_eq!(fs::read(clip(&to, 3)).unwrap(), b"clip-two");
        let _ = fs::remove_dir_all(from);
        let _ = fs::remove_dir_all(to);
    }

    #[test]
    fn failed_restore_cleans_up_earlier_copied_assets_and_clips() {
        use crate::model::Body;
        let (from, to) = (temp_folder("rollback-from"), temp_folder("rollback-to"));
        let mut ok = Note::blank(1, "first", crate::theme::INK);
        ok.pages[0].back = Some(3);
        ok.clips.push(Clip { id: 4, seconds: 2 });
        save_note(&from, &ok).unwrap();
        fs::write(asset(&from, 3), b"valid-asset").unwrap();
        fs::write(clip(&from, 4), b"valid-clip").unwrap();

        let mut bad = Note::blank(2, "second", crate::theme::INK);
        bad.items_mut().push(Item::new(Body::Picture(7), crate::draw::rect(0.0, 0.0, 10.0, 10.0)));
        save_note(&from, &bad).unwrap();
        // Directory at asset-7.png causes fs::copy to fail after note 1's files were copied.
        fs::create_dir_all(asset(&from, 7)).unwrap();

        let mut into = Shelf::default();
        assert!(restore(&to, &from, &mut into, &[]).is_err());
        let remaining: Vec<_> = fs::read_dir(&to).unwrap().flatten().collect();
        assert!(remaining.is_empty(), "failed restore must leave no copied orphan files: {remaining:?}");
        let _ = fs::remove_dir_all(from);
        let _ = fs::remove_dir_all(to);
    }

    #[test]
    fn remove_preserves_pictures_in_other_notes_undo_stack_and_extra() {
        let dir = temp_folder("remove-undo-extra");
        let mut a = Note::blank(1, "a", crate::theme::INK);
        a.pages[0].back = Some(50);
        a.items_mut().push(Item::new(crate::model::Body::Picture(51), crate::draw::rect(0.0, 0.0, 10.0, 10.0)));
        let mut b = Note::blank(2, "b", crate::theme::INK);
        b.pages[0].back = Some(50);
        // Replace page 0 in note B so asset 50 only lives in note B's Undo::All history.
        b.arrange(&[None]);
        assert_eq!(b.pages[0].back, None);
        assert!(b.undo_pictures().contains(&50));

        save_note(&dir, &a).unwrap();
        save_note(&dir, &b).unwrap();
        fs::write(asset(&dir, 50), b"shared-undo").unwrap();
        fs::write(asset(&dir, 51), b"clipboard-pic").unwrap();

        assert!(remove_with_extra(&dir, &a, std::slice::from_ref(&b), &[51]));
        assert!(asset(&dir, 50).exists(), "asset in another note's undo stack must survive");
        assert!(asset(&dir, 51).exists(), "asset referenced by clipboard must survive");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn new_leftovers_and_orphans_are_cleaned_without_resurrection() {
        let dir = temp_folder("store-issue-294");
        let mut n = Note::blank(1, "keep", crate::theme::INK);
        n.pages[0].back = Some(10);
        n.items_mut().push(Item::new(crate::model::Body::Picture(11), crate::draw::rect(0.0, 0.0, 10.0, 10.0)));
        save_note(&dir, &n).unwrap();
        save_shelf(&dir, &Shelf::default()).unwrap();

        // Valid 1x1 PNG bytes.
        let bmp = Bitmap { w: 1, h: 1, rgba: vec![255, 0, 0, 255] };
        save_picture(&dir, 10, &bmp).unwrap();
        // Stale corrupt .new beside valid asset-10.png.
        fs::write(dir.join("asset-10.png.new"), b"half-png").unwrap();
        // Corrupt asset-11.png beside valid asset-11.png.new.
        save_picture(&dir, 11, &bmp).unwrap();
        let good_png = fs::read(asset(&dir, 11)).unwrap();
        fs::write(dir.join("asset-11.png.new"), &good_png).unwrap();
        fs::write(asset(&dir, 11), b"corrupt").unwrap();
        // Stale transient export and ask .new files.
        fs::write(dir.join("export-4.new"), b"partial-pdf").unwrap();
        fs::write(dir.join("ask-name-9.txt.new"), b"partial-name").unwrap();

        let (_, notes, _) = load(&dir).unwrap().unwrap();
        assert_eq!(notes.len(), 1);
        assert!(!dir.join("export-4.new").exists());
        assert!(!dir.join("export-4").exists(), "export-.new must never become extensionless export-4");
        assert!(!dir.join("ask-name-9.txt.new").exists());
        assert!(!dir.join("asset-10.png.new").exists(), "stale .new beside valid asset is dropped");
        assert!(!dir.join("asset-11.png.new").exists(), "valid .new promoted over corrupt asset");
        assert!(dir.join("asset-11.unreadable").exists(), "corrupt asset was set aside");
        assert!(picture(&dir, 11).is_some(), "promoted asset opens as a valid PNG");

        // Orphaned committed + .new assets and clips must both be swept so neither resurrects.
        fs::remove_file(dir.join("asset-11.unreadable")).unwrap();
        fs::write(dir.join("asset-99.png"), b"orphan").unwrap();
        fs::write(dir.join("asset-99.png.new"), b"orphan-new").unwrap();
        fs::write(dir.join("clip-88.m4a"), b"orphan-clip").unwrap();
        fs::write(dir.join("clip-88.m4a.new"), b"orphan-clip-new").unwrap();
        collect_orphans(&dir, &notes);
        assert!(!dir.join("asset-99.png").exists());
        assert!(!dir.join("asset-99.png.new").exists());
        assert!(!dir.join("clip-88.m4a").exists());
        assert!(!dir.join("clip-88.m4a.new").exists());

        // discard_clip cleans both committed clip and .new.
        fs::write(clip(&dir, 7), b"audio").unwrap();
        fs::write(dir.join("clip-7.m4a.new"), b"audio-new").unwrap();
        discard_clip(&dir, 7);
        assert!(!clip(&dir, 7).exists());
        assert!(!dir.join("clip-7.m4a.new").exists());
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn load_deduplicates_folders_and_advances_next_past_folder_ids() {
        let dir = temp_folder("store-folder-ids");
        let mut shelf = Shelf { next: 1, ..Default::default() };
        shelf.folders.push(Folder { id: 50, name: "Math".into(), color: crate::theme::INK, parent: None });
        shelf.folders.push(Folder { id: 50, name: "Dup".into(), color: crate::theme::INK, parent: Some(50) });
        save_shelf(&dir, &shelf).unwrap();
        let (loaded, _, _) = load(&dir).unwrap().unwrap();
        assert_eq!(loaded.folders.len(), 1, "duplicate folder IDs are deduplicated on load");
        assert_eq!(loaded.folders[0].name, "Math");
        assert!(loaded.next >= 51, "shelf.next advances past folder IDs: {}", loaded.next);
        let _ = fs::remove_dir_all(dir);
    }
    #[test]
    fn an_unreadable_picture_file_does_not_block_orphan_collection() {
        let dir = temp_folder("store-orphan-unreadable-asset");
        let mut n = Note::blank(1, "keep", crate::theme::INK);
        n.pages[0].back = Some(5);
        save_note(&dir, &n).unwrap();
        fs::write(asset(&dir, 5), b"pic").unwrap();
        fs::write(dir.join("asset-99.unreadable"), b"bad asset").unwrap();
        fs::write(dir.join("asset-88.png"), b"orphan").unwrap();
        let (_, notes, _) = load(&dir).unwrap().unwrap();
        collect_orphans(&dir, &notes);
        assert!(asset(&dir, 5).exists(), "the referenced picture stays");
        assert!(!dir.join("asset-88.png").exists(), "an unreadable picture does not stop collection");

        // An unreadable note is different: it may name any picture, so
        // nothing is collected while one sits set aside.
        fs::write(dir.join("note-9.unreadable"), b"bad note").unwrap();
        fs::write(dir.join("asset-77.png"), b"maybe referenced").unwrap();
        collect_orphans(&dir, &notes);
        assert!(dir.join("asset-77.png").exists(), "an unreadable note blocks collection");
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn restoring_an_active_note_prefers_an_active_copy_over_a_trashed_one() {
        let (from, to) = (temp_folder("restore-trash-from"), temp_folder("restore-trash-to"));
        let mut trashed = Note::blank(1, "same", crate::theme::INK);
        trashed.trashed = Some(now());
        let active = Note::blank(2, "same", crate::theme::INK);
        save_note(&from, &Note::blank(3, "same", crate::theme::INK)).unwrap();
        save_note(&to, &trashed).unwrap();
        save_note(&to, &active).unwrap();
        let mut shelf = Shelf::default();
        let made = super::restore(&to, &from, &mut shelf, &[trashed, active]).unwrap();
        assert!(made.notes.is_empty(), "the note is already here");
        assert_eq!(made.trashed, 0, "an active copy here means the note is not only in Trash");
        let _ = fs::remove_dir_all(from);
        let _ = fs::remove_dir_all(to);
    }

    #[test]
    fn restoring_identical_notes_uses_one_existing_copy_each() {
        let (from, to) = (temp_folder("restore-dups-from"), temp_folder("restore-dups-to"));
        let a = Note::blank(1, "same", crate::theme::INK);
        let b = Note::blank(2, "same", crate::theme::INK);
        save_note(&from, &a).unwrap();
        save_note(&from, &b).unwrap();
        let mut shelf = Shelf::default();
        let made = restore(&to, &from, &mut shelf, &[a]).unwrap();
        assert_eq!(made.len(), 1, "the second identical backup note comes back");
        let _ = fs::remove_dir_all(from);
        let _ = fs::remove_dir_all(to);
    }

}
