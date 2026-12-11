//! ONNX Runtime session for the v2.1 line reader bundle.
//!
//! Choice: a minimal hand-written FFI over the ONNX Runtime C API with
//! dynamic loading, instead of the `ort` crate. The crate builds with no
//! ONNX Runtime present and reports "no reader" until a shell hands it a
//! 1.23.1 library path; there is no build-time download, no bundled binary
//! and no version-skewed generated binding. The `OrtApi` field indices
//! below are those of the 1.23.1 C header in declaration order, counted
//! including the macro-generated `Release*` fields and excluding two
//! parameter and comment lookalikes, verified against the loaded library.
//! Sessions are used from one shell worker thread at a time.

use smartnotes::reader_onnx::{Bundle, Calibration, OnnxReader, StepSession, CROSS_LEN, SELF_LEN, TARGET_H, TARGET_W, VOCAB};
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::path::Path;
use std::sync::Mutex;

const API_VERSION: u32 = 23;
const PINNED_VERSION: &str = "1.23.1";
const LOG_ERROR: c_int = 3;
const ELEM_FLOAT: c_int = 1;
const ELEM_INT64: c_int = 7;
const GRAPH_ALL: c_int = 99;
const ALLOC_DEVICE: c_int = 0;
const MEM_DEFAULT: c_int = 0;

mod slot {
    pub const GET_ERROR_MESSAGE: usize = 2;
    pub const RELEASE_STATUS: usize = 93;
    pub const CREATE_ENV: usize = 3;
    pub const RELEASE_ENV: usize = 92;
    pub const CREATE_SESSION: usize = 7;
    pub const RELEASE_SESSION: usize = 95;
    pub const RUN: usize = 9;
    pub const CREATE_SESSION_OPTIONS: usize = 10;
    pub const RELEASE_SESSION_OPTIONS: usize = 100;
    pub const DISABLE_MEM_PATTERN: usize = 17;
    pub const DISABLE_CPU_MEM_ARENA: usize = 19;
    pub const SET_GRAPH_OPT: usize = 23;
    pub const SET_INTRA_THREADS: usize = 24;
    pub const SET_INTER_THREADS: usize = 25;
    pub const CREATE_TENSOR: usize = 49;
    pub const GET_TENSOR_DATA: usize = 51;
    pub const RELEASE_VALUE: usize = 96;
    pub const CREATE_MEM_INFO: usize = 69;
    pub const RELEASE_MEM_INFO: usize = 94;
    pub const ADD_CONFIG_ENTRY: usize = 130;
    pub const APPEND_PROVIDER: usize = 216;
}

type Status = *mut c_void;
type GetErrorMessage = unsafe extern "C" fn(*const c_void) -> *const c_char;
type ReleaseStatus = unsafe extern "C" fn(*mut c_void);
type CreateEnv = unsafe extern "C" fn(c_int, *const c_char, *mut *mut c_void) -> Status;
type ReleaseOne = unsafe extern "C" fn(*mut c_void);
type CreateSessionOptions = unsafe extern "C" fn(*mut *mut c_void) -> Status;
type SetThreads = unsafe extern "C" fn(*mut c_void, c_int) -> Status;
type OptsOnly = unsafe extern "C" fn(*mut c_void) -> Status;
type AddEntry = unsafe extern "C" fn(*mut c_void, *const c_char, *const c_char) -> Status;
type SetLevel = unsafe extern "C" fn(*mut c_void, c_int) -> Status;
type AppendProvider = unsafe extern "C" fn(*mut c_void, *const c_char, *const *const c_char, *const *const c_char, usize) -> Status;
type CreateSession = unsafe extern "C" fn(*mut c_void, *const c_char, *mut c_void, *mut *mut c_void) -> Status;
type CreateMemInfo = unsafe extern "C" fn(c_int, c_int, *mut *mut c_void) -> Status;
type CreateTensor = unsafe extern "C" fn(*const c_void, *mut c_void, usize, *const i64, usize, c_int, *mut *mut c_void) -> Status;
type GetData = unsafe extern "C" fn(*mut c_void, *mut *mut c_void) -> Status;
type Run = unsafe extern "C" fn(
    *mut c_void,
    *const c_void,
    *const *const c_char,
    *const *mut c_void,
    usize,
    *const *const c_char,
    usize,
    *mut *mut c_void,
) -> Status;
type GetApi = unsafe extern "C" fn(u32) -> *const c_void;
type GetVersion = unsafe extern "C" fn() -> *const c_char;
type OrtGetApiBase = unsafe extern "C" fn() -> *const c_void;

#[repr(C)]
struct DlInfo {
    fname: *const c_char,
    fbase: *mut c_void,
    sname: *const c_char,
    saddr: *mut c_void,
}
extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    fn dladdr(addr: *const c_void, info: *mut DlInfo) -> c_int;
}

const RTLD_NOW: c_int = 2;

unsafe fn slot<T>(api: *const c_void, index: usize) -> T {
    let ptr = *(api as *const usize).add(index) as *const c_void;
    std::mem::transmute_copy(&ptr)
}

pub struct Library {
    api: *const c_void,
    version: String,
}

// The loaded handle is leaked on purpose: the api table must outlive every
// session, and an app loads this library once.
unsafe impl Send for Library {}
unsafe impl Sync for Library {}

static LOADED: Mutex<Option<Vec<Library>>> = Mutex::new(None);

fn sibling_library() -> Option<String> {
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    unsafe {
        let mut info = DlInfo { fname: std::ptr::null(), fbase: std::ptr::null_mut(), sname: std::ptr::null(), saddr: std::ptr::null_mut() };
        if dladdr(sibling_library as *const c_void, &mut info) != 0 || info.fname.is_null() {
            return None;
        }
        let path = CStr::from_ptr(info.fname).to_string_lossy().into_owned();
        let dir = Path::new(&path).parent()?;
        for name in ["libonnxruntime.so", "libonnxruntime.dylib"] {
            let cand = dir.join(name);
            if cand.is_file() {
                return Some(cand.to_string_lossy().into_owned());
            }
        }
        None
    }
    #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
    {
        None
    }
}

fn try_load(path: &str) -> Result<Library, String> {
    let cname = CString::new(path).map_err(|_| "bad library path".to_string())?;
    let sym = CString::new("OrtGetApiBase").unwrap();
    unsafe {
        let handle = dlopen(cname.as_ptr(), RTLD_NOW);
        if handle.is_null() {
            return Err(format!("cannot load ONNX Runtime library: {path}"));
        }
        let raw = dlsym(handle, sym.as_ptr());
        if raw.is_null() {
            return Err(format!("OrtGetApiBase not found in {path}"));
        }
        let base_fn: OrtGetApiBase = std::mem::transmute(raw);
        let base = base_fn();
        if base.is_null() {
            return Err("OrtGetApiBase returned null".into());
        }
        let get_api: GetApi = slot(base, 0);
        let get_version: GetVersion = slot(base, 1);
        let api = get_api(API_VERSION);
        if api.is_null() {
            return Err("ONNX Runtime rejected API version 23".into());
        }
        let ver_ptr = get_version();
        let version = if ver_ptr.is_null() { String::new() } else { CStr::from_ptr(ver_ptr).to_string_lossy().into_owned() };
        if !version.starts_with(PINNED_VERSION) {
            return Err(format!("ONNX Runtime {version} found; this reader needs {PINNED_VERSION}"));
        }
        let _ = Box::leak(Box::new(handle));
        Ok(Library { api, version })
    }
}

/// Loads the pinned ONNX Runtime from an explicit path first, then the
/// platform loader names, then a sibling of this library. The first
/// candidate that loads and reports 1.23.1 wins.
pub fn load_library(explicit: Option<&Path>) -> Result<(usize, String), String> {
    let mut cache = LOADED.lock().unwrap();
    if let Some(libs) = cache.as_ref() {
        if let Some(lib) = libs.first() {
            return Ok((lib.api as usize, lib.version.clone()));
        }
    }
    let mut candidates: Vec<String> = Vec::new();
    if let Some(p) = explicit {
        candidates.push(p.to_string_lossy().into_owned());
    }
    candidates.push("libonnxruntime.so".into());
    candidates.push("libonnxruntime.dylib".into());
    if let Some(s) = sibling_library() {
        candidates.push(s);
    }
    candidates.dedup();
    let mut last_err = "no ONNX Runtime library candidate".to_string();
    for cand in &candidates {
        match try_load(cand) {
            Ok(lib) => {
                let out = (lib.api as usize, lib.version.clone());
                *cache = Some(vec![lib]);
                return Ok(out);
            }
            Err(e) => last_err = e,
        }
    }
    Err(last_err)
}

pub struct Session {
    api: *const c_void,
    env: *mut c_void,
    mem: *mut c_void,
    encoder: *mut c_void,
    decoder: *mut c_void,
    last_error: String,
}

unsafe impl Send for Session {}

fn cstr(s: &str) -> CString {
    CString::new(s).unwrap_or_else(|_| CString::new("").unwrap())
}

/// Intra-op threads, explicit and small. SMARTNOTES_ONNX_THREADS overrides
/// (clamped to 1..=8) so a shell can measure the choice on its hardware;
/// the default is 2.
fn intra_threads() -> c_int {
    match std::env::var("SMARTNOTES_ONNX_THREADS").ok().and_then(|v| v.parse::<i32>().ok()) {
        Some(n) => n.clamp(1, 8),
        None => 2,
    }
}

impl Session {
    fn fail(&mut self, status: Status) -> String {
        unsafe {
            let msg: GetErrorMessage = slot(self.api, slot::GET_ERROR_MESSAGE);
            let rel: ReleaseStatus = slot(self.api, slot::RELEASE_STATUS);
            let text = if status.is_null() {
                "unknown ONNX Runtime error".to_string()
            } else {
                let p = msg(status);
                let t = if p.is_null() { "unknown ONNX Runtime error".to_string() } else { CStr::from_ptr(p).to_string_lossy().into_owned() };
                rel(status);
                t
            };
            self.last_error = text.clone();
            text
        }
    }

    fn check(&mut self, status: Status) -> Result<(), String> {
        if status.is_null() {
            Ok(())
        } else {
            Err(self.fail(status))
        }
    }

    pub fn open(library: Option<&Path>, encoder: &Path, decoder: &Path) -> Result<Session, String> {
        let (api_usize, _version) = load_library(library)?;
        let api = api_usize as *const c_void;
        let mut s = Session { api, env: std::ptr::null_mut(), mem: std::ptr::null_mut(), encoder: std::ptr::null_mut(), decoder: std::ptr::null_mut(), last_error: String::new() };
        unsafe {
            let create_env: CreateEnv = slot(api, slot::CREATE_ENV);
            let name = cstr("smartnotes_reader");
            let mut env: *mut c_void = std::ptr::null_mut();
            let st = create_env(LOG_ERROR, name.as_ptr(), &mut env);
            s.env = env;
            s.check(st)?;
            let create_mem: CreateMemInfo = slot(api, slot::CREATE_MEM_INFO);
            let mut mem: *mut c_void = std::ptr::null_mut();
            let st = create_mem(ALLOC_DEVICE, MEM_DEFAULT, &mut mem);
            s.mem = mem;
            s.check(st)?; s.encoder = s.make_session(encoder)?;
            s.decoder = s.make_session(decoder)?;
        }
        Ok(s)
    }

    unsafe fn make_session(&mut self, model: &Path) -> Result<*mut c_void, String> {
        let api = self.api;
        let create_opts: CreateSessionOptions = slot(api, slot::CREATE_SESSION_OPTIONS);
        let mut opts: *mut c_void = std::ptr::null_mut();
        self.check(create_opts(&mut opts))?;
        let result = (|owner: &mut Session| -> Result<*mut c_void, String> {
            let threads = intra_threads();
            let intra: SetThreads = slot(api, slot::SET_INTRA_THREADS); owner.check(intra(opts, threads))?;
            let inter: SetThreads = slot(api, slot::SET_INTER_THREADS); owner.check(inter(opts, 1))?;
            let dis_arena: OptsOnly = slot(api, slot::DISABLE_CPU_MEM_ARENA); owner.check(dis_arena(opts))?;
            let dis_pat: OptsOnly = slot(api, slot::DISABLE_MEM_PATTERN); owner.check(dis_pat(opts))?;
            let add: AddEntry = slot(api, slot::ADD_CONFIG_ENTRY);
            for (k, v) in [("session.set_denormal_as_zero", "1"), ("session.use_env_allocators", "1"), ("session.intra_op.allow_spinning", "0")] {
                owner.check(add(opts, cstr(k).as_ptr(), cstr(v).as_ptr()))?;
            }
            let set_level: SetLevel = slot(api, slot::SET_GRAPH_OPT); owner.check(set_level(opts, GRAPH_ALL))?;
            let append: AppendProvider = slot(api, slot::APPEND_PROVIDER);
            let key = cstr("intra_op_num_threads");
            let val = cstr(&threads.to_string());
            let keys = [key.as_ptr()];
            let vals = [val.as_ptr()]; let st = append(opts, cstr("XNNPACK").as_ptr(), keys.as_ptr(), vals.as_ptr(), 1);
            if st.is_null() {
                eprintln!("[smartnotes-onnx] XNNPACK execution provider enabled (intra-op threads {threads})");
            } else {
                eprintln!("[smartnotes-onnx] XNNPACK unavailable, using CPU (intra-op threads {threads})");
                let rel: ReleaseStatus = slot(api, slot::RELEASE_STATUS);
                rel(st);
            }
            let create: CreateSession = slot(api, slot::CREATE_SESSION);
            let mut session: *mut c_void = std::ptr::null_mut();
            let model_c = cstr(&model.to_string_lossy());
            let env = owner.env; owner.check(create(env, model_c.as_ptr(), opts, &mut session))?;
            Ok(session)
        })(self);
        let rel: ReleaseOne = slot(api, slot::RELEASE_SESSION_OPTIONS);
        rel(opts);
        result
    }

    pub fn last_error(&self) -> &str {
        &self.last_error
    }

    unsafe fn tensor(&mut self, data: *mut c_void, len_bytes: usize, shape: &[i64], elem: c_int) -> Result<*mut c_void, String> {
        let create: CreateTensor = slot(self.api, slot::CREATE_TENSOR);
        let mut value: *mut c_void = std::ptr::null_mut();
        self.check(create(self.mem, data, len_bytes, shape.as_ptr(), shape.len(), elem, &mut value))?;
        Ok(value)
    }

    unsafe fn tensor_data(&mut self, value: *mut c_void) -> Result<*mut c_void, String> {
        let get: GetData = slot(self.api, slot::GET_TENSOR_DATA);
        let mut ptr: *mut c_void = std::ptr::null_mut();
        self.check(get(value, &mut ptr))?;
        Ok(ptr)
    }

    unsafe fn copy_out(&mut self, value: *mut c_void, dst: &mut [f32]) {
        let ptr = self.tensor_data(value).unwrap_or(std::ptr::null_mut());
        if !ptr.is_null() {
            std::ptr::copy_nonoverlapping(ptr as *const f32, dst.as_mut_ptr(), dst.len());
        }
    }

    unsafe fn release(&mut self, value: *mut c_void) {
        if !value.is_null() {
            let rel: ReleaseOne = slot(self.api, slot::RELEASE_VALUE);
            rel(value);
        }
    }

    unsafe fn run(
        &mut self,
        session: *mut c_void,
        in_names: &[CString],
        inputs: &[*mut c_void],
        out_names: &[CString],
    ) -> Result<Vec<*mut c_void>, String> {
        let run_fn: Run = slot(self.api, slot::RUN);
        let in_ptrs: Vec<*const c_char> = in_names.iter().map(|n| n.as_ptr()).collect();
        let out_ptrs: Vec<*const c_char> = out_names.iter().map(|n| n.as_ptr()).collect();
        let mut outputs = vec![std::ptr::null_mut(); out_names.len()];
        let st = run_fn(session, std::ptr::null(), in_ptrs.as_ptr(), inputs.as_ptr(), inputs.len(), out_ptrs.as_ptr(), outputs.len(), outputs.as_mut_ptr());
        self.check(st)?;
        Ok(outputs)
    }
}

const CROSS_NAMES: [&str; 8] = ["cross_k0", "cross_v0", "cross_k1", "cross_v1", "cross_k2", "cross_v2", "cross_k3", "cross_v3"];
const PRESENT_NAMES: [&str; 8] = ["present_self_k0", "present_self_v0", "present_self_k1", "present_self_v1", "present_self_k2", "present_self_v2", "present_self_k3", "present_self_v3"];
const PAST_NAMES: [&str; 8] = ["past_self_k0", "past_self_v0", "past_self_k1", "past_self_v1", "past_self_k2", "past_self_v2", "past_self_k3", "past_self_v3"];

impl StepSession for Session {
    fn encode(&mut self, pixels: &[f32]) -> Option<Vec<f32>> {
        match self.encode_inner(pixels) {
            Ok(v) => Some(v),
            Err(e) => {
                self.last_error = e;
                None
            }
        }
    }

    fn step(&mut self, token_id: i64, step_pos: i64, mask: &[f32], past_self: &[f32], cross: &[f32]) -> Option<(Vec<f32>, Vec<f32>)> {
        match self.step_inner(token_id, step_pos, mask, past_self, cross) {
            Ok(v) => Some(v),
            Err(e) => {
                self.last_error = e;
                None
            }
        }
    }
}

impl Session {
    fn encode_inner(&mut self, pixels: &[f32]) -> Result<Vec<f32>, String> {
        if pixels.len() != 3 * TARGET_W * TARGET_H {
            return Err("bad pixel plane size".into());
        }
        unsafe {
            let shape = [1i64, 3, TARGET_H as i64, TARGET_W as i64];
            let input = self.tensor(pixels.as_ptr() as *mut c_void, pixels.len() * 4, &shape, ELEM_FLOAT)?;
            let names_in = [cstr("pixel_values")];
            let names_out: Vec<CString> = CROSS_NAMES.iter().map(|n| cstr(n)).collect();
            let result = self.run(self.encoder, &names_in, &[input], &names_out);
            self.release(input); let outputs = result?;
            let mut flat = vec![0.0f32; CROSS_LEN];
            let each = CROSS_LEN / 8;
            for (i, out) in outputs.iter().enumerate() {
                self.copy_out(*out, &mut flat[i * each..(i + 1) * each]);
                self.release(*out);
            }
            Ok(flat)
        }
    }

    fn step_inner(&mut self, token_id: i64, step_pos: i64, mask: &[f32], past_self: &[f32], cross: &[f32]) -> Result<(Vec<f32>, Vec<f32>), String> {
        if past_self.is_empty() || !past_self.len().is_multiple_of(SELF_LEN) || cross.len() != CROSS_LEN {
            return Err("bad cache size".into());
        }
        unsafe {
            let mut tok = [token_id];
            let mut pos = [step_pos];
            let each_self = past_self.len() / 8;
            let past_seq = (each_self / (16 * 24)) as i64;
            let each_cross = CROSS_LEN / 8;
            let mut inputs: Vec<*mut c_void> = Vec::new();
            let mut created: Vec<*mut c_void> = Vec::new();
            let make = |s: &mut Session, data: *mut c_void, bytes: usize, shape: &[i64], elem: c_int, created: &mut Vec<*mut c_void>| -> Result<*mut c_void, String> {
                let v = s.tensor(data, bytes, shape, elem)?;
                created.push(v);
                Ok(v)
            };
            let t_tok = make(self, tok.as_mut_ptr() as *mut c_void, 8, &[1, 1], ELEM_INT64, &mut created)?;
            let t_pos = make(self, pos.as_mut_ptr() as *mut c_void, 8, &[1], ELEM_INT64, &mut created)?;
            let t_mask = make(self, mask.as_ptr() as *mut c_void, mask.len() * 4, &[1, 1, 1, mask.len() as i64], ELEM_FLOAT, &mut created)?;
            inputs.push(t_tok);
            inputs.push(t_pos);
            inputs.push(t_mask);
            for i in 0..8 {
                let chunk = &past_self[i * each_self..(i + 1) * each_self];
                let v = make(self, chunk.as_ptr() as *mut c_void, chunk.len() * 4, &[1, 16, past_seq, 24], ELEM_FLOAT, &mut created)?;
                inputs.push(v);
            }
            for i in 0..8 {
                let chunk = &cross[i * each_cross..(i + 1) * each_cross];
                let v = make(self, chunk.as_ptr() as *mut c_void, chunk.len() * 4, &[1, 16, 512, 24], ELEM_FLOAT, &mut created)?;
                inputs.push(v);
            }
            let mut names_in: Vec<CString> = vec![cstr("token_id"), cstr("step_pos"), cstr("self_attn_mask")];
            names_in.extend(PAST_NAMES.iter().map(|n| cstr(n)));
            names_in.extend(CROSS_NAMES.iter().map(|n| cstr(n)));
            let mut names_out: Vec<CString> = vec![cstr("logits")];
            names_out.extend(PRESENT_NAMES.iter().map(|n| cstr(n)));
            let result = self.run(self.decoder, &names_in, &inputs, &names_out);
            let outputs = result;
            for v in &created {
                self.release(*v);
            }
            let outputs = outputs?;
            let mut logits = vec![0.0f32; VOCAB];
            self.copy_out(outputs[0], &mut logits);
            let each_present = each_self + 16 * 24;
            let mut present = vec![0.0f32; each_present * 8];
            for (i, out) in outputs[1..].iter().enumerate() {
                self.copy_out(*out, &mut present[i * each_present..(i + 1) * each_present]);
            }
            for out in &outputs {
                self.release(*out);
            }
            Ok((logits, present))
        }
    }
}

/// Opens a fully verified reader for a bundle directory. The calibration
/// file, when the directory holds one, is parsed here; core refuses it
/// unless its recognizer identity matches this bundle.
pub fn open_reader(bundle_dir: &Path, library: Option<&Path>) -> Result<OnnxReader<Session>, String> {
    let bundle = Bundle::load(bundle_dir).map_err(|e| format!("bundle refused: {e:?}"))?;
    let session = Session::open(library, &bundle_dir.join(smartnotes::reader_onnx::ENCODER_FILE), &bundle_dir.join(smartnotes::reader_onnx::DECODER_FILE))?;
    let mut reader = OnnxReader::new(bundle, session);
    let calib_path = bundle_dir.join("tablet-reading-calibration.json");
    if calib_path.is_file() {
        let text = std::fs::read_to_string(&calib_path).map_err(|_| "calibration unreadable".to_string())?;
        reader.calibration = Some(Calibration::parse(&text).ok_or_else(|| "calibration malformed".to_string())?);
    }
    Ok(reader)
}

impl Drop for Session {
    fn drop(&mut self) {
        unsafe {
            let rel_s: ReleaseOne = slot(self.api, slot::RELEASE_SESSION);
            if !self.decoder.is_null() {
                rel_s(self.decoder);
            }
            if !self.encoder.is_null() {
                rel_s(self.encoder);
            }
            let rel_m: ReleaseOne = slot(self.api, slot::RELEASE_MEM_INFO);
            if !self.mem.is_null() {
                rel_m(self.mem);
            }
            let rel_e: ReleaseOne = slot(self.api, slot::RELEASE_ENV);
            if !self.env.is_null() {
                rel_e(self.env);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_absent_library_is_no_reader_not_a_crash() {
        let err = load_library(Some(Path::new("/nonexistent-smartnotes/libonnxruntime.so"))).unwrap_err();
        assert!(!err.is_empty());
    }

    #[test]
    fn a_foreign_bundle_is_no_reader() {
        let err = open_reader(Path::new("/nonexistent-smartnotes-bundle"), None).err().unwrap();
        assert!(err.contains("bundle refused"), "{err}");
    }

    /// Real-bundle smoke test, ignored until a human points it at a local
    /// bundle and ONNX Runtime 1.23.1 library. Environment:
    /// SMARTNOTES_ONNX_BUNDLE, SMARTNOTES_ONNX_LIBRARY (optional).
    #[test]
    #[ignore]
    fn real_bundle_reads_generated_ink() {
        use smartnotes::hand;
        use smartnotes::line_input::build;
        use smartnotes::lines::group;
        use smartnotes::model::{Item, Nib};
        use smartnotes::reader::LineReader;
        use smartnotes::theme::INK;
        let dir = std::env::var("SMARTNOTES_ONNX_BUNDLE").expect("SMARTNOTES_ONNX_BUNDLE");
        let lib = std::env::var("SMARTNOTES_ONNX_LIBRARY").ok().map(std::path::PathBuf::from);
        let mut reader = open_reader(Path::new(&dir), lib.as_deref()).expect("open reader");
        for (text, seed) in [("2x+6=14", 7u32), ("2x=8", 8), ("x=4", 9), ("x=5", 10)] {
            let mut items = Vec::new();
            for (_, strokes) in hand::write(text, 40.0, 100.0, 48.0, seed) {
                for points in strokes.into_iter().filter(|p: &Vec<_>| !p.is_empty()) {
                    items.push(Item::ink(points, Nib::Ball, INK));
                }
            }
            let refs: Vec<&Item> = items.iter().collect();
            let groups = group(&refs);
            let input = build(&refs, &groups[0]).unwrap();
            let d = reader.read_detailed(&input);
            eprintln!("{text} -> text={:?} min_p={:?} why={:?}", d.text, d.min_prob, d.why);
            let read = d.read();
            assert_eq!(read.text.as_deref(), Some(text), "transcript for {text}");
            let _ = LineReader::read(&mut reader, &input);
        }
        // An unsupported word stays grey: the reader evidence is kept for
        // debugging, but no confident transcript reaches the checker.
        let mut items = Vec::new();
        for (_, strokes) in hand::write("hello", 40.0, 100.0, 48.0, 12) {
            for points in strokes.into_iter().filter(|p: &Vec<_>| !p.is_empty()) {
                items.push(Item::ink(points, Nib::Ball, INK));
            }
        }
        let refs: Vec<&Item> = items.iter().collect();
        let groups = group(&refs);
        let input = build(&refs, &groups[0]).unwrap();
        let d = reader.read_detailed(&input);
        eprintln!("hello -> text={:?} min_p={:?} why={:?}", d.text, d.min_prob, d.why);
        assert_eq!(d.why, Some(smartnotes::reader_onnx::Why::LowConfidence));
        assert!(smartnotes::reader::transcript(&d.read(), smartnotes::reader::TextFormat::Latex).is_none());
    }

    /// The full app path with the real bundle: generated lines are read,
    /// checked exactly, and marked. Ignored for the same reason as above.
    #[test]
    #[ignore]
    fn app_marks_generated_lines_with_real_bundle() {
        use smartnotes::app::{App, Screen};
        use smartnotes::check::LineState;
        use smartnotes::model::{Item, Nib, Question, State};
        use smartnotes::theme::INK;
        let dir = std::env::var("SMARTNOTES_ONNX_BUNDLE").expect("SMARTNOTES_ONNX_BUNDLE");
        let lib = std::env::var("SMARTNOTES_ONNX_LIBRARY").ok().map(std::path::PathBuf::from);
        let mut reader = open_reader(Path::new(&dir), lib.as_deref()).expect("open reader");
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let Screen::Note(i) = app.screen else { panic!("a note is open") };
        let n = &mut app.notes[i];
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 420.0), alive: true, script: None, completed: false });
        for (row, text) in ["2x+6=14", "2x=8", "x=4", "x=5"].iter().enumerate() {
            let y = 100.0 + row as f32 * 70.0;
            for (_, strokes) in smartnotes::hand::write(text, 40.0, y, 48.0, 7 + row as u32) {
                for points in strokes.into_iter().filter(|p: &Vec<_>| !p.is_empty()) {
                    let mut item = Item::ink(points, Nib::Ball, INK);
                    item.question = Some(0);
                    n.items.push(item);
                }
            }
        }
        let last = n.items.len() - 1;
        n.record(smartnotes::model::Undo::Flip(vec![last]));
        app.undo();
        app.frame(0.0);
        app.redo();
        app.frame(1.0);
        assert!(app.read_due(&mut reader));
        let note = app.note().unwrap();
        eprintln!("transcripts: {:?}; states: {:?}", note.line_texts.get(&0), note.line_states.get(&0));
        let states: Vec<_> = note.lines(0).iter().map(|l| l.state).collect();
        assert_eq!(states, [State::Unread, State::Right, State::Right, State::Wrong]);
        assert!(matches!(note.line_states[&0][3], LineState::Wrong { ref counterexample } if counterexample.values() == [('x', smartnotes::math::Rational::from_int(4))]));
        app.frame(3.0);
        assert!(app.wake().is_none(), "wake after settling: {:?}", app.wake());
    }
}
