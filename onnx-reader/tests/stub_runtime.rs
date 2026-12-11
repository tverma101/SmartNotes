//! Stub-runtime regression test, kept in its own test binary so the
//! process-global loaded-library cache cannot leak the stub into the
//! unit tests. A shared library that reports version 1.23.1 but
//! returns undersized or unreadable output tensors must make the
//! session fail closed (`None`, so the line stays grey), never copy
//! out of bounds. The stub is compiled with the host C compiler; when
//! no compiler is available the test reports and passes vacuously.

use smartnotes::reader_onnx::{StepSession, CROSS_LEN, SELF_LEN, TARGET_H, TARGET_W, VOCAB};
use smartnotes_onnx_reader::Session;
use std::path::Path;
use std::process::Command;

const STUB_C: &str = r##"
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef struct Value { void* data; int elem; long long dims[4]; int ndims; unsigned long long count; } Value;
typedef struct Info { int elem; long long dims[4]; int ndims; unsigned long long count; } Info;

static const char* mode(void) { const char* m = getenv("SMARTNOTES_STUB_MODE"); return m ? m : ""; }
static int is_correct_mode(void) { return strcmp(mode(), "correct") == 0; }
static int is_data_error_mode(void) { return strcmp(mode(), "data_error") == 0; }

static void* guard_ptr(void) {
    char* base = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return NULL;
    mprotect(base + 4096, 4096, PROT_NONE);
    return base + 4096 - 4;
}

static void shape_for(const char* name, long long* dims, int* ndims, unsigned long long* count) {
    if (strncmp(name, "logits", 6) == 0) { dims[0] = 710; *ndims = 1; *count = 710; }
    else if (strncmp(name, "present_", 8) == 0) { dims[0] = 1; dims[1] = 16; dims[2] = 2; dims[3] = 24; *ndims = 4; *count = 768; }
    else { dims[0] = 1; dims[1] = 16; dims[2] = 512; dims[3] = 24; *ndims = 4; *count = 196608; }
}

static const char* get_error_message(void* status) { (void)status; return "stub error"; }
static void* noop_success(void) { return NULL; }
static void release_any(void* p) { free(p); }
static void* make_dummy(void** out) { *out = calloc(1, 16); return NULL; }
static void* create_env(int sev, const char* name, void** out) { (void)sev; (void)name; return make_dummy(out); }
static void* create_opts(void** out) { return make_dummy(out); }
static void* create_mem(int a, int b, void** out) { (void)a; (void)b; return make_dummy(out); }
static void* create_session(void* env, const char* model, void* opts, void** out) { (void)env; (void)model; (void)opts; return make_dummy(out); }
static void* append_provider(void* opts, const char* name, const char** keys, const char** vals, unsigned long n) { (void)opts; (void)name; (void)keys; (void)vals; (void)n; return calloc(1, 8); }

static void* create_tensor(void* mem, void* data, unsigned long bytes, const long long* shape, unsigned long nshape, int elem, void** out) {
    (void)mem;
    Value* v = calloc(1, sizeof(Value));
    v->data = data; v->elem = elem;
    v->ndims = nshape <= 4 ? (int)nshape : 4;
    unsigned long long count = 1;
    for (int i = 0; i < v->ndims; i++) { v->dims[i] = shape[i]; count *= (unsigned long long)shape[i]; }
    v->count = bytes / (elem == 1 ? 4 : 8);
    (void)count;
    *out = v;
    return NULL;
}

static void* err_status(void) { return calloc(1, 8); }

static void* get_mutable_data(void* value, void** out) {
    if (is_data_error_mode()) return err_status();
    Value* v = (Value*)value;
    if (!v) return err_status();
    *out = v->data;
    return NULL;
}

static void* run_model(void* session, void* opts, const char** in_names, void** in_vals, unsigned long n_in, const char** out_names, unsigned long n_out, void** out_vals) {
    (void)session; (void)opts; (void)in_names; (void)in_vals; (void)n_in;
    for (unsigned long i = 0; i < n_out; i++) {
        Value* v = calloc(1, sizeof(Value));
        v->elem = 1;
        if (is_correct_mode() || is_data_error_mode()) {
            shape_for(out_names[i], v->dims, &v->ndims, &v->count);
            v->data = is_correct_mode() ? calloc(v->count, 4) : guard_ptr();
        } else {
            v->dims[0] = 1; v->ndims = 1; v->count = 1;
            v->data = guard_ptr();
        }
        out_vals[i] = v;
    }
    return NULL;
}

static void* get_type_and_shape(void* value, void** out) {
    if (!value) return err_status();
    Value* v = (Value*)value;
    Info* info = calloc(1, sizeof(Info));
    info->elem = v->elem; info->ndims = v->ndims; info->count = v->count;
    for (int i = 0; i < v->ndims && i < 4; i++) info->dims[i] = v->dims[i];
    *out = info;
    return NULL;
}
static void* get_element_type(void* info, int* out) { *out = ((Info*)info)->elem; return NULL; }
static void* get_dimensions_count(void* info, unsigned long* out) { *out = (unsigned long)((Info*)info)->ndims; return NULL; }
static void* get_dimensions(void* info, long long* vals, unsigned long len) {
    Info* i2 = (Info*)info;
    for (unsigned long i = 0; i < len && i < (unsigned long)i2->ndims && i < 4; i++) vals[i] = i2->dims[i];
    return NULL;
}
static void* get_shape_count(void* info, unsigned long* out) { *out = (unsigned long)((Info*)info)->count; return NULL; }

static void* api_table[512];
static int initialized = 0;
static void ensure_init(void) {
    if (initialized) return;
    initialized = 1;
    api_table[2] = (void*)get_error_message;
    api_table[3] = (void*)create_env;
    api_table[7] = (void*)create_session;
    api_table[9] = (void*)run_model;
    api_table[10] = (void*)create_opts;
    api_table[17] = (void*)noop_success;
    api_table[19] = (void*)noop_success;
    api_table[23] = (void*)noop_success;
    api_table[24] = (void*)noop_success;
    api_table[25] = (void*)noop_success;
    api_table[49] = (void*)create_tensor;
    api_table[51] = (void*)get_mutable_data;
    api_table[60] = (void*)get_element_type;
    api_table[61] = (void*)get_dimensions_count;
    api_table[62] = (void*)get_dimensions;
    api_table[64] = (void*)get_shape_count;
    api_table[65] = (void*)get_type_and_shape;
    api_table[69] = (void*)create_mem;
    api_table[92] = (void*)release_any;
    api_table[93] = (void*)release_any;
    api_table[94] = (void*)release_any;
    api_table[95] = (void*)release_any;
    api_table[96] = (void*)release_any;
    api_table[99] = (void*)release_any;
    api_table[100] = (void*)release_any;
    api_table[130] = (void*)noop_success;
    api_table[216] = (void*)append_provider;
}

static void* stub_get_api(unsigned int version) { ensure_init(); return version == 23 ? (void*)api_table : NULL; }
static const char* stub_get_version(void) { return "1.23.1"; }
static void* base_table[2];

__attribute__((visibility("default"))) void* OrtGetApiBase(void) {
    ensure_init();
    base_table[0] = (void*)stub_get_api;
    base_table[1] = (void*)stub_get_version;
    return base_table;
}
"##;

fn host_compiler() -> Option<String> {
    for candidate in ["cc", "clang", "gcc"] {
        if Command::new(candidate).arg("--version").output().is_ok_and(|out| out.status.success()) {
            return Some(candidate.to_string());
        }
    }
    None
}

#[test]
fn mismatched_stub_outputs_fail_closed_without_crashing() {
    let Some(compiler) = host_compiler() else {
        eprintln!("no host C compiler; stub runtime test skipped");
        return;
    };
    let dir = std::env::temp_dir().join(format!("smartnotes-stub-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("stub test dir");
    let src = dir.join("stub.c");
    let lib_name = if cfg!(target_os = "macos") { "libstubonnx.dylib" } else { "libstubonnx.so" };
    let lib = dir.join(lib_name);
    std::fs::write(&src, STUB_C).expect("write stub source");
    let mut cmd = Command::new(&compiler);
    if cfg!(target_os = "macos") {
        cmd.arg("-dynamiclib");
    } else {
        cmd.arg("-shared");
    }
    let built = cmd.arg("-fPIC").arg(&src).arg("-o").arg(&lib).output().expect("run host compiler");
    assert!(built.status.success(), "stub compile failed: {}", String::from_utf8_lossy(&built.stderr));

    let mut session = Session::open(Some(&lib), Path::new("encoder.onnx"), Path::new("decoder.onnx")).expect("stub session opens");
    let pixels = vec![0.0f32; 3 * TARGET_W * TARGET_H];
    std::env::set_var("SMARTNOTES_STUB_MODE", "mismatch");
    assert!(session.encode(&pixels).is_none(), "undersized guard-page outputs grey instead of crashing");
    std::env::set_var("SMARTNOTES_STUB_MODE", "data_error");
    assert!(session.encode(&pixels).is_none(), "unreadable output data greys instead of zero-filling");
    std::env::set_var("SMARTNOTES_STUB_MODE", "correct");
    let cross = session.encode(&pixels).expect("correct stub encode works");
    assert_eq!(cross.len(), CROSS_LEN);
    let mask = [-1.0e9f32, -1.0e9];
    let (logits, present) = session.step(0, 0, &mask, &vec![0.0f32; SELF_LEN], &cross).expect("correct stub step works");
    assert_eq!(logits.len(), VOCAB);
    assert_eq!(present.len(), SELF_LEN + 8 * 16 * 24);
    std::env::remove_var("SMARTNOTES_STUB_MODE");
    drop(session);
    let _ = std::fs::remove_dir_all(&dir);
}
