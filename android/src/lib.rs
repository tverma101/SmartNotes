//! Android shell. Java forwards the surface and the pen; one render thread owns
//! the app and sleeps whenever nothing is changing. What the app wants from Android
//! (the keyboard, a picture) goes back through `next`, which a Java thread waits on.
#![cfg(target_os = "android")]
#![allow(non_snake_case)]

use app::app::{App, Ask, Can, ExplainerSave, Keys, Kind, Phase, Pointer};
use app::explainer::{
    ExplainerReply, ExplainerRequest, ExplainerSettings, ExplainerSink, HttpMethod, Transport,
};
use app::gpu::Screen;
use raw_window_handle::{AndroidDisplayHandle, AndroidNdkWindowHandle};
use std::ffi::{c_char, c_int, c_void, CString};
use std::path::{Path, PathBuf};
use std::ptr::NonNull;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{channel, sync_channel, Receiver, Sender, SyncSender};
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

mod reader;

#[link(name = "android")]
extern "C" {
    fn ANativeWindow_fromSurface(env: *mut c_void, surface: *mut c_void) -> *mut c_void;
    fn ANativeWindow_release(window: *mut c_void);
}
#[link(name = "log")]
extern "C" {
    fn __android_log_write(level: c_int, tag: *const c_char, text: *const c_char) -> c_int;
}

/// Holds the window open until dropped.
struct Window(NonNull<c_void>);
unsafe impl Send for Window {}
impl Drop for Window {
    fn drop(&mut self) {
        unsafe { ANativeWindow_release(self.0.as_ptr()) }
    }
}

enum Msg {
    Surface {
        window: Window,
        w: u32,
        h: u32,
        density: f32,
    },
    Gone(SyncSender<()>),
    Touch {
        p: Pointer,
        age: f32,
    },
    Hover,
    Back(SyncSender<bool>),
    Escape(SyncSender<bool>),
    Save(SyncSender<()>),
    Restore(SyncSender<bool>),
    Key(char),
    Done {
        what: c_int,
        id: u64,
        count: u64,
    },
    /// A worksheet import finished, with the source's total page count.
    DonePages {
        what: c_int,
        id: u64,
        count: u64,
        total: i64,
        /// The proven text layers, extracted on the import thread.
        layers: Vec<app::pdftext::ExtractedPage>,
    },
    /// The picker was dismissed. Nothing was staged under this id.
    Cancelled {
        what: c_int,
        id: u64,
    },
    /// The tablet went into dark mode, or out of it.
    Night(bool),
    /// Back in view.
    Show,
    /// Another app sent a PDF.
    Worksheet,
    /// The reader worker finished one batch and checked it in core; the
    /// render thread only applies the outcome.
    InkChecked(u64, app::reader::Outcome),
    /// The shell reader state changed, for the AI page.
    ReaderNote(String),
    /// A verified reader bundle is installed (or is not), as reported on
    /// launch and after provisioning.
    #[cfg_attr(not(feature = "onnx-reader"), allow(dead_code))]
    ReaderInstalled(bool),
    /// The reader download reached this whole percent.
    ReaderProgress(u8),
    /// The reader download ended: 0 installed, 1 failed, 2 cancelled.
    ReaderDownloadDone(u8, String),
    /// The explainer worker finished one call; its result file is ready.
    Explained(u64),
}

// Both directions. Pad.java has the same numbers.
const KEYBOARD: i64 = 1;
const PICTURE: i64 = 2;
const PDF: i64 = 3;
const EXPORT: i64 = 4;
const RECORD: i64 = 5;
const STOP_RECORDING: i64 = 6;
const PLAY: i64 = 7;
const STOP_PLAYING: i64 = 8;
const SHARE: i64 = 9;
const PRINT: i64 = 10;
const SHOT: i64 = 11;
const CAMERA: i64 = 12;
const BACKUP: i64 = 13;
const RESTORE: i64 = 14;
const OWNER: i64 = 15;
const AWAKE: i64 = 16;
const DARK: i64 = 17;
const EXPLAIN: i64 = 18;
const EXPLAIN_SAVE: i64 = 19;
const READER_DOWNLOAD: i64 = 20;
const READER_CANCEL: i64 = 21;
#[allow(dead_code)]
const READER_ENABLED: i64 = 22;
const READER_DELETE: i64 = 23;
const FULL: i64 = 24;

/// What Java should do next: `(what, full 64-bit id)`.
static ASKS: Mutex<Vec<(i64, u64)>> = Mutex::new(Vec::new());
static ASKED: Condvar = Condvar::new();

#[derive(Clone, Default)]
struct AndroidConfig {
    dir: PathBuf,
    chatty: bool,
    camera: bool,
    secure: bool,
    explain_url: String,
    explain_model: String,
    explain_key_saved: bool,
    reader_url_set: bool,
    reader_dir: Option<PathBuf>,
    reader_lib: Option<PathBuf>,
}

/// Process-wide configuration pushed over JNI by `Main.onCreate`, replacing
/// `Os.setenv` so Java threads never mutate POSIX `environ` while Rust
/// threads read it.
static CONFIG: OnceLock<Mutex<AndroidConfig>> = OnceLock::new();

fn config() -> std::sync::MutexGuard<'static, AndroidConfig> {
    CONFIG
        .get_or_init(|| Mutex::new(AndroidConfig::default()))
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

/// The notes folder, configured by Main.java.
fn dir() -> PathBuf {
    let d = config().dir.clone();
    if !d.as_os_str().is_empty() {
        return d;
    }
    std::env::var_os("SMARTNOTES_DIR")
        .unwrap_or_default()
        .into()
}

#[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
pub(crate) fn reader_paths() -> (Option<PathBuf>, Option<PathBuf>) {
    let c = config();
    (c.reader_dir.clone(), c.reader_lib.clone())
}

/// One export request's name, PDF and page, keyed by a token Java receives.
static NEXT_FILE: AtomicU64 = AtomicU64::new(1);

fn remember(path: &Path, name: &str) -> u64 {
    let id = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
    let dir = dir();
    let _ = std::fs::write(dir.join(format!("ask-name-{id}.txt")), name);
    let _ = std::fs::write(
        dir.join(format!("ask-path-{id}.txt")),
        path.as_os_str().to_string_lossy().as_bytes(),
    );
    id
}

/// The source name belongs to one PDF request, not to whichever finished last.
fn take_pdf_name(first: u64) -> String {
    let path = dir().join(format!("name-{first}.txt"));
    let name = std::fs::read_to_string(&path).unwrap_or_default();
    let _ = std::fs::remove_file(path);
    name
}

fn pass_on(asks: Vec<Ask>) {
    if asks.is_empty() {
        return;
    }
    let mut out = ASKS.lock().unwrap();
    // Closing one box to open another shouldn't drop the keyboard in between.
    let keyboard = asks.iter().rposition(|a| matches!(a, Ask::Keyboard(_)));
    let reader_enabled = asks.iter().rposition(|a| matches!(a, Ask::ReaderEnabled(_)));
    for (i, ask) in asks.into_iter().enumerate() {
        let (what, id) = match ask {
            Ask::Keyboard(_) if keyboard != Some(i) => continue,
            Ask::ReaderEnabled(_) if reader_enabled != Some(i) => continue,
            Ask::Keyboard(keys) => (
                KEYBOARD,
                match keys {
                    Keys::Off => 0,
                    Keys::Text => 1,
                    Keys::Literal => 2,
                    Keys::Address => 3,
                },
            ),
            Ask::Picture(id) => (PICTURE, id),
            Ask::Pdf(id) => (PDF, id),
            // Each export has its own PDF; Java reads this request's path and name by token.
            Ask::Export(path, name) => (EXPORT, remember(&path, &name)),
            Ask::Share(path, name) => (SHARE, remember(&path, &name)),
            Ask::Print(path, name) => (PRINT, remember(&path, &name)),
            Ask::Shot(path, name, page) => {
                let id = remember(&path, &name);
                let _ = std::fs::write(dir().join(format!("ask-page-{id}.txt")), page.to_string());
                (SHOT, id)
            }
            Ask::Camera(id) => (CAMERA, id),
            Ask::Backup => (BACKUP, 0),
            Ask::Restore => (RESTORE, 0),
            Ask::Owner => (OWNER, 0),
            Ask::Awake(on) => (AWAKE, on as u64),
            Ask::Dark(on) => (DARK, on as u64),
            Ask::Full(on) => (FULL, on as u64),
            Ask::Record(id) => (RECORD, id),
            Ask::StopRecording => (STOP_RECORDING, 0),
            Ask::Play(id) => (PLAY, id),
            Ask::StopPlaying => (STOP_PLAYING, 0),
            // The key goes to Java in memory over JNI on its own thread;
            // plaintext never touches disk, so process death in the
            // handoff cannot leave it behind.
            Ask::ExplainerSave(save) => {
                explain_save_thread(save);
                continue;
            }
            Ask::ReaderDownload => (READER_DOWNLOAD, 0),
            Ask::ReaderDownloadCancel => (READER_CANCEL, 0),
            // Apply the reader switch synchronously on the app thread instead
            // of bouncing asynchronously through the Java UI thread so quick
            // Disable -> Enable toggles cannot race behind a newly sent batch.
            Ask::ReaderEnabled(on) => {
                if let Some(reader) = READER.get() {
                    reader.set_enabled(on);
                }
                continue;
            }
            Ask::ReaderDelete => (READER_DELETE, 0),
        };
        out.push((what, id));
    }
    ASKED.notify_one();
}

/// The JVM and the activity context, kept so a settings save can be handed
/// to Java in memory over JNI. Set from JNI_OnLoad and Pad.setContext.
static JVM: OnceLock<jni::JavaVM> = OnceLock::new();
static CONTEXT: OnceLock<jni::objects::GlobalRef> = OnceLock::new();
static KEYS_CLASS: OnceLock<jni::objects::GlobalRef> = OnceLock::new();

/// Hands explainer saves to Java's Keystore store on one side thread, in
/// the order they were asked for, so the render thread never waits on
/// crypto or disk and a quick second save cannot land before the first.
/// The key crosses as a Java String argument; the Rust copy is wiped
/// right after the call.
fn explain_save_thread(save: ExplainerSave) {
    let tx = SAVE_QUEUE.get_or_init(|| {
        let (tx, rx) = channel::<ExplainerSave>();
        let _ = std::thread::Builder::new()
            .name("explainer-save".into())
            .spawn(move || {
            while let Ok(mut save) = rx.recv() {
                let ok = explain_save_now(&save);
                if let Some(key) = &mut save.key {
                    // Best effort: overwrite the bytes before the String drops.
                    unsafe { key.as_mut_vec() }.fill(0);
                }
                    send(Msg::Done {
                        what: EXPLAIN_SAVE as c_int,
                        id: 1,
                        count: ok as u64,
                    });
            }
        });
        tx
    });
    if tx.send(save).is_err() {
        send(Msg::Done {
            what: EXPLAIN_SAVE as c_int,
            id: 1,
            count: 0,
        });
    }
}

static SAVE_QUEUE: OnceLock<Sender<ExplainerSave>> = OnceLock::new();

/// jni 0.21 never clears a Java exception for the caller, and a pending
/// one poisons every later JNI call on this thread. Describe it (to the
/// log) and clear it, so no error path returns with one still set.
fn clear_pending_exception(env: &jni::JNIEnv) {
    if env.exception_check().unwrap_or(false) {
        let _ = env.exception_describe();
        let _ = env.exception_clear();
    }
}

fn explain_save_now(save: &ExplainerSave) -> bool {
    // A Rust panic must never unwind out of the save thread (and never
    // anywhere near the FFI): catch it, clear any Java exception it left
    // pending, and report the save as failed.
    let result =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| explain_save_inner(save)));
    match result {
        Ok(ok) => ok,
        Err(_) => {
            if let Some(vm) = JVM.get() {
                if let Ok(env) = vm.attach_current_thread() {
                    clear_pending_exception(&env);
                }
            }
            false
        }
    }
}

fn explain_save_inner(save: &ExplainerSave) -> bool {
    let (Some(vm), Some(context), Some(class)) = (JVM.get(), CONTEXT.get(), KEYS_CLASS.get())
    else {
        return false;
    };
    let Ok(mut env) = vm.attach_current_thread() else {
        return false;
    };
    let key = match &save.key {
        Some(key) => match env.new_string(key) {
            Ok(s) => Some(s),
            Err(_) => {
                clear_pending_exception(&env);
                return false;
            }
        },
        None => None,
    };
    let base_url = match env.new_string(&save.base_url) {
        Ok(s) => s,
        Err(_) => {
            clear_pending_exception(&env);
            return false;
        }
    };
    let model = match env.new_string(&save.model) {
        Ok(s) => s,
        Err(_) => {
            clear_pending_exception(&env);
            return false;
        }
    };
    let key_null = jni::objects::JObject::null();
    let key_value = match &key {
        Some(s) => jni::objects::JValue::Object(s),
        None => jni::objects::JValue::Object(&key_null),
    };
    let jclass: &jni::objects::JClass = <&jni::objects::JClass>::from(class.as_obj());
    let args = [
        jni::objects::JValue::Object(context.as_obj()),
        jni::objects::JValue::Object(&base_url),
        jni::objects::JValue::Object(&model),
        key_value,
        jni::objects::JValue::Bool(save.remove_key as jni::sys::jboolean),
    ];
    match env.call_static_method(
        jclass,
        "applySave",
        "(Landroid/content/Context;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Z)Z",
        &args,
    ) {
        Ok(out) => {
            if env.exception_check().unwrap_or(false) {
                clear_pending_exception(&env);
                return false;
            }
            out.z().unwrap_or_else(|_| {
                clear_pending_exception(&env);
                false
            })
        }
        Err(_) => {
            clear_pending_exception(&env);
            false
        }
    }
}

static APP: OnceLock<Sender<Msg>> = OnceLock::new();

fn send(m: Msg) {
    let tx = APP.get_or_init(|| {
        std::panic::set_hook(Box::new(|e| log(&e.to_string())));
        let (tx, rx) = channel();
        let reply = tx.clone();
        std::thread::Builder::new()
            .name("smartnotes".into())
            .spawn(move || run(rx, reply))
            .expect("render thread");
        tx
    });
    let _ = tx.send(m);
}

/// Whether this is a test build, which may log frames and what the reader
/// read. What someone writes never reaches the log of an ordinary build.
/// Main.java sets it via `Pad.configure` before the library starts.
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
pub(crate) fn chatty() -> bool {
    config().chatty
}

fn log(s: &str) {
    if let Ok(s) = CString::new(s) {
        unsafe { __android_log_write(6, c"SmartNotes".as_ptr(), s.as_ptr()) };
    }
}

/// The reader worker, kept reachable so Java threads can turn it on or
/// off (disable, delete) without crossing the render thread.
static READER: OnceLock<reader::Reader> = OnceLock::new();

const FRAME: f64 = 1.0 / 120.0;

fn run(rx: Receiver<Msg>, reply: Sender<Msg>) {
    let clock = Instant::now();
    let now = || clock.elapsed().as_secs_f64();
    let instance = wgpu::Instance::default();
    let note_reply = reply.clone();
    let reader = reader::Reader::new(
        move |id, outcome| {
            let _ = reply.send(Msg::InkChecked(id, outcome));
        },
        move |note| {
            let _ = note_reply.send(Msg::ReaderNote(note));
        },
    );
    if let Some(r) = &reader {
        let _ = READER.set(r.clone());
    }
    let mut app: Option<App> = None;
    // Drop order matters: the screen must go before the window it draws to.
    let mut out: Option<(Screen, Window)> = None;
    let mut due: Option<f64> = None;
    let mut night = false;
    let mut waiting = false;
    // The reader's report can beat the first surface, so it is kept.
    let mut installed: Option<bool> = None;
    #[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
    let mut frames_drawn: u64 = 0;
    loop {
        let mut next = match due.filter(|_| out.is_some()) {
            None => match rx.recv() {
                Ok(m) => Some(m),
                Err(_) => return,
            },
            Some(t) => rx
                .recv_timeout(Duration::from_secs_f64((t - now()).max(0.0)))
                .ok(),
        };
        // Take everything that has arrived, then draw once.
        while let Some(m) = next {
            match m {
                Msg::Surface {
                    window,
                    w,
                    h,
                    density,
                } => {
                    let same_window = out.as_ref().is_some_and(|(_, cur)| cur.0 == window.0);
                    let (dw, dh) = (w as f32 / density, h as f32 / density);
                    match &mut app {
                        Some(a) => {
                            a.resize(dw, dh, density);
                            // A new surface can mean a new activity, which
                            // starts with the system's bars shown.
                            a.shell_attached();
                        }
                        None => {
                            let cfg = config().clone();
                            // Older builds left a plaintext key file here
                            // when the process died mid-handoff, and a call
                            // killed mid-flight leaves its step and reply
                            // files; sweep exactly those names at startup.
                            app::store::sweep_explainer_handoffs(&dir());
                            let mut a = App::load(dw, dh, density, &dir());
                            // The fixture worker is always ready. The real
                            // reader decides from the installed-bundle
                            // report instead (ReaderInstalled), so a build
                            // with no bundle starts grey, not pending.
                            #[cfg(feature = "reader-fixture")]
                            if reader.is_some() {
                                a.reader_available();
                            }
                            #[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
                            let can_download = cfg.reader_url_set;
                            #[cfg(not(all(feature = "onnx-reader", not(feature = "reader-fixture"))))]
                            let can_download = false;
                            a.can = Can {
                                pictures: true,
                                pdfs: true,
                                audio: true,
                                export: true,
                                share: true,
                                shot: true,
                                print: true,
                                camera: cfg.camera,
                                dark: true,
                                awake: true,
                                backup: true,
                                owner: cfg.secure,
                                reader_download: can_download,
                            };
                            a.apply_explainer_settings(ExplainerSettings {
                                base_url: cfg.explain_url,
                                model: cfg.explain_model,
                                // Main.java re-verifies this from the Keystore
                                // store on every start; it is never trusted
                                // from a file.
                                key_saved: cfg.explain_key_saved,
                                key_from_environment: false,
                            });
                            a.set_night(night);
                            if std::mem::take(&mut waiting) {
                                a.worksheet_in();
                            }
                            if let Some(installed) = installed {
                                a.set_reader_installed(installed);
                                if let Some(r) = &reader {
                                    r.set_enabled(a.reader_active());
                                }
                            }
                            app = Some(a);
                        }
                    }
                    if same_window {
                        if let Some((screen, _)) = &mut out {
                            screen.resize(w, h);
                        }
                    } else {
                        drop(out.take());
                        out = match show(&instance, &window, w, h) {
                            Ok(s) => {
                                app.as_mut().unwrap().scene.text.changed = true;
                                Some((s, window))
                            }
                            Err(e) => {
                                log(&e);
                                None
                            }
                        };
                    }
                }
                Msg::Gone(done) => {
                    out = None;
                    let _ = done.send(());
                }
                Msg::Touch { mut p, age } => {
                    p.time = now() - age as f64;
                    if let Some(a) = &mut app {
                        a.pointer(&p);
                    }
                }
                Msg::Save(done) => {
                    if let Some(a) = &mut app {
                        a.hide();
                    }
                    let _ = done.send(());
                }
                Msg::Restore(done) => {
                    let available = if let Some(a) = &mut app {
                        a.restored();
                        true
                    } else {
                        false
                    };
                    let _ = done.send(available);
                }
                Msg::Key(c) => {
                    if let Some(a) = &mut app {
                        a.key(c);
                    }
                }
                Msg::Done { what, id, count } => {
                    let Some(a) = &mut app else { break };
                    match what as i64 {
                        KEYBOARD => a.keyboard_gone(),
                        PICTURE | CAMERA => a.picture_ready(id),
                        OWNER => a.owner_here(),
                        PDF => {
                            let name = take_pdf_name(id);
                            a.pdf_ready(id, count, count, &name);
                        }
                        EXPLAIN_SAVE => a.explainer_saved(count != 0),
                        RECORD => {
                            if count == 0 {
                                a.recording_failed(id);
                            } else {
                                let at = now();
                                a.recording_started(id, at);
                            }
                        }
                        STOP_RECORDING => a.recording_stopped(),
                        PLAY => a.played(),
                        _ => {}
                    }
                }
                Msg::DonePages {
                    what,
                    id,
                    count,
                    total,
                    layers,
                } => {
                    let Some(a) = &mut app else { break };
                    if what as i64 == PDF {
                        let name = take_pdf_name(id);
                        a.pdf_ready_with_text(id, count, total.max(0) as u64, &name, &layers);
                    }
                }
                Msg::Cancelled { what, id } => {
                    if let Some(a) = &mut app {
                        if what as i64 == PDF {
                            a.pdf_cancelled(id);
                        } else if what as i64 == EXPORT {
                            a.export_cancelled();
                        }
                    }
                }
                Msg::Night(on) => {
                    night = on;
                    if let Some(a) = &mut app {
                        a.set_night(on);
                    }
                }
                Msg::Worksheet => match &mut app {
                    Some(a) => a.worksheet_in(),
                    None => waiting = true,
                },
                Msg::Show => {
                    if let Some(a) = &mut app {
                        a.show();
                    }
                }
                Msg::Hover => {
                    if let Some(a) = &mut app {
                        a.hover(now());
                    }
                }
                Msg::InkChecked(id, outcome) => {
                    if let Some(a) = &mut app {
                        #[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
                        if chatty() {
                            log(&format!("apply batch {id} texts={:?} states={:?}", outcome.texts, outcome.states));
                        }
                        let _applied = a.apply_checked_batch(id, outcome);
                        #[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
                        if chatty() {
                            log(&format!("apply batch {id} applied={_applied}"));
                        }
                        send_reads(a, reader.as_ref());
                    }
                }
                Msg::ReaderNote(note) => {
                    if let Some(a) = &mut app {
                        a.set_reader_note(Some(note).filter(|n| !n.is_empty()));
                    }
                }
                Msg::ReaderInstalled(yes) => {
                    installed = Some(yes);
                    if let Some(a) = &mut app {
                        a.set_reader_installed(yes);
                        if let Some(r) = &reader {
                            r.set_enabled(a.reader_active());
                        }
                    }
                }
                Msg::ReaderProgress(percent) => {
                    if let Some(a) = &mut app {
                        a.reader_download_progress(percent);
                    }
                }
                Msg::ReaderDownloadDone(code, message) => {
                    if let Some(a) = &mut app {
                        a.reader_download_ended(code, &message);
                        if let Some(r) = &reader {
                            r.set_enabled(a.reader_active());
                        }
                        send_reads(a, reader.as_ref());
                    }
                }
                Msg::Explained(id) => {
                    if let Some(a) = &mut app {
                        let reply = take_explain_result(id);
                        a.finish_explainer(id, reply);
                        send_explains(a);
                    }
                }
                Msg::Back(done) => {
                    let _ = done.send(app.as_mut().is_some_and(|a| a.back()));
                }
                Msg::Escape(done) => {
                    let _ = done.send(app.as_mut().is_some_and(|a| a.escape()));
                }
            }
            next = rx.try_recv().ok();
        }
        let Some(a) = &mut app else { continue };
        pass_on(std::mem::take(&mut a.asks));
        let Some((screen, _)) = &mut out else {
            // Nothing is drawn out of view, so no frame saves what just came
            // in, and Android may end the process at any time.
            a.save_pending();
            continue;
        };
        let t = now();
        if a.wake().is_some_and(|w| w <= t) {
            screen.draw(a.frame(t));
            #[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
            if chatty() {
                frames_drawn += 1;
                log(&format!("frame {frames_drawn} t={t:.3} wake={:?}", a.wake()));
            }
            pass_on(std::mem::take(&mut a.asks));
            send_reads(a, reader.as_ref());
            send_explains(a);
        }
        due = a.wake().map(|w| w.max(t + FRAME));
    }
}

/// Hands a settled question to the reader worker, off the render thread.
/// The one-batch rule and refused-batch fallback live in core.
fn send_reads(a: &mut App, reader: Option<&reader::Reader>) {
    let Some(reader) = reader else { return };
    if !a.reader_active() {
        return;
    }
    a.pump_reader(reader);
}

/// Hands a consented explanation to Java's explainer thread by file, like an
/// export request. The call itself, and the key, stay on the Java side.
struct ExplainSink;

impl ExplainerSink for ExplainSink {
    fn send(&self, request: ExplainerRequest) -> bool {
        let method = match request.method {
            HttpMethod::Get => "GET",
            HttpMethod::Post => "POST",
        };
        let _ = std::fs::write(
            dir().join(format!("explain-{}.json", request.id)),
            serde_json::json!({
                "url": request.url,
                "body": request.body,
                "method": method,
                "key_optional": request.key_optional,
                "with_key": request.with_key,
                "max_bytes": request.max_bytes,
                "timeout_ms": request.timeout_secs * 1000,
            })
            .to_string(),
        );
        let mut asks = ASKS.lock().unwrap();
        asks.push((EXPLAIN, request.id));
        ASKED.notify_one();
        true
    }
}

fn send_explains(a: &mut App) {
    a.pump_explainer(&ExplainSink);
}

/// Reads and removes one explainer result file Java wrote.
fn take_explain_result(id: u64) -> ExplainerReply {
    let result_path = dir().join(format!("explain-{id}-result.json"));
    let request_path = dir().join(format!("explain-{id}.json"));
    let text = std::fs::read_to_string(&result_path).unwrap_or_default();
    let _ = std::fs::remove_file(&result_path);
    let _ = std::fs::remove_file(&request_path);
    let Ok(value) = serde_json::from_str::<serde_json::Value>(&text) else {
        return ExplainerReply::failed(Transport::Offline);
    };
    match value.get("kind").and_then(|k| k.as_str()) {
        Some("nokey") => ExplainerReply::failed(Transport::NoKey),
        Some("timeout") => ExplainerReply::failed(Transport::Timeout),
        Some("offline") => ExplainerReply::failed(Transport::Offline),
        _ => ExplainerReply {
            status: value.get("status").and_then(|s| s.as_u64()).unwrap_or(0) as u16,
            retry_after: value.get("retry_after").and_then(|s| s.as_u64()),
            body: value
                .get("body")
                .and_then(|b| b.as_str())
                .unwrap_or_default()
                .as_bytes()
                .to_vec(),
            transport: Transport::None,
        },
    }
}

fn show(instance: &wgpu::Instance, window: &Window, w: u32, h: u32) -> Result<Screen, String> {
    let surface = unsafe {
        instance.create_surface_unsafe(wgpu::SurfaceTargetUnsafe::RawHandle {
            raw_display_handle: Some(AndroidDisplayHandle::new().into()),
            raw_window_handle: AndroidNdkWindowHandle::new(window.0).into(),
        })
    };
    Screen::new(instance, surface.map_err(|e| e.to_string())?, w, h)
}

#[no_mangle]
pub extern "system" fn JNI_OnLoad(
    vm: *mut jni::sys::JavaVM,
    _reserved: *mut c_void,
) -> jni::sys::jint {
    match unsafe { jni::JavaVM::from_raw(vm) } {
        Ok(vm) => {
            let _ = JVM.set(vm);
            jni::sys::JNI_VERSION_1_6
        }
        Err(_) => jni::sys::JNI_ERR,
    }
}

fn jstring_opt(env: &mut jni::JNIEnv, s: jni::objects::JString) -> Option<String> {
    if s.is_null() {
        return None;
    }
    let out = env
        .get_string(&s)
        .ok()
        .map(|v| v.to_string_lossy().into_owned());
    clear_pending_exception(env);
    out.filter(|v| !v.is_empty())
}

/// Pushes process-wide shell paths, capabilities and timezone offset into Rust
/// memory under a mutex instead of calling POSIX `setenv`.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_configure(
    mut env: jni::JNIEnv,
    _: jni::objects::JClass,
    dir: jni::objects::JString,
    chatty: jni::sys::jboolean,
    tz_minutes: c_int,
    camera: jni::sys::jboolean,
    secure: jni::sys::jboolean,
    explain_url: jni::objects::JString,
    explain_model: jni::objects::JString,
    explain_key_saved: jni::sys::jboolean,
    reader_url_set: jni::sys::jboolean,
    reader_dir: jni::objects::JString,
    reader_lib: jni::objects::JString,
) {
    let dir = jstring_opt(&mut env, dir).unwrap_or_default();
    let explain_url = jstring_opt(&mut env, explain_url).unwrap_or_default();
    let explain_model = jstring_opt(&mut env, explain_model).unwrap_or_default();
    let reader_dir = jstring_opt(&mut env, reader_dir).map(PathBuf::from);
    let reader_lib = jstring_opt(&mut env, reader_lib).map(PathBuf::from);
    app::store::set_timezone_offset(tz_minutes as i64);
    let mut cfg = config();
    if !dir.is_empty() {
        cfg.dir = PathBuf::from(dir);
    }
    cfg.chatty = chatty != 0;
    cfg.camera = camera != 0;
    cfg.secure = secure != 0;
    cfg.explain_url = explain_url;
    cfg.explain_model = explain_model;
    cfg.explain_key_saved = explain_key_saved != 0;
    cfg.reader_url_set = reader_url_set != 0;
    if reader_dir.is_some() {
        cfg.reader_dir = reader_dir;
    }
    if reader_lib.is_some() {
        cfg.reader_lib = reader_lib;
    }
}

/// Updates the local UTC offset in minutes without touching `environ`.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_setTimezone(
    _: *mut c_void,
    _: *mut c_void,
    tz_minutes: c_int,
) {
    app::store::set_timezone_offset(tz_minutes as i64);
}

/// Keeps the application context and the ExplainerKeys class alive for later
/// JNI calls from Rust threads. Runs on a Java thread, where FindClass
/// sees the app classloader.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_setContext(
    mut env: jni::JNIEnv,
    _: jni::objects::JObject,
    context: jni::objects::JObject,
) {
    if let Ok(global) = env.new_global_ref(&context) {
        let _ = CONTEXT.set(global);
    }
    if let Ok(class) = env.find_class("com/tverma101/smartnotes/ExplainerKeys") {
        if let Ok(global) = env.new_global_ref(&*class) {
            let _ = KEYS_CLASS.set(global);
        }
    }
}

// ---- called from Java (Pad.java) ----

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_surface(
    env: *mut c_void,
    _: *mut c_void,
    surface: *mut c_void,
    w: c_int,
    h: c_int,
    density: f32,
) {
    if let Some(window) = NonNull::new(unsafe { ANativeWindow_fromSurface(env, surface) }) {
        send(Msg::Surface {
            window: Window(window),
            w: w as u32,
            h: h as u32,
            density,
        });
    }
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_gone(_: *mut c_void, _: *mut c_void) {
    let (tx, rx) = sync_channel(1);
    send(Msg::Gone(tx));
    let _ = rx.recv_timeout(Duration::from_secs(2));
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_touch(
    _: *mut c_void,
    _: *mut c_void,
    id: c_int,
    kind: c_int,
    phase: c_int,
    x: f32,
    y: f32,
    pressure: f32,
    age: f32,
) {
    let kind = [
        Kind::Finger,
        Kind::Pen,
        Kind::Eraser,
        Kind::Mouse,
        Kind::Button,
    ][kind.clamp(0, 4) as usize];
    let phase = [Phase::Down, Phase::Move, Phase::Up, Phase::Cancel][phase.clamp(0, 3) as usize];
    send(Msg::Touch {
        p: Pointer {
            id,
            kind,
            phase,
            x,
            y,
            pressure,
            time: 0.0,
        },
        age,
    });
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_hover(_: *mut c_void, _: *mut c_void) {
    send(Msg::Hover);
}

/// Reports whether a provisioned bundle is present. Paths come from Rust's
/// mutex-guarded `CONFIG` set by `Pad.configure`. Nothing is opened here: the
/// reader worker loads the bundle lazily on its first read, so startup
/// stays fast. The worker says so on the AI page if loading fails.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_loadReader(
    _: *mut c_void,
    _: *mut c_void,
) {
    #[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
    {
        let found = reader_paths()
            .0
            .map(|dir| {
                dir.join("encoder_int8.onnx").is_file()
                    && dir.join("decoder_step_int8.onnx").is_file()
            })
            .unwrap_or(false);
        // The page already says whether reading is on; only a load that
        // fails later has more to say.
        send(Msg::ReaderInstalled(found));
    }
}

/// Stages, verifies and installs the reader bundle offered in `src_dir`
/// (null or empty when none was offered) into `dst_dir`.
/// Core owns the staging, verification and swap, so a partial or corrupt
/// import keeps the last working bundle installed. Returns 0 installed,
/// 1 no import offered, 2 refused, 3 failed, -1 no reader in this build.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_provisionReader(
    mut env: jni::JNIEnv,
    _: jni::objects::JClass,
    src_dir: jni::objects::JString,
    dst_dir: jni::objects::JString,
) -> c_int {
    let src = jstring_opt(&mut env, src_dir);
    let dst = jstring_opt(&mut env, dst_dir);
    #[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
    {
        use app::reader_onnx::{install_bundle, InstallError, InstallOutcome};
        let Some(dst) = dst else {
            return 3;
        };
        match install_bundle(src.as_deref().map(Path::new), Path::new(&dst)) {
            Ok(InstallOutcome::Installed) => 0,
            Ok(InstallOutcome::NoSource) => 1,
            Err(InstallError::Refused(_)) => 2,
            Err(_) => 3,
        }
    }
    #[cfg(not(all(feature = "onnx-reader", not(feature = "reader-fixture"))))]
    {
        let _ = (src, dst);
        -1
    }
}

/// Synchronously disables the reader worker and waits for it to drop its
/// loaded ONNX session before Java unlinks bundle files on disk.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_dropReader(
    _: *mut c_void,
    _: *mut c_void,
) {
    if let Some(reader) = READER.get() {
        reader.disable_and_wait(Duration::from_secs(2));
    }
}

/// Download progress from the Java reader thread.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_readerProgress(
    _: *mut c_void,
    _: *mut c_void,
    percent: c_int,
) {
    send(Msg::ReaderProgress(percent.clamp(0, 100) as u8));
}

/// How the Java reader download ended; core owns the resulting state.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_readerDownloadDone(
    mut env: jni::JNIEnv,
    _: *mut c_void,
    code: c_int,
    message: jni::objects::JString,
) {
    let message = env
        .get_string(&message)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    if env.exception_check().unwrap_or(false) {
        clear_pending_exception(&env);
    }
    send(Msg::ReaderDownloadDone(code.clamp(0, 2) as u8, message));
}

/// Turns the reader worker on or off from a Java thread (Settings
/// disable and delete). Off releases the loaded session on the worker.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_setReaderEnabled(
    _: *mut c_void,
    _: *mut c_void,
    on: u8,
) {
    if let Some(reader) = READER.get() {
        reader.set_enabled(on != 0);
    }
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_back(
    _: *mut c_void,
    _: *mut c_void,
) -> u8 {
    let (tx, rx) = sync_channel(1);
    send(Msg::Back(tx));
    rx.recv_timeout(Duration::from_secs(1)).unwrap_or(false) as u8
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_escape(
    _: *mut c_void,
    _: *mut c_void,
) -> u8 {
    let (tx, rx) = sync_channel(1);
    send(Msg::Escape(tx));
    rx.recv_timeout(Duration::from_secs(1)).unwrap_or(false) as u8
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_night(
    _: *mut c_void,
    _: *mut c_void,
    on: u8,
) {
    send(Msg::Night(on != 0));
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_worksheet(_: *mut c_void, _: *mut c_void) {
    send(Msg::Worksheet);
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_show(_: *mut c_void, _: *mut c_void) {
    send(Msg::Show);
}

/// Going out of view: waits until everything is on disk.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_save(_: *mut c_void, _: *mut c_void) {
    let (tx, rx) = sync_channel(1);
    send(Msg::Save(tx));
    let _ = rx.recv_timeout(Duration::from_secs(2));
}

#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_key(
    _: *mut c_void,
    _: *mut c_void,
    c: c_int,
) {
    if let Some(c) = char::from_u32(c as u32) {
        send(Msg::Key(c));
    }
}

/// A validated restore owns the fixed staging directory until core returns.
/// No timeout: only a file worker waits, and releasing it earlier would let
/// another operation replace staging while the queued restore still needs it.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_restored(
    _: *mut c_void,
    _: *mut c_void,
) -> u8 {
    let (tx, rx) = sync_channel(1);
    send(Msg::Restore(tx));
    rx.recv().unwrap_or(false) as u8
}

/// Something Java was asked for is ready, or failed.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_done(
    _: *mut c_void,
    _: *mut c_void,
    what: c_int,
    id: i64,
    count: c_int,
) {
    send(Msg::Done {
        what,
        id: id as u64,
        count: count as u64,
    });
}

/// A worksheet import finished. `total` is the source's page count, or -1 if
/// it could not be opened at all.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_donePages(
    _: *mut c_void,
    _: *mut c_void,
    what: c_int,
    id: i64,
    count: c_int,
    total: c_int,
) {
    // The source bytes Java copied over, read once and removed: core
    // extracts the proven text layer from them here, on the import thread
    // that called in, so a large PDF never stalls the render thread.
    // Missing or unreadable means the pages import as pictures only, like
    // a scan.
    let layers = if what as i64 == PDF {
        let text_path = dir().join(format!("pdftext-{id}.bin"));
        let layers = std::fs::read(&text_path)
            .map(|b| app::pdftext::extract(&b))
            .unwrap_or_default();
        let _ = std::fs::remove_file(&text_path);
        layers
    } else {
        Vec::new()
    };
    send(Msg::DonePages {
        what,
        id: id as u64,
        count: count as u64,
        total: total as i64,
        layers,
    });
}

/// The picker was dismissed without a file.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_cancelled(
    _: *mut c_void,
    _: *mut c_void,
    what: c_int,
    id: i64,
) {
    send(Msg::Cancelled {
        what,
        id: id as u64,
    });
}

/// An online explainer reply is ready.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_explained(
    _: *mut c_void,
    _: *mut c_void,
    id: i64,
) {
    send(Msg::Explained(id as u64));
}

/// Waits for the app to want something, writing `[what, full_64bit_id]` into
/// `out` so 64-bit IDs are never truncated to 56 bits.
#[no_mangle]
pub extern "system" fn Java_com_tverma101_smartnotes_Pad_nextAsk(
    env: jni::JNIEnv,
    _: jni::objects::JClass,
    out: jni::objects::JLongArray,
) -> jni::sys::jboolean {
    let (what, id) = {
        let mut asks = ASKED
            .wait_while(ASKS.lock().unwrap(), |a| a.is_empty())
            .unwrap();
        asks.remove(0)
    };
    let pair = [what, id as i64];
    let ok = env.set_long_array_region(&out, 0, &pair).is_ok();
    clear_pending_exception(&env);
    ok as jni::sys::jboolean
}
