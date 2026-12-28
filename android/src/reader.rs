//! Android's reader transport.
//!
//! A normal build has no reader: `Reader::new` returns `None`, no thread is
//! started, and every handwritten line stays grey. The `reader-fixture`
//! feature is a test-only deterministic worker over generated ink; it never
//! ships in the ordinary APK. A worker returns core's checked outcome for
//! its transcripts; it decides no verdict of its own.

use app::reader::{Batch, BatchSink, Outcome, TextFormat};
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use app::reader::{outcome_from_batch_cached, Read};
#[cfg(feature = "onnx-reader")]
use app::reader::{transcript, LineReadCache};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use std::thread;

#[derive(Default)]
struct Shared {
    enabled: bool,
    pending: Option<Batch>,
    /// Highest batch id marked stale via `cancel()` or `set_enabled(false)`.
    cancelled_through: u64,
    /// Most recent batch id accepted by `send()`.
    last_sent: u64,
    /// Set whenever `set_enabled(true)` is called so load backoff resets immediately.
    reset_retry: bool,
    /// True while the worker currently holds an open ONNX session or is executing a batch.
    session_loaded: bool,
    busy: bool,
    stopped: bool,
}

/// A worker handle. `send` is non-blocking and stores the next batch under a
/// mutex/condvar separate from the `enabled` control state, so `set_enabled`
/// never contends with the batch slot or fails `send` with `Full`. `cancel`
/// marks any in-flight batch stale; the worker polls it between decode steps.
#[derive(Clone)]
pub(crate) struct Reader {
    shared: Arc<(Mutex<Shared>, Condvar)>,
    format: TextFormat,
    cancel: Arc<AtomicBool>,
}

impl BatchSink for Reader {
    fn format(&self) -> TextFormat {
        self.format
    }

    fn send(&self, batch: Batch) -> bool {
        #[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
        {
            let fps: Vec<String> = batch
                .lines
                .iter()
                .map(|line| match line {
                    Some(input) => format!("{:x}", input.fingerprint),
                    None => "-".to_string(),
                })
                .collect();
            log_line(&format!("submit batch {} lines={} fps={}", batch.id, batch.lines.len(), fps.join(",")));
        }
        let (lock, cv) = &*self.shared;
        let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
        if s.stopped {
            return false;
        }
        s.last_sent = batch.id;
        s.pending = Some(batch);
        cv.notify_one();
        true
    }

    fn cancel(&self) {
        let (lock, cv) = &*self.shared;
        let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
        s.cancelled_through = s.last_sent;
        self.cancel.store(true, Ordering::Release);
        cv.notify_one();
    }
}

impl Reader {
    /// Turns reading on or off. Off marks any in-flight batch stale and
    /// wakes the worker directly via the condvar so it drops its session
    /// without ever touching or blocking the batch queue.
    #[allow(dead_code)]
    pub(crate) fn set_enabled(&self, on: bool) {
        let (lock, cv) = &*self.shared;
        let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
        s.enabled = on;
        if on {
            s.reset_retry = true;
        } else {
            s.cancelled_through = s.last_sent;
            self.cancel.store(true, Ordering::Release);
        }
        cv.notify_all();
    }

    /// Disables the reader, cancels any in-flight batch, and waits (up to
    /// `timeout`) for the worker to drop its ONNX session and exit any active
    /// file-open before the caller deletes bundle files on disk.
    #[allow(dead_code)]
    pub(crate) fn disable_and_wait(&self, timeout: std::time::Duration) {
        let (lock, cv) = &*self.shared;
        let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
        s.enabled = false;
        s.pending = None;
        s.cancelled_through = s.last_sent;
        self.cancel.store(true, Ordering::Release);
        cv.notify_all();
        let _ = cv.wait_timeout_while(s, timeout, |s| !s.stopped && (s.session_loaded || s.busy));
    }

    #[cfg(feature = "reader-fixture")]
    pub(crate) fn new(reply: impl Fn(u64, Outcome) + Send + 'static, _note: impl Fn(String) + Send + 'static) -> Option<Self> {
        let shared = Arc::new((
            Mutex::new(Shared { enabled: true, ..Default::default() }),
            Condvar::new(),
        ));
        let cancel = Arc::new(AtomicBool::new(false));
        let worker_shared = shared.clone();
        let worker_cancel = cancel.clone();
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run(templates(), worker_shared, reply, worker_cancel))
            .ok()?;
        Some(Reader { shared, format: TextFormat::Exact, cancel })
    }

    #[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
    pub(crate) fn new(reply: impl Fn(u64, Outcome) + Send + 'static, note: impl Fn(String) + Send + 'static) -> Option<Self> {
        let shared = Arc::new((
            Mutex::new(Shared { enabled: true, ..Default::default() }),
            Condvar::new(),
        ));
        let cancel = Arc::new(AtomicBool::new(false));
        let worker_shared = shared.clone();
        let worker_cancel = cancel.clone();
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run_onnx(worker_shared, reply, note, worker_cancel))
            .ok()?;
        Some(Reader { shared, format: TextFormat::Latex, cancel })
    }

    #[cfg(not(any(feature = "reader-fixture", feature = "onnx-reader")))]
    pub(crate) fn new(_: impl Fn(u64, Outcome) + Send + 'static, _: impl Fn(String) + Send + 'static) -> Option<Self> {
        None
    }
}

/// App stderr never reaches logcat, so reader timing goes through liblog.
/// These lines carry what the reader read, so only a test build writes them.
#[cfg(all(any(feature = "reader-fixture", feature = "onnx-reader"), target_os = "android"))]
fn log_line(message: &str) {
    if !crate::chatty() {
        return;
    }
    let mut msg = message.as_bytes().to_vec();
    msg.push(0);
    unsafe {
        __android_log_write(4, c"SmartNotesReader".as_ptr(), msg.as_ptr().cast());
    }
}

/// Host builds of the fixture test have no liblog; the calls stay so the
/// same worker code runs on device and host.
#[cfg(all(any(feature = "reader-fixture", feature = "onnx-reader"), not(target_os = "android")))]
fn log_line(message: &str) {
    eprintln!("[reader] {message}");
}

#[cfg(all(any(feature = "reader-fixture", feature = "onnx-reader"), target_os = "android"))]
#[link(name = "log")]
extern "C" {
    fn __android_log_write(prio: i32, tag: *const std::ffi::c_char, text: *const std::ffi::c_char) -> i32;
}

/// The worker owns the session for the life of the process and creates it
/// lazily on the first batch, so app startup never waits for the bundle.
/// Paths arrive in SMARTNOTES_READER_DIR / SMARTNOTES_READER_LIB, set by
/// the Java provisioning thread once its bundle copy finishes. A batch that
/// arrives before that answers unsure. A failed load retries on later
/// batches with bounded backoff (core `LoadRetry`), immediately when the
/// provisioned paths change, so one transient failure cannot disable the
/// reader for the life of the process. Attempts happen only when a batch
/// arrives, so retrying never keeps the app awake.
#[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
fn current_reader_paths() -> (Option<std::path::PathBuf>, Option<std::path::PathBuf>) {
    #[cfg(target_os = "android")]
    {
        crate::reader_paths()
    }
    #[cfg(not(target_os = "android"))]
    {
        (
            std::env::var_os("SMARTNOTES_READER_DIR").map(std::path::PathBuf::from),
            std::env::var_os("SMARTNOTES_READER_LIB").map(std::path::PathBuf::from),
        )
    }
}

#[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
fn run_onnx(
    shared: Arc<(Mutex<Shared>, Condvar)>,
    reply: impl Fn(u64, Outcome) + Send + 'static,
    note: impl Fn(String) + Send + 'static,
    cancel: Arc<AtomicBool>,
) {
    let mut reader: Option<app::reader_onnx::OnnxReader<smartnotes_onnx_reader::Session>> = None;
    let mut retry = app::reader::LoadRetry::new();
    let mut cache = app::check::CheckCache::new();
    let mut line_cache = LineReadCache::new();
    let mut last_key: Option<(std::path::PathBuf, Option<std::path::PathBuf>)> = None;
    let (lock, cv) = &*shared;
    loop {
        let (mut batch, enabled, pre_cancelled) = {
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            loop {
                if s.stopped {
                    drop(reader);
                    s.session_loaded = false;
                    s.busy = false;
                    cv.notify_all();
                    return;
                }
                if s.reset_retry {
                    s.reset_retry = false;
                    retry.reset();
                }
                if !s.enabled && reader.is_some() {
                    reader = None;
                    line_cache.clear();
                    s.session_loaded = false;
                    cv.notify_all();
                }
                if let Some(batch) = s.pending.take() {
                    let pre_cancelled = !s.enabled || batch.id <= s.cancelled_through;
                    cancel.store(pre_cancelled, Ordering::Release);
                    s.busy = true;
                    break (batch, s.enabled, pre_cancelled);
                }
                s = cv.wait(s).unwrap_or_else(|e| e.into_inner());
            }
        };
        let batch_id = batch.id;
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if !enabled {
                reader = None;
                line_cache.clear();
            }
            if pre_cancelled {
                let unsure = vec![Read::unsure(); batch.lines.len()];
                return outcome_from_batch_cached(&batch, &unsure, TextFormat::Latex, &mut cache);
            }
            if reader.is_none() && enabled {
                let (dir, lib) = current_reader_paths();
                if let Some(dir) = dir {
                    let key = (dir.clone(), lib.clone());
                    if last_key.as_ref() != Some(&key) {
                        retry.reset();
                        last_key = Some(key);
                    }
                    if retry.due(std::time::Instant::now()) {
                        let started = std::time::Instant::now();
                        match smartnotes_onnx_reader::open_reader(&dir, lib.as_deref()) {
                            Ok(mut r) => {
                                retry.succeeded();
                                r.set_cancel(cancel.clone());
                                line_cache.set_key(&r.bundle.digest);
                                log_line(&format!(
                                    "bundle {} loaded in {} ms",
                                    &r.bundle.digest[..16],
                                    started.elapsed().as_millis()
                                ));
                                // Clears what an earlier failed load said.
                                note(String::new());
                                reader = Some(r);
                            }
                            Err(e) => {
                                retry.failed(std::time::Instant::now());
                                log_line(&format!("bundle load failed in {} ms: {e}", started.elapsed().as_millis()));
                                note(format!("The reader couldn't start, so written lines stay grey: {e}"));
                            }
                        }
                    }
                }
            }
            let read_all_lines = batch.scaffold.is_some() || batch.freeform;
            let mut reads = vec![Read::unsure(); batch.lines.len()];
            for (idx, line) in batch.lines.iter().enumerate() {
                if cancel.load(Ordering::Acquire) {
                    break;
                }
                if !batch.needs_read(idx) {
                    continue;
                }
                let Some(input) = line else {
                    if !read_all_lines {
                        break;
                    }
                    continue;
                };
                let read = if let Some(cached) = line_cache.get(input.fingerprint) {
                    cached.clone()
                } else if let Some(active) = &mut reader {
                    let started = std::time::Instant::now();
                    let d = active.read_detailed(input);
                    log_line(&format!(
                        "text={:?} min_p={:?} calibrated={:?} why={:?} ms={}",
                        d.text,
                        d.min_prob,
                        d.calibrated,
                        d.why,
                        started.elapsed().as_millis()
                    ));
                    let read = d.read();
                    if !matches!(
                        d.why,
                        Some(app::reader_onnx::Why::Cancelled | app::reader_onnx::Why::Session)
                    ) && !cancel.load(Ordering::Acquire)
                    {
                        line_cache.insert(input.fingerprint, read.clone());
                    }
                    read
                } else {
                    Read::unsure()
                };
                let stop_here = !read_all_lines && transcript(&read, TextFormat::Latex).is_none();
                reads[idx] = read;
                if stop_here {
                    break;
                }
            }
            // Checking runs here, on the worker; the render thread only
            // applies the outcome.
            outcome_from_batch_cached(&batch, &reads, TextFormat::Latex, &mut cache)
        }));
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(_) => {
                log_line(&format!("worker panic on batch {batch_id}; recovering unsure"));
                reader = None;
                line_cache.clear();
                cache = app::check::CheckCache::new();
                // What was typed may be what the checker tripped on.
                batch.stated.clear();
                let unsure = vec![Read::unsure(); batch.lines.len()];
                outcome_from_batch_cached(&batch, &unsure, TextFormat::Latex, &mut cache)
            }
        };
        {
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            if !s.enabled && reader.is_some() {
                reader = None;
                line_cache.clear();
            }
            s.session_loaded = reader.is_some();
            s.busy = false;
            cv.notify_all();
        }
        log_line(&format!("reply batch {} texts={:?} states={:?}", batch_id, outcome.texts, outcome.states));
        reply(batch_id, outcome);
    }
}

/// One predetermined fixture line: the rasters the generated ink builds
/// (raw and default-neatened, since pen replay through `App` neatens on lift)
/// and the transcript it must read as.
#[cfg(feature = "reader-fixture")]
struct Template {
    /// `(pixels, stroke_bounds)` variants for this exact generated line.
    variants: Vec<(Vec<u8>, String)>,
    read: Read,
}

#[cfg(feature = "reader-fixture")]
fn stroke_bounds(strokes: &[app::line_input::Stroke]) -> String {
    let pts: Vec<(f32, f32)> = strokes
        .iter()
        .flat_map(|s| s.points.iter().map(|p| (p[0], p[1])))
        .collect();
    if pts.is_empty() {
        return "empty".to_string();
    }
    let (mut x0, mut y0) = (f32::MAX, f32::MAX);
    let (mut x1, mut y1) = (f32::MIN, f32::MIN);
    for (x, y) in &pts {
        x0 = x0.min(*x);
        y0 = y0.min(*y);
        x1 = x1.max(*x);
        y1 = y1.max(*y);
    }
    format!("strokes={} pts={} x={x0:.1}..{x1:.1} y={y0:.1}..{y1:.1}", strokes.len(), pts.len())
}

/// Ink overlap between two 512x256 rasters: ink pixels are the zeros in
/// `line_input`'s black-on-white bitmap.
#[cfg(feature = "reader-fixture")]
fn ink_iou(a: &[u8], b: &[u8]) -> f64 {
    let (mut both, mut either) = (0u64, 0u64);
    for (x, y) in a.iter().zip(b.iter()) {
        let (x, y) = (*x == 0, *y == 0);
        if x && y {
            both += 1;
        }
        if x || y {
            either += 1;
        }
    }
    if either == 0 { 0.0 } else { both as f64 / either as f64 }
}

/// The lowest ink overlap at which pen-replayed fixture ink still counts
/// as the template line. Replay through the device (display pixels to
/// density-scaled screen points to page points, sampled by the pen
/// injector) cannot reproduce the template's exact quantized fingerprint,
/// so this test-only matcher compares the normalized raster instead. A
/// line must clear this overlap and lead every other template by
/// [`TEMPLATE_MARGIN`], or it stays unsure: arbitrary ink is never guessed.
#[cfg(feature = "reader-fixture")]
const TEMPLATE_MIN_IOU: f64 = 0.75;
#[cfg(feature = "reader-fixture")]
const TEMPLATE_MARGIN: f64 = 0.05;

#[cfg(feature = "reader-fixture")]
fn template_read(templates: &[Template], input: &app::line_input::Input) -> Read {
    let (mut best, mut second) = (0usize, 0.0f64);
    let mut best_iou = 0.0f64;
    let mut best_bounds = "";
    for (i, template) in templates.iter().enumerate() {
        let mut iou = 0.0f64;
        let mut bounds = "";
        for (pixels, b) in &template.variants {
            let v = ink_iou(&input.pixels, pixels);
            if v >= iou {
                iou = v;
                bounds = b.as_str();
            }
        }
        if iou > best_iou {
            second = best_iou;
            best_iou = iou;
            best = i;
            best_bounds = bounds;
        } else if iou > second {
            second = iou;
        }
    }
    if best_iou >= TEMPLATE_MIN_IOU && best_iou - second >= TEMPLATE_MARGIN {
        log_line(&format!("fixture match fp={:x} iou={:.3} text={:?} input[{}] template[{}]", input.fingerprint, best_iou, templates[best].read.text, stroke_bounds(&input.strokes), best_bounds));
        templates[best].read.clone()
    } else {
        log_line(&format!("fixture no-match fp={:x} best_iou={:.3} second={:.3} input[{}] best_template[{}]", input.fingerprint, best_iou, second, stroke_bounds(&input.strokes), best_bounds));
        Read::unsure()
    }
}

#[cfg(feature = "reader-fixture")]
fn run(
    templates: Vec<Template>,
    shared: Arc<(Mutex<Shared>, Condvar)>,
    reply: impl Fn(u64, Outcome) + Send + 'static,
    cancel: Arc<AtomicBool>,
) {
    let mut cache = app::check::CheckCache::new();
    let (lock, cv) = &*shared;
    loop {
        let (mut batch, on, pre_cancelled) = {
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            loop {
                if s.stopped {
                    return;
                }
                if let Some(batch) = s.pending.take() {
                    let pre_cancelled = !s.enabled || batch.id <= s.cancelled_through;
                    cancel.store(pre_cancelled, Ordering::Release);
                    break (batch, s.enabled, pre_cancelled);
                }
                s = cv.wait(s).unwrap_or_else(|e| e.into_inner());
            }
        };
        let batch_id = batch.id;
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let reads: Vec<Read> = if pre_cancelled || !on {
                vec![Read::unsure(); batch.lines.len()]
            } else {
                batch
                    .lines
                    .iter()
                    .map(|line| match line {
                        Some(input) => template_read(&templates, input),
                        _ => Read::unsure(),
                    })
                    .collect()
            };
            // Checking runs here, on the worker; the render thread only
            // applies the outcome.
            outcome_from_batch_cached(&batch, &reads, TextFormat::Exact, &mut cache)
        }))
        .unwrap_or_else(|_| {
            cache = app::check::CheckCache::new();
            // What was typed may be what the checker tripped on.
            batch.stated.clear();
            let unsure = vec![Read::unsure(); batch.lines.len()];
            outcome_from_batch_cached(&batch, &unsure, TextFormat::Exact, &mut cache)
        });
        log_line(&format!("reply batch {} texts={:?} states={:?}", batch_id, outcome.texts, outcome.states));
        // The fixture pauses before replying, as a slow real reader would,
        // so test runs can edit, navigate away or supersede the batch while
        // it is in flight and watch the outcome land (or be dropped). The
        // delay is the fixture's own; transport timing is in the logs.
        std::thread::sleep(std::time::Duration::from_millis(3000));
        reply(batch_id, outcome);
    }
}

/// The exact generated ink the fixture may read. Each line is built with the
/// same deterministic pen as the desktop smoke test; the fixture matcher
/// compares rasters against these lines, so arbitrary or substantially
/// altered ink is never guessed.
#[cfg(feature = "reader-fixture")]
pub(crate) fn fixture_note() -> app::model::Note {
    fixture_note_neatened(0)
}

#[cfg(feature = "reader-fixture")]
fn fixture_note_neatened(level: u8) -> app::model::Note {
    use app::draw::rect;
    use app::hand::write;
    use app::model::{Item, Nib, Question};
    use app::theme::INK;

    let mut note = app::model::Note::blank(9, "reader", INK);
    note.questions.push(Question { frame: rect(20.0, 20.0, 500.0, 420.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
    let expected = ["2x+6=14", "2x=8", "x=4"];
    for (row, text) in expected.iter().enumerate() {
        let y = 100.0 + row as f32 * 100.0;
        for (_, strokes) in write(text, 40.0, y, 48.0, 7 + row as u32) {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let points = app::neaten::neaten(&points, level);
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                note.items_mut().push(item);
            }
        }
    }
    note
}

#[cfg(feature = "reader-fixture")]
fn templates() -> Vec<Template> {
    use app::line_input::build;
    use app::lines::group;

    let texts = ["2x+6=14", "2x=8", "x=4"];
    let raw = fixture_note_neatened(0);
    let neat = fixture_note_neatened(app::neaten::DEFAULT);
    let raw_strokes: Vec<&app::model::Item> = raw.in_question(0).collect();
    let neat_strokes: Vec<&app::model::Item> = neat.in_question(0).collect();
    let raw_groups = group(&raw_strokes);
    let neat_groups = group(&neat_strokes);
    texts
        .iter()
        .enumerate()
        .map(|(i, text)| {
            let a = build(&raw_strokes, &raw_groups[i]).expect("fixture line input");
            let b = build(&neat_strokes, &neat_groups[i]).expect("neatened fixture line input");
            let variants = vec![
                (a.pixels, stroke_bounds(&a.strokes)),
                (b.pixels, stroke_bounds(&b.strokes)),
            ];
            Template { variants, read: Read::sure(*text) }
        })
        .collect()
}
