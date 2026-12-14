//! Android's reader transport.
//!
//! A normal build has no reader: `Reader::new` returns `None`, no thread is
//! started, and every handwritten line stays grey. The `reader-fixture`
//! feature is a test-only deterministic worker over generated ink; it never
//! ships in the ordinary APK. A worker returns core's checked outcome for
//! its transcripts; it decides no verdict of its own.

use app::reader::{Batch, BatchSink, Outcome, TextFormat};
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use app::reader::Read;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::SyncSender;
use std::sync::Arc;

#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use app::reader::outcome_from_batch_cached;
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use std::sync::mpsc::sync_channel;
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use std::thread;

/// A worker handle. `send` is non-blocking and accepts one batch at a time.
/// `cancel` marks the in-flight batch stale whenever newer ink is handed
/// over; the worker polls it between decode steps. `enabled` is the
/// writer's handwriting-reading switch: off releases the session and
/// answers every batch unsure until it is back on.
#[derive(Clone)]
pub(crate) struct Reader {
    jobs: SyncSender<Batch>,
    format: TextFormat,
    cancel: Arc<AtomicBool>,
    enabled: Arc<AtomicBool>,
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
        self.cancel.store(true, Ordering::Relaxed);
        self.jobs.try_send(batch).is_ok()
    }
}

impl Reader {
    /// Turns reading on or off. Off marks any in-flight batch stale and
    /// wakes the worker with an empty control batch so it drops its
    /// session straight away instead of holding the model in memory.
    /// The `allow` is for host test binaries, where only the worker
    /// side of the switch is compiled (lib.rs calls this on Android).
    #[allow(dead_code)]
    pub(crate) fn set_enabled(&self, on: bool) {
        self.enabled.store(on, Ordering::Relaxed);
        if !on {
            self.cancel.store(true, Ordering::Relaxed);
        }
        let _ = self.jobs.try_send(Batch { id: u64::MAX, lines: Vec::new(), premise: None, scaffold: None });
    }

    #[cfg(feature = "reader-fixture")]
    pub(crate) fn new(reply: impl Fn(u64, Outcome) + Send + 'static, _note: impl Fn(String) + Send + 'static) -> Option<Self> {
        let (jobs, requests) = sync_channel(1);
        let enabled = Arc::new(AtomicBool::new(true));
        let worker_enabled = enabled.clone();
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run(templates(), requests, reply, worker_enabled))
            .ok()?;
        Some(Reader { jobs, format: TextFormat::Exact, cancel: Arc::new(AtomicBool::new(false)), enabled })
    }

    #[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
    pub(crate) fn new(reply: impl Fn(u64, Outcome) + Send + 'static, note: impl Fn(String) + Send + 'static) -> Option<Self> {
        let (jobs, requests) = sync_channel(1);
        let cancel = Arc::new(AtomicBool::new(false));
        let enabled = Arc::new(AtomicBool::new(true));
        let worker_cancel = cancel.clone();
        let worker_enabled = enabled.clone();
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run_onnx(requests, reply, note, worker_cancel, worker_enabled))
            .ok()?;
        Some(Reader { jobs, format: TextFormat::Latex, cancel, enabled })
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
fn run_onnx(jobs: std::sync::mpsc::Receiver<Batch>, reply: impl Fn(u64, Outcome) + Send + 'static, note: impl Fn(String) + Send + 'static, cancel: Arc<AtomicBool>, enabled: Arc<AtomicBool>) {
    let mut reader: Option<app::reader_onnx::OnnxReader<smartnotes_onnx_reader::Session>> = None;
    let mut retry = app::reader::LoadRetry::new();
    let mut cache = app::check::CheckCache::new();
    let mut last_key: Option<(std::ffi::OsString, Option<std::ffi::OsString>)> = None;
    while let Ok(batch) = jobs.recv() {
        // The empty control batch only carries the enabled switch: off
        // drops the session here, on makes the next load immediate.
        if batch.id == u64::MAX {
            if enabled.load(Ordering::Relaxed) {
                retry.reset();
            } else {
                reader = None;
            }
            continue;
        }
        cancel.store(false, Ordering::Relaxed);
        if !enabled.load(Ordering::Relaxed) {
            reader = None;
        }
        if reader.is_none() && enabled.load(Ordering::Relaxed) {
            if let Some(dir) = std::env::var_os("SMARTNOTES_READER_DIR") {
                let lib = std::env::var_os("SMARTNOTES_READER_LIB");
                let key = (dir.clone(), lib.clone());
                if last_key.as_ref() != Some(&key) {
                    retry.reset();
                    last_key = Some(key);
                }
                if retry.due(std::time::Instant::now()) {
                    let started = std::time::Instant::now();
                    match smartnotes_onnx_reader::open_reader(std::path::Path::new(&dir), lib.as_deref().map(std::path::Path::new)) {
                        Ok(mut r) => {
                            retry.succeeded();
                            r.set_cancel(cancel.clone());
                            log_line(&format!("bundle {} loaded in {} ms", &r.bundle.digest[..16], started.elapsed().as_millis()));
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
        let reads: Vec<Read> = batch
            .lines
            .iter()
            .map(|line| {
                if cancel.load(Ordering::Relaxed) {
                    return Read::unsure();
                }
                match (line, &mut reader) {
                    (Some(input), Some(reader)) => {
                        let started = std::time::Instant::now();
                        let d = reader.read_detailed(input);
                        log_line(&format!("text={:?} min_p={:?} calibrated={:?} why={:?} ms={}", d.text, d.min_prob, d.calibrated, d.why, started.elapsed().as_millis()));
                        d.read()
                    }
                    _ => Read::unsure(),
                }
            })
            .collect();
        // Checking runs here, on the worker; the render thread only
        // applies the outcome.
        let outcome = outcome_from_batch_cached(&batch, &reads, TextFormat::Latex, &mut cache);
        log_line(&format!("reply batch {} texts={:?} states={:?}", batch.id, outcome.texts, outcome.states));
        reply(batch.id, outcome);
    }
}

/// One predetermined fixture line: the raster the generated ink builds
/// and the transcript it must read as.
#[cfg(feature = "reader-fixture")]
struct Template {
    pixels: Vec<u8>,
    read: Read,
    /// Mapped-stroke bounds, for lane logs comparing replayed ink to the
    /// template it should match.
    bounds: String,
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
    for (i, template) in templates.iter().enumerate() {
        let iou = ink_iou(&input.pixels, &template.pixels);
        if iou > best_iou {
            second = best_iou;
            best_iou = iou;
            best = i;
        } else if iou > second {
            second = iou;
        }
    }
    if best_iou >= TEMPLATE_MIN_IOU && best_iou - second >= TEMPLATE_MARGIN {
        log_line(&format!("fixture match fp={:x} iou={:.3} text={:?} input[{}] template[{}]", input.fingerprint, best_iou, templates[best].read.text, stroke_bounds(&input.strokes), templates[best].bounds));
        templates[best].read.clone()
    } else {
        log_line(&format!("fixture no-match fp={:x} best_iou={:.3} second={:.3} input[{}] best_template[{}]", input.fingerprint, best_iou, second, stroke_bounds(&input.strokes), templates[best].bounds));
        Read::unsure()
    }
}

#[cfg(feature = "reader-fixture")]
fn run(
    templates: Vec<Template>,
    jobs: std::sync::mpsc::Receiver<Batch>,
    reply: impl Fn(u64, Outcome) + Send + 'static,
    enabled: Arc<AtomicBool>,
) {
    let mut cache = app::check::CheckCache::new();
    while let Ok(batch) = jobs.recv() {
        if batch.id == u64::MAX {
            continue;
        }
        let on = enabled.load(Ordering::Relaxed);
        let reads: Vec<Read> = batch
            .lines
            .iter()
            .map(|line| match line {
                Some(input) if on => template_read(&templates, input),
                _ => Read::unsure(),
            })
            .collect();
        // Checking runs here, on the worker; the render thread only
        // applies the outcome.
        let outcome = outcome_from_batch_cached(&batch, &reads, TextFormat::Exact, &mut cache);
        log_line(&format!("reply batch {} texts={:?} states={:?}", batch.id, outcome.texts, outcome.states));
        // The fixture pauses before replying, as a slow real reader would,
        // so lane runs can edit, navigate away or supersede the batch while
        // it is in flight and watch the outcome land (or be dropped). The
        // delay is the fixture's own; transport timing is in the logs.
        std::thread::sleep(std::time::Duration::from_millis(3000));
        reply(batch.id, outcome);
    }
}

/// The exact generated ink the fixture may read. Each line is built with the
/// same deterministic pen as the desktop smoke test; the fixture matcher
/// compares rasters against these lines, so arbitrary or substantially
/// altered ink is never guessed.
#[cfg(feature = "reader-fixture")]
pub(crate) fn fixture_note() -> app::model::Note {
    use app::draw::rect;
    use app::hand::write;
    use app::model::{Item, Nib, Question};
    use app::theme::INK;

    let mut note = app::model::Note::blank(9, "reader", INK);
    note.questions.push(Question { frame: rect(20.0, 20.0, 500.0, 420.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
    let expected = ["2x+6=14", "2x=8", "x=4"];
    for (row, text) in expected.iter().enumerate() {
        let y = 100.0 + row as f32 * 100.0;
        for (_, strokes) in write(text, 40.0, y, 48.0, 7 + row as u32) {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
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

    let note = fixture_note();
    let strokes: Vec<&app::model::Item> = note.in_question(0).collect();
    let texts = ["2x+6=14", "2x=8", "x=4"];
    group(&strokes)
        .iter()
        .zip(texts.iter())
        .map(|(line, text)| {
            let input = build(&strokes, line).expect("fixture line input");
            Template { pixels: input.pixels, read: Read::sure(*text), bounds: stroke_bounds(&input.strokes) }
        })
        .collect()
}
