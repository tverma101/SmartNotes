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
use app::reader::outcome_with_premise_cached;
#[cfg(feature = "reader-fixture")]
use app::reader::{Fixture, LineReader};
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use app::reader::outcome_from_reads_cached;
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use std::sync::mpsc::sync_channel;
#[cfg(any(feature = "reader-fixture", feature = "onnx-reader"))]
use std::thread;

/// A worker handle. `send` is non-blocking and accepts one batch at a time.
/// `cancel` marks the in-flight batch stale whenever newer ink is handed
/// over; the worker polls it between decode steps.
pub(crate) struct Reader {
    jobs: SyncSender<Batch>,
    format: TextFormat,
    cancel: Arc<AtomicBool>,
}

impl BatchSink for Reader {
    fn format(&self) -> TextFormat {
        self.format
    }

    fn send(&self, batch: Batch) -> bool {
        self.cancel.store(true, Ordering::Relaxed);
        self.jobs.try_send(batch).is_ok()
    }
}

impl Reader {
    #[cfg(feature = "reader-fixture")]
    pub(crate) fn new(reply: impl Fn(u64, Outcome) + Send + 'static, _note: impl Fn(String) + Send + 'static) -> Option<Self> {
        let (jobs, requests) = sync_channel(1);
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run(fixture(), requests, reply))
            .ok()?;
        Some(Reader { jobs, format: TextFormat::Exact, cancel: Arc::new(AtomicBool::new(false)) })
    }

    #[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
    pub(crate) fn new(reply: impl Fn(u64, Outcome) + Send + 'static, note: impl Fn(String) + Send + 'static) -> Option<Self> {
        let (jobs, requests) = sync_channel(1);
        let cancel = Arc::new(AtomicBool::new(false));
        let worker_cancel = cancel.clone();
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run_onnx(requests, reply, note, worker_cancel))
            .ok()?;
        Some(Reader { jobs, format: TextFormat::Latex, cancel })
    }

    #[cfg(not(any(feature = "reader-fixture", feature = "onnx-reader")))]
    pub(crate) fn new(_: impl Fn(u64, Outcome) + Send + 'static, _: impl Fn(String) + Send + 'static) -> Option<Self> {
        None
    }
}

/// App stderr never reaches logcat, so reader timing goes through liblog.
#[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
fn log_line(message: &str) {
    let mut msg = message.as_bytes().to_vec();
    msg.push(0);
    unsafe {
        __android_log_write(4, c"SmartNotesReader".as_ptr(), msg.as_ptr().cast());
    }
}

#[cfg(all(feature = "onnx-reader", not(feature = "reader-fixture")))]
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
fn run_onnx(jobs: std::sync::mpsc::Receiver<Batch>, reply: impl Fn(u64, Outcome) + Send + 'static, note: impl Fn(String) + Send + 'static, cancel: Arc<AtomicBool>) {
    let mut reader: Option<app::reader_onnx::OnnxReader<smartnotes_onnx_reader::Session>> = None;
    let mut retry = app::reader::LoadRetry::new();
    let mut cache = app::check::CheckCache::new();
    let mut last_key: Option<(std::ffi::OsString, Option<std::ffi::OsString>)> = None;
    while let Ok(batch) = jobs.recv() {
        cancel.store(false, Ordering::Relaxed);
        if reader.is_none() {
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
                            log_line(&format!("bundle loaded in {} ms", started.elapsed().as_millis()));
                            note(format!("v2.1 line reader ready ({})", &r.bundle.digest[..16]));
                            reader = Some(r);
                        }
                        Err(e) => {
                            retry.failed(std::time::Instant::now());
                            log_line(&format!("bundle load failed in {} ms: {e}", started.elapsed().as_millis()));
                            note(format!("Line reader unavailable: {e}"));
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
        let outcome = outcome_with_premise_cached(
            &reads,
            TextFormat::Latex,
            &mut cache,
            batch.premise.as_deref(),
        );
        reply(batch.id, outcome);
    }
}

#[cfg(feature = "reader-fixture")]
fn run(
    mut reader: Fixture,
    jobs: std::sync::mpsc::Receiver<Batch>,
    reply: impl Fn(u64, Outcome) + Send + 'static,
) {
    let mut cache = app::check::CheckCache::new();
    while let Ok(batch) = jobs.recv() {
        let reads: Vec<Read> = batch
            .lines
            .iter()
            .map(|line| match line {
                Some(input) => reader.read(input),
                None => Read::unsure(),
            })
            .collect();
        // Checking runs here, on the worker; the render thread only
        // applies the outcome.
        let outcome = outcome_with_premise_cached(
            &reads,
            TextFormat::Exact,
            &mut cache,
            batch.premise.as_deref(),
        );
        reply(batch.id, outcome);
    }
}

/// The exact generated ink the fixture may read. Each line is built with the
/// same deterministic pen as the desktop smoke test; the fixture keys reads
/// by input fingerprint, so arbitrary or altered ink is never guessed.
#[cfg(feature = "reader-fixture")]
pub(crate) fn fixture_note() -> app::model::Note {
    use app::draw::rect;
    use app::hand::write;
    use app::model::{Item, Nib, Question};
    use app::theme::INK;

    let mut note = app::model::Note::blank(9, "reader", INK);
    note.questions.push(Question { frame: rect(20.0, 20.0, 500.0, 420.0), alive: true, script: None, completed: false, formatted: false, premise: None });
    let expected = ["2x+6=14", "2x=8", "x=4"];
    for (row, text) in expected.iter().enumerate() {
        let y = 100.0 + row as f32 * 100.0;
        for (_, strokes) in write(text, 40.0, y, 48.0, 7 + row as u32) {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                let mut item = Item::ink(points, Nib::Ball, INK);
                item.question = Some(0);
                note.items.push(item);
            }
        }
    }
    note
}

#[cfg(feature = "reader-fixture")]
fn fixture() -> Fixture {
    let note = fixture_note();
    Fixture::for_lines(
        &note,
        0,
        &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")],
    )
}
