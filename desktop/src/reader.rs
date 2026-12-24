//! Optional offline handwriting-reader transport.
//!
//! The reader is a user-supplied executable. Its output is evidence for the
//! exact checker in core, never a verdict of its own.

#[cfg(any(unix, test))]
use serde_json::Value;
#[cfg(any(unix, test))]
use smartnotes::reader::{Read, TextFormat};

/// The format the user selected. This is a declaration of what the reader
/// emits; core alone decides what the notation means and translates it.
#[cfg(unix)]
fn format_from_env() -> Option<TextFormat> {
    match std::env::var("SMARTNOTES_READER_FORMAT") {
        Err(std::env::VarError::NotPresent) => Some(TextFormat::Exact),
        Ok(s) if s == "plain" => Some(TextFormat::Exact),
        Ok(s) if s == "latex" => Some(TextFormat::Latex),
        _ => None,
    }
}

/// Decodes one untrusted reply row, failing closed unless every confidence
/// requirement is present and exact. The row keeps its text exactly as read;
/// the transport declares one format and core translates it, so no shell can
/// interpret the same transcript differently. A row may also carry an
/// optional `alternatives` array of plausible alternative transcripts in
/// the same declared format; core caps and deduplicates them and shows a
/// verdict only when every one agrees with the main read. A malformed
/// `alternatives` field fails the whole row closed, like any other
/// malformed evidence. A row may also carry an optional `min_prob`
/// number: the read's minimum token probability, the strength core
/// demands before a line may show red. Absent, the read declares no
/// strength and can never support red; present but malformed, the row
/// fails closed like any other malformed evidence.
#[cfg(any(unix, test))]
fn decode_row(row: &Value) -> Read {
    let confident = row.get("status").and_then(Value::as_str) == Some("ok")
        && row.get("symbol_confidence_available").and_then(Value::as_bool) == Some(true)
        && row.get("uncertain_spans").and_then(Value::as_array).is_some_and(|spans| spans.is_empty());
    if !confident {
        return Read::unsure();
    }
    let Some(text) = row.get("text").and_then(Value::as_str) else { return Read::unsure() };
    if text.contains('\n') || text.contains('\r') || text.len() > 1024 {
        return Read::unsure();
    }
    let text = text.trim();
    if text.is_empty() {
        return Read::unsure();
    }
    let alternatives = match row.get("alternatives") {
        None => Vec::new(),
        Some(Value::Array(items)) => {
            let mut kept = Vec::new();
            for item in items {
                let Some(alt) = item.as_str() else { return Read::unsure() };
                if alt.contains('\n') || alt.contains('\r') || alt.len() > 1024 {
                    return Read::unsure();
                }
                let alt = alt.trim();
                if alt.is_empty() {
                    return Read::unsure();
                }
                kept.push(alt.to_string());
            }
            kept
        }
        Some(_) => return Read::unsure(),
    };
    let read = Read::sure_with_alternatives(text, alternatives);
    match row.get("min_prob") {
        None => read,
        Some(value) => match value.as_f64().filter(|p| p.is_finite() && (0.0..=1.0).contains(p)) {
            Some(min_prob) => read.with_min_prob(min_prob),
            None => Read::unsure(),
        },
    }
}

#[cfg(unix)]
mod imp {
    use super::{decode_row, format_from_env, TextFormat};
    use crate::Event;
    use serde_json::{json, Value};
    use smartnotes::line_input::Input;
    use smartnotes::reader::{outcome_from_batch_cached, transcript, Batch, LineReadCache, LoadRetry, Read};
    use std::fs::{self, OpenOptions};
    use std::io::{self, BufRead, Read as _, Write};
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError, SyncSender};
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread;
    use std::time::{Duration, Instant};
    use winit::event_loop::EventLoopProxy;

    const CHUNK: usize = 32;
    const MAX_FRAME: usize = 4096;
    const MAX_REPLY: u64 = 512 * 1024;
    static TEMP_SERIAL: AtomicU64 = AtomicU64::new(0);

    #[derive(Default)]
    struct WorkerSlot {
        pending: Option<Batch>,
        cancelled_through: u64,
        last_sent: u64,
        stopped: bool,
    }

    pub(crate) struct Local {
        slot: Arc<(Mutex<WorkerSlot>, Condvar)>,
        stop: Arc<AtomicBool>,
        cancel: Arc<AtomicBool>,
        thread: Option<thread::JoinHandle<()>>,
        format: TextFormat,
    }

    pub(super) fn config() -> Option<(PathBuf, Option<PathBuf>, TextFormat)> {
        let command = PathBuf::from(std::env::var_os("SMARTNOTES_READER_COMMAND")?);
        if !command.is_absolute() || !command.is_file() {
            return None;
        }
        let script = match std::env::var_os("SMARTNOTES_READER_SCRIPT") {
            Some(s) => {
                let path = PathBuf::from(s);
                if !path.is_absolute() || !path.is_file() {
                    return None;
                }
                Some(path)
            }
            None => None,
        };
        Some((command, script, format_from_env()?))
    }

    impl Local {
        pub(crate) fn from_env(proxy: EventLoopProxy<Event>) -> Option<Self> {
            let (command, script, format) = config()?;
            let stop = Arc::new(AtomicBool::new(false));
            let cancel = Arc::new(AtomicBool::new(false));
            let slot = Arc::new((Mutex::new(WorkerSlot::default()), Condvar::new()));
            let supervisor_stop = stop.clone();
            let supervisor_cancel = cancel.clone();
            let supervisor_slot = slot.clone();
            let thread = thread::Builder::new()
                .name("smartnotes-reader".into())
                .spawn(move || supervise(command, script, format, supervisor_slot, proxy, supervisor_stop, supervisor_cancel))
                .ok()?;
            Some(Local { slot, stop, cancel, thread: Some(thread), format })
        }

        pub(crate) fn send(&self, batch: Batch) -> bool {
            let (lock, cv) = &*self.slot;
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            if s.stopped {
                return false;
            }
            s.last_sent = batch.id;
            s.pending = Some(batch);
            cv.notify_one();
            true
        }

        pub(crate) fn cancel(&self) {
            let (lock, cv) = &*self.slot;
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            s.cancelled_through = s.last_sent;
            self.cancel.store(true, Ordering::Release);
            cv.notify_one();
        }
    }

    impl smartnotes::reader::BatchSink for Local {
        fn format(&self) -> TextFormat {
            self.format
        }

        fn send(&self, batch: Batch) -> bool {
            Local::send(self, batch)
        }

        fn cancel(&self) {
            Local::cancel(self);
        }
    }

    impl Drop for Local {
        fn drop(&mut self) {
            self.stop.store(true, Ordering::Release);
            self.cancel.store(true, Ordering::Release);
            {
                let (lock, cv) = &*self.slot;
                let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
                s.stopped = true;
                cv.notify_one();
            }
            if let Some(thread) = self.thread.take() {
                let _ = thread.join();
            }
        }
    }

    /// The v2.1 line reader bundle, opt-in by environment and by the
    /// `onnx-reader` cargo feature. A worker thread owns the session so
    /// inference never runs on the UI thread. Ordinary desktop builds
    /// without the feature contain no ONNX reader code at all.
    #[cfg(feature = "onnx-reader")]
    pub(crate) struct OnnxLocal {
        slot: Arc<(Mutex<WorkerSlot>, Condvar)>,
        stop: Arc<AtomicBool>,
        cancel: Arc<AtomicBool>,
        thread: Option<thread::JoinHandle<()>>,
    }

    #[cfg(feature = "onnx-reader")]
    impl OnnxLocal {
        /// Creates the worker only. The bundle is opened lazily by the
        /// worker on its first batch, so startup pays nothing; the returned
        /// note is a cheap existence check, replaced once loading finishes.
        pub(crate) fn from_env(proxy: EventLoopProxy<Event>) -> Result<(Self, String), String> {
            let dir = PathBuf::from(std::env::var_os("SMARTNOTES_ONNX_BUNDLE").ok_or("SMARTNOTES_ONNX_BUNDLE is not set")?);
            let found = dir.join("encoder_int8.onnx").is_file() && dir.join("decoder_step_int8.onnx").is_file();
            let note = if found {
                "v2.1 line reader bundle found; loads on first read".to_string()
            } else {
                "Line reader bundle not found; lines stay grey".to_string()
            };
            let stop = Arc::new(AtomicBool::new(false));
            let cancel = Arc::new(AtomicBool::new(false));
            let slot = Arc::new((Mutex::new(WorkerSlot::default()), Condvar::new()));
            let worker_stop = stop.clone();
            let worker_cancel = cancel.clone();
            let worker_slot = slot.clone();
            let thread = thread::Builder::new().name("smartnotes-onnx".into()).spawn(move || {
                let mut reader: Option<smartnotes::reader_onnx::OnnxReader<smartnotes_onnx_reader::Session>> = None;
                let mut retry = LoadRetry::new();
                let mut cache = smartnotes::check::CheckCache::new();
                let mut line_cache = LineReadCache::new();
                let mut last_key: Option<(PathBuf, Option<PathBuf>, Option<PathBuf>)> = None;
                let (lock, cv) = &*worker_slot;
                loop {
                    let (mut batch, pre_cancelled) = {
                        let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            if s.stopped || worker_stop.load(Ordering::Acquire) {
                                return;
                            }
                            if let Some(batch) = s.pending.take() {
                                let pre_cancelled = batch.id <= s.cancelled_through;
                                worker_cancel.store(pre_cancelled, Ordering::Release);
                                break (batch, pre_cancelled);
                            }
                            s = cv.wait(s).unwrap_or_else(|e| e.into_inner());
                        }
                    };
                    if worker_stop.load(Ordering::Acquire) {
                        break;
                    }
                    let batch_id = batch.id;
                    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        if pre_cancelled {
                            let unsure = vec![Read::unsure(); batch.lines.len()];
                            return outcome_from_batch_cached(&batch, &unsure, TextFormat::Latex, &mut cache);
                        }
                        if reader.is_none() {
                            // Re-read the environment per attempt: a failed
                            // load retries on later batches with bounded
                            // backoff, and a changed bundle retries at once.
                            if let Some(dir) = std::env::var_os("SMARTNOTES_ONNX_BUNDLE").map(PathBuf::from) {
                                let library = std::env::var_os("SMARTNOTES_ONNX_LIBRARY").map(PathBuf::from);
                                let calibration = std::env::var_os("SMARTNOTES_ONNX_CALIBRATION").map(PathBuf::from);
                                let key = (dir.clone(), library.clone(), calibration.clone());
                                if last_key.as_ref() != Some(&key) {
                                    retry.reset();
                                    last_key = Some(key);
                                }
                                if retry.due(std::time::Instant::now()) {
                                    let started = std::time::Instant::now();
                                    let opened = smartnotes_onnx_reader::open_reader(&dir, library.as_deref()).and_then(|mut r| {
                                        if let Some(path) = &calibration {
                                            if smartnotes::reader_onnx::sha256_file_hex(path).as_deref() != Some(smartnotes::reader_onnx::CALIBRATION_SHA256) {
                                                return Err("calibration digest mismatch".to_string());
                                            }
                                            let text = std::fs::read_to_string(path).map_err(|_| "calibration unreadable".to_string())?;
                                            r.calibration = Some(smartnotes::reader_onnx::Calibration::parse(&text).ok_or("calibration malformed".to_string())?);
                                        }
                                        r.set_cancel(worker_cancel.clone());
                                        Ok(r)
                                    });
                                    match opened {
                                        Ok(r) => {
                                            retry.succeeded();
                                            line_cache.set_key(&r.bundle.digest);
                                            eprintln!("[smartnotes-reader] bundle loaded in {} ms", started.elapsed().as_millis());
                                            let _ = proxy.send_event(Event::ReaderNote(format!("v2.1 line reader ready ({})", &r.bundle.digest[..16])));
                                            reader = Some(r);
                                        }
                                        Err(e) => {
                                            retry.failed(std::time::Instant::now());
                                            eprintln!("[smartnotes-reader] bundle load failed in {} ms: {e}", started.elapsed().as_millis());
                                            let _ = proxy.send_event(Event::ReaderNote(format!("Line reader unavailable: {e}")));
                                        }
                                    }
                                }
                            }
                        }
                        let read_all_lines = batch.scaffold.is_some() || batch.freeform;
                        let mut reads = vec![Read::unsure(); batch.lines.len()];
                        for (idx, input) in batch.lines.iter().enumerate() {
                            if worker_cancel.load(Ordering::Acquire) || worker_stop.load(Ordering::Acquire) {
                                break;
                            }
                            if !batch.needs_read(idx) {
                                continue;
                            }
                            let Some(input) = input else {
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
                                eprintln!("[smartnotes-reader] text={:?} min_p={:?} calibrated={:?} why={:?} ms={}", d.text, d.min_prob, d.calibrated, d.why, started.elapsed().as_millis());
                                let read = d.read();
                                if !matches!(
                                    d.why,
                                    Some(smartnotes::reader_onnx::Why::Cancelled | smartnotes::reader_onnx::Why::Session)
                                ) && !worker_cancel.load(Ordering::Acquire)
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
                        // Checking runs here, on the worker; the UI thread
                        // only applies the outcome.
                        outcome_from_batch_cached(&batch, &reads, TextFormat::Latex, &mut cache)
                    }));
                    if worker_stop.load(Ordering::Acquire) {
                        break;
                    }
                    let outcome = match outcome {
                        Ok(outcome) => outcome,
                        Err(_) => {
                            eprintln!("[smartnotes-reader] worker panic on batch {batch_id}; recovering unsure");
                            reader = None;
                            line_cache.clear();
                            cache = smartnotes::check::CheckCache::new();
                            // What was typed may be what the checker tripped on.
                            batch.stated.clear();
                            let unsure = vec![Read::unsure(); batch.lines.len()];
                            outcome_from_batch_cached(&batch, &unsure, TextFormat::Latex, &mut cache)
                        }
                    };
                    let _ = proxy.send_event(Event::InkChecked(batch_id, outcome));
                }
            }).map_err(|e| e.to_string())?;
            Ok((OnnxLocal { slot, stop, cancel, thread: Some(thread) }, note))
        }

        pub(crate) fn send(&self, batch: Batch) -> bool {
            let (lock, cv) = &*self.slot;
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            if s.stopped {
                return false;
            }
            s.last_sent = batch.id;
            s.pending = Some(batch);
            cv.notify_one();
            true
        }

        pub(crate) fn cancel(&self) {
            let (lock, cv) = &*self.slot;
            let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
            s.cancelled_through = s.last_sent;
            self.cancel.store(true, Ordering::Release);
            cv.notify_one();
        }
    }

    #[cfg(feature = "onnx-reader")]
    impl smartnotes::reader::BatchSink for OnnxLocal {
        fn format(&self) -> TextFormat {
            TextFormat::Latex
        }

        fn send(&self, batch: Batch) -> bool {
            OnnxLocal::send(self, batch)
        }

        fn cancel(&self) {
            OnnxLocal::cancel(self);
        }
    }

    #[cfg(feature = "onnx-reader")]
    impl Drop for OnnxLocal {
        fn drop(&mut self) {
            // Cancel any in-flight decode as well as stopping the loop so
            // window close does not block for a full ONNX inference.
            self.stop.store(true, Ordering::Release);
            self.cancel.store(true, Ordering::Release);
            {
                let (lock, cv) = &*self.slot;
                let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
                s.stopped = true;
                cv.notify_one();
            }
            if let Some(thread) = self.thread.take() {
                let _ = thread.join();
            }
        }
    }

    /// Whichever reader the environment selected. An explicitly configured
    /// ONNX bundle that fails to open refuses every line (grey) instead of
    /// silently falling back to the external command. Without the
    /// `onnx-reader` feature an ONNX bundle variable is likewise refused:
    /// this build carries no ONNX reader code.
    pub(crate) enum Reader {
        External(Local),
        #[cfg(feature = "onnx-reader")]
        Onnx(OnnxLocal),
    }

    impl Reader {
        pub(crate) fn from_env(proxy: EventLoopProxy<Event>) -> (Option<Reader>, Option<String>) {
            if std::env::var_os("SMARTNOTES_ONNX_BUNDLE").is_some_and(|v| !v.is_empty()) {
                #[cfg(feature = "onnx-reader")]
                return match OnnxLocal::from_env(proxy) {
                    Ok((local, note)) => (Some(Reader::Onnx(local)), Some(note)),
                    Err(e) => {
                        eprintln!("[smartnotes-reader] ONNX reader unavailable: {e}");
                        (None, Some(format!("Line reader unavailable: {e}")))
                    }
                };
                #[cfg(not(feature = "onnx-reader"))]
                {
                    let _ = proxy;
                    eprintln!("[smartnotes-reader] ONNX reader unavailable: build with the onnx-reader feature");
                    return (None, Some("Line reader unavailable: build with the onnx-reader feature".to_string()));
                }
            }
            (Local::from_env(proxy).map(Reader::External), None)
        }
    }

    impl smartnotes::reader::BatchSink for Reader {
        fn format(&self) -> TextFormat {
            match self {
                Reader::External(l) => <Local as smartnotes::reader::BatchSink>::format(l),
                #[cfg(feature = "onnx-reader")]
                Reader::Onnx(l) => <OnnxLocal as smartnotes::reader::BatchSink>::format(l),
            }
        }

        fn send(&self, batch: Batch) -> bool {
            match self {
                Reader::External(l) => Local::send(l, batch),
                #[cfg(feature = "onnx-reader")]
                Reader::Onnx(l) => OnnxLocal::send(l, batch),
            }
        }

        fn cancel(&self) {
            match self {
                Reader::External(l) => Local::cancel(l),
                #[cfg(feature = "onnx-reader")]
                Reader::Onnx(l) => OnnxLocal::cancel(l),
            }
        }
    }

    fn supervise(
        command: PathBuf,
        script: Option<PathBuf>,
        format: TextFormat,
        slot: Arc<(Mutex<WorkerSlot>, Condvar)>,
        proxy: EventLoopProxy<Event>,
        stop: Arc<AtomicBool>,
        cancel: Arc<AtomicBool>,
    ) {
        let mut worker: Option<Worker> = None;
        let mut retry = LoadRetry::new();
        let mut cache = smartnotes::check::CheckCache::new();
        let mut line_cache = LineReadCache::new();
        let mut reported_error = false;
        let (lock, cv) = &*slot;
        loop {
            let (mut batch, pre_cancelled) = {
                let mut s = lock.lock().unwrap_or_else(|e| e.into_inner());
                loop {
                    if s.stopped || stop.load(Ordering::Acquire) {
                        return;
                    }
                    if let Some(batch) = s.pending.take() {
                        let pre_cancelled = batch.id <= s.cancelled_through;
                        cancel.store(pre_cancelled, Ordering::Release);
                        break (batch, pre_cancelled);
                    }
                    s = cv.wait(s).unwrap_or_else(|e| e.into_inner());
                }
            };
            if stop.load(Ordering::Acquire) {
                break;
            }
            let batch_id = batch.id;
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let mut reads = vec![Read::unsure(); batch.lines.len()];
                if !pre_cancelled {
                    if worker.is_none() && retry.due(Instant::now()) {
                        match Worker::start(&command, script.as_deref(), format) {
                            Ok(started) => {
                                retry.succeeded();
                                worker = Some(started);
                                if reported_error {
                                    reported_error = false;
                                    let _ = proxy.send_event(Event::ReaderNote(String::new()));
                                }
                            }
                            Err(e) => {
                                retry.failed(Instant::now());
                                reported_error = true;
                                let _ = proxy.send_event(Event::ReaderNote(format!(
                                    "Reader unavailable, retrying shortly: {e}"
                                )));
                            }
                        }
                    }
                    if let Some(active) = worker.as_mut() {
                        match active.read_batch_cached(&batch, &stop, &cancel, Some(&mut line_cache)) {
                            Ok(found) => {
                                retry.succeeded();
                                reads = found;
                                if reported_error {
                                    reported_error = false;
                                    let _ = proxy.send_event(Event::ReaderNote(String::new()));
                                }
                            }
                            Err(ReadErr::Cancelled) => {
                                // Cancelled mid-batch: keep the child process alive if it wasn't broken?
                                // The child might still send a late reply on stdout, so reset the child
                                // cleanly without penalizing retry backoff.
                                worker = None;
                            }
                            Err(ReadErr::Failed) => {
                                retry.failed(Instant::now());
                                worker = None;
                                reported_error = true;
                                let _ = proxy.send_event(Event::ReaderNote(
                                    "Reader stopped responding; retrying shortly".to_string(),
                                ));
                            }
                        }
                    }
                }
                // Checking runs here, on the worker; the UI thread only
                // applies the outcome.
                outcome_from_batch_cached(&batch, &reads, format, &mut cache)
            }));
            if stop.load(Ordering::Acquire) {
                break;
            }
            let outcome = match outcome {
                Ok(outcome) => outcome,
                Err(_) => {
                    worker = None;
                    line_cache.clear();
                    cache = smartnotes::check::CheckCache::new();
                    // What was typed may be what the checker tripped on.
                    batch.stated.clear();
                    let unsure = vec![Read::unsure(); batch.lines.len()];
                    outcome_from_batch_cached(&batch, &unsure, format, &mut cache)
                }
            };
            if proxy.send_event(Event::InkChecked(batch_id, outcome)).is_err() {
                return;
            }
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum ReadErr {
        Cancelled,
        Failed,
    }

    pub(super) struct Worker {
        child: Child,
        input: Option<ChildStdin>,
        replies: Receiver<Value>,
        format: TextFormat,
    }

    impl Worker {
        pub(super) fn start(command: &Path, script: Option<&Path>, format: TextFormat) -> io::Result<Self> {
            let mut command = Command::new(command);
            if let Some(script) = script {
                command.arg(script);
            }
            let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()?;
            let Some(input) = child.stdin.take() else {
                stop_child(&mut child);
                return Err(io::Error::new(io::ErrorKind::BrokenPipe, "reader stdin unavailable"));
            };
            let Some(output) = child.stdout.take() else {
                stop_child(&mut child);
                return Err(io::Error::new(io::ErrorKind::BrokenPipe, "reader stdout unavailable"));
            };
            let (send, replies) = sync_channel(4);
            if let Err(error) = thread::Builder::new().name("smartnotes-reader-output".into()).spawn(move || read_replies(output, send)) {
                stop_child(&mut child);
                return Err(error);
            }
            Ok(Worker { child, input: Some(input), replies, format })
        }

        #[cfg(test)]
        pub(super) fn read_batch(&mut self, batch: &Batch, stop: &AtomicBool) -> Result<Vec<Read>, ()> {
            let never = AtomicBool::new(false);
            self.read_batch_cached(batch, stop, &never, None).map_err(|_| ())
        }

        fn read_batch_cached(
            &mut self,
            batch: &Batch,
            stop: &AtomicBool,
            cancel: &AtomicBool,
            mut line_cache: Option<&mut LineReadCache>,
        ) -> Result<Vec<Read>, ReadErr> {
            let mut reads = vec![Read::unsure(); batch.lines.len()];
            let read_all_lines = batch.scaffold.is_some() || batch.freeform;
            // Fill any cached lines first and find the subset of lines that
            // actually need the external worker. For boxed non-scaffold batches,
            // stop at the first missing or cached-unsure line because the
            // checker stops there too; freeform pages and scaffolds read every line.
            let mut needed: Vec<usize> = Vec::new();
            for (idx, line) in batch.lines.iter().enumerate() {
                if !batch.needs_read(idx) {
                    continue;
                }
                let Some(input) = line else {
                    if !read_all_lines {
                        break;
                    }
                    continue;
                };
                if let Some(cached) = line_cache.as_deref().and_then(|c| c.get(input.fingerprint)) {
                    let stop_here = !read_all_lines && transcript(cached, self.format).is_none();
                    reads[idx] = cached.clone();
                    if stop_here {
                        break;
                    }
                } else {
                    needed.push(idx);
                }
            }
            let mut pos = 0usize;
            while pos < needed.len() {
                if stop.load(Ordering::Acquire) || cancel.load(Ordering::Acquire) {
                    return Err(ReadErr::Cancelled);
                }
                let mut temp = TempDir::new().map_err(|_| ReadErr::Failed)?;
                let mut jobs: Vec<(usize, u64, String)> = Vec::new();
                // Pack up to CHUNK paths per JSON request while keeping the
                // encoded frame within MAX_FRAME even when TMPDIR is long.
                while pos < needed.len() && jobs.len() < CHUNK {
                    let row = needed[pos];
                    let input = batch.lines[row].as_ref().expect("needed row has input");
                    let path = temp.write_pgm(jobs.len(), input).map_err(|_| ReadErr::Failed)?;
                    let path = path.to_str().ok_or(ReadErr::Failed)?.to_owned();
                    let mut paths: Vec<&str> = jobs.iter().map(|(_, _, p)| p.as_str()).collect();
                    paths.push(path.as_str());
                    let frame_len = json!({ "image_paths": paths }).to_string().len() + 1;
                    if frame_len > MAX_FRAME {
                        if jobs.is_empty() {
                            return Err(ReadErr::Failed);
                        }
                        break;
                    }
                    jobs.push((row, input.fingerprint, path));
                    pos += 1;
                }
                if jobs.is_empty() {
                    break;
                }
                let paths: Vec<&str> = jobs.iter().map(|(_, _, path)| path.as_str()).collect();
                let mut frame = json!({ "image_paths": paths }).to_string().into_bytes();
                if frame.len() + 1 > MAX_FRAME {
                    return Err(ReadErr::Failed);
                }
                frame.push(b'\n');
                {
                    let input = self.input.as_mut().ok_or(ReadErr::Failed)?;
                    input.write_all(&frame).map_err(|_| ReadErr::Failed)?;
                    input.flush().map_err(|_| ReadErr::Failed)?;
                }
                let reply = self.reply(stop, cancel)?;
                if reply.get("status").and_then(Value::as_str) != Some("ok") {
                    return Err(ReadErr::Failed);
                }
                let results = reply.get("results").and_then(Value::as_array).ok_or(ReadErr::Failed)?;
                if results.len() != jobs.len() {
                    return Err(ReadErr::Failed);
                }
                let mut stop_prefix = false;
                for ((row, fp, _), result) in jobs.iter().zip(results) {
                    let read = decode_row(result);
                    if let Some(cache) = line_cache.as_deref_mut() {
                        cache.insert(*fp, read.clone());
                    }
                    if !read_all_lines && transcript(&read, self.format).is_none() {
                        stop_prefix = true;
                    }
                    reads[*row] = read;
                }
                if stop_prefix {
                    break;
                }
            }
            Ok(reads)
        }

        fn reply(&self, stop: &AtomicBool, cancel: &AtomicBool) -> Result<Value, ReadErr> {
            let end = Instant::now() + Duration::from_secs(30);
            loop {
                if stop.load(Ordering::Acquire) || cancel.load(Ordering::Acquire) {
                    return Err(ReadErr::Cancelled);
                }
                let left = end.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    return Err(ReadErr::Failed);
                }
                match self.replies.recv_timeout(left.min(Duration::from_millis(100))) {
                    Ok(reply) => return Ok(reply),
                    Err(RecvTimeoutError::Timeout) => continue,
                    Err(RecvTimeoutError::Disconnected) => return Err(ReadErr::Failed),
                }
            }
        }
    }

    impl Drop for Worker {
        fn drop(&mut self) {
            drop(self.input.take());
            let mut exited = false;
            for _ in 0..10 {
                if matches!(self.child.try_wait(), Ok(Some(_))) {
                    exited = true;
                    break;
                }
                thread::sleep(Duration::from_millis(10));
            }
            if !exited {
                let _ = self.child.kill();
            }
            let _ = self.child.wait();
        }
    }

    fn stop_child(child: &mut Child) {
        let _ = child.kill();
        let _ = child.wait();
    }

    fn read_replies(output: ChildStdout, replies: SyncSender<Value>) {
        let mut output = io::BufReader::new(output);
        loop {
            let mut bytes = Vec::new();
            let mut bounded = (&mut output).take(MAX_REPLY);
            let Ok(read) = bounded.read_until(b'\n', &mut bytes) else { return };
            if read == 0 || bytes.last() != Some(&b'\n') {
                return;
            }
            let Ok(value) = serde_json::from_slice::<Value>(&bytes) else { return };
            if replies.try_send(value).is_err() {
                return;
            }
        }
    }

    struct TempDir {
        path: PathBuf,
        files: Vec<PathBuf>,
    }

    impl TempDir {
        fn new() -> io::Result<Self> {
            for _ in 0..100 {
                let serial = TEMP_SERIAL.fetch_add(1, Ordering::Relaxed);
                let path = std::env::temp_dir().join(format!("smartnotes-reader-{}-{serial}", std::process::id()));
                let mut builder = fs::DirBuilder::new();
                builder.mode(0o700);
                match builder.create(&path) {
                    Ok(()) => return Ok(TempDir { path, files: Vec::new() }),
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(error) => return Err(error),
                }
            }
            Err(io::Error::new(io::ErrorKind::AlreadyExists, "could not create a private reader directory"))
        }

        fn write_pgm(&mut self, index: usize, input: &Input) -> io::Result<PathBuf> {
            if input.width.checked_mul(input.height) != Some(input.pixels.len()) {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "reader input dimensions do not match its pixels"));
            }
            let path = self.path.join(format!("{index}.pgm"));
            let mut file = OpenOptions::new().write(true).create_new(true).open(&path)?;
            self.files.push(path.clone());
            write!(file, "P5\n{} {}\n255\n", input.width, input.height)?;
            file.write_all(&input.pixels)?;
            Ok(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            for file in &self.files {
                let _ = fs::remove_file(file);
            }
            let _ = fs::remove_dir(&self.path);
        }
    }
}

#[cfg(not(unix))]
mod imp {
    use crate::Event;
    use smartnotes::reader::Batch;
    use winit::event_loop::EventLoopProxy;

    pub(crate) struct Local;

    impl Local {
        pub(crate) fn from_env(_: EventLoopProxy<Event>) -> Option<Self> {
            None
        }

        pub(crate) fn send(&self, _: Batch) -> bool {
            false
        }
    }

    pub(crate) enum Reader {
        External(Local),
    }

    impl Reader {
        pub(crate) fn from_env(_: EventLoopProxy<Event>) -> (Option<Reader>, Option<String>) {
            (None, None)
        }
    }

    impl smartnotes::reader::BatchSink for Reader {
        fn format(&self) -> smartnotes::reader::TextFormat {
            smartnotes::reader::TextFormat::Exact
        }

        fn send(&self, batch: Batch) -> bool {
            match self {
                Reader::External(l) => l.send(batch),
            }
        }
    }
}

pub(crate) use imp::Reader;

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use smartnotes::reader::Confidence;

    fn row(text: &str) -> Value {
        json!({
            "status": "ok",
            "symbol_confidence_available": true,
            "uncertain_spans": [],
            "text": text,
        })
    }

    #[test]
    fn a_confident_row_with_empty_span_evidence_is_text() {
        let read = decode_row(&row("2x+6=14"));
        assert_eq!(read.confidence, Confidence::Sure);
        assert_eq!(read.text.as_deref(), Some("2x+6=14"));
    }

    #[test]
    fn the_row_keeps_its_text_for_core() {
        use smartnotes::reader::transcript;
        let read = decode_row(&row("x^{2}=4"));
        assert_eq!(read.text.as_deref(), Some("x^{2}=4"), "the shell does not rewrite text");
        assert_eq!(transcript(&read, TextFormat::Latex).as_deref(), Some("x^(2)=4"));
        // The exact format does not translate: the same words reach the
        // checker untouched, which then refuses the braced form.
        assert_eq!(transcript(&read, TextFormat::Exact).as_deref(), Some("x^{2}=4"));
    }

    #[test]
    fn a_row_may_carry_bounded_alternative_transcripts() {
        let mut value = row("x=5");
        value["alternatives"] = json!(["x=4", "x=5", "x=6", "x=7", "x=8"]);
        let read = decode_row(&value);
        assert_eq!(read.confidence, Confidence::Sure);
        assert_eq!(read.text.as_deref(), Some("x=5"));
        // The main text repeated as an alternative drops out, and the
        // set is capped at core's bound, in the reader's order.
        assert_eq!(read.alternatives, ["x=4", "x=6", "x=7", "x=8"]);
        // Rows without the field simply offer no alternatives.
        assert!(decode_row(&row("x=5")).alternatives.is_empty());
    }

    #[test]
    fn a_row_may_carry_its_minimum_token_probability() {
        let mut value = row("x=5");
        value["min_prob"] = json!(0.99);
        let read = decode_row(&value);
        assert_eq!(read.confidence, Confidence::Sure);
        assert_eq!(read.min_prob, Some(0.99));
        // Rows without the field declare no strength: core keeps such
        // reads out of red, whatever the text says.
        assert_eq!(decode_row(&row("x=5")).min_prob, None);
        // Present but malformed strength fails the row closed.
        for bad in [json!("high"), json!(1.5), json!(-0.1), json!(null), json!(true)] {
            let mut value = row("x=5");
            value["min_prob"] = bad.clone();
            assert_eq!(decode_row(&value), Read::unsure(), "min_prob {bad}");
        }
    }

    #[test]
    fn malformed_alternatives_are_unsure() {
        let mut not_array = row("x=4");
        not_array["alternatives"] = json!("x=5");
        let mut typed_entry = row("x=4");
        typed_entry["alternatives"] = json!([4]);
        let mut newline_entry = row("x=4");
        newline_entry["alternatives"] = json!(["x=5\n"]);
        let mut empty_entry = row("x=4");
        empty_entry["alternatives"] = json!([" "]);
        let mut long_entry = row("x=4");
        long_entry["alternatives"] = json!(["1".repeat(1025)]);
        for value in [not_array, typed_entry, newline_entry, empty_entry, long_entry] {
            assert_eq!(decode_row(&value), Read::unsure());
        }
    }

    #[test]
    fn digit_spacing_is_declared_and_checked_by_core() {
        use smartnotes::reader::transcript;
        let read = decode_row(&row("2 x + 6 = 1 4"));
        assert_eq!(read.text.as_deref(), Some("2 x + 6 = 1 4"));
        assert_eq!(transcript(&read, TextFormat::Latex).as_deref(), Some("2 x + 6 = 14"));
        assert_eq!(transcript(&read, TextFormat::Exact).as_deref(), Some("2 x + 6 = 1 4"));
        let padded = format!("{}x=4{}", " ".repeat(600), " ".repeat(600));
        assert_eq!(decode_row(&row(&padded)), Read::unsure());
    }

    #[test]
    fn missing_or_weak_confidence_is_unsure() {
        let mut missing = row("x=4");
        missing.as_object_mut().unwrap().remove("symbol_confidence_available");
        assert_eq!(decode_row(&missing), Read::unsure());
        for confidence in [json!(false), json!(null), json!("yes")] {
            let mut value = row("x=4");
            value["symbol_confidence_available"] = confidence;
            assert_eq!(decode_row(&value), Read::unsure());
        }
    }

    #[test]
    fn malformed_status_spans_and_text_are_unsure() {
        let mut bad_status = row("x=4");
        bad_status["status"] = json!("error");
        let mut missing_spans = row("x=4");
        missing_spans.as_object_mut().unwrap().remove("uncertain_spans");
        let mut typed_spans = row("x=4");
        typed_spans["uncertain_spans"] = json!({});
        let mut low_spans = row("x=4");
        low_spans["uncertain_spans"] = json!([{"from": 0, "to": 1}]);
        let mut missing_text = row("x=4");
        missing_text.as_object_mut().unwrap().remove("text");
        let mut bad_text = row("x=4");
        bad_text["text"] = json!(4);
        let long = "1".repeat(1025);
        for value in [
            bad_status,
            missing_spans,
            typed_spans,
            low_spans,
            missing_text,
            bad_text,
            row(""),
            row("x=4\n"),
            row(&long),
            json!(null),
        ] {
            assert_eq!(decode_row(&value), Read::unsure());
        }
    }

    #[cfg(unix)]
    #[test]
    fn worker_reads_a_batch_from_a_fake_executable() {
        use smartnotes::line_input::{Input, FORMAT};
        use smartnotes::reader::Batch;
        use std::fs;
        use std::os::unix::fs::PermissionsExt;
        use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!("smartnotes-reader-test-{}-{}", std::process::id(), SERIAL.fetch_add(1, Ordering::Relaxed)));
        fs::create_dir(&dir).unwrap();
        let executable = dir.join("fake-reader");
        fs::write(
            &executable,
            "#!/bin/sh\nwhile IFS= read -r line; do\n    printf '%s\\n' '{\"status\":\"ok\",\"results\":[{\"status\":\"ok\",\"text\":\"x=4\",\"symbol_confidence_available\":true,\"uncertain_spans\":[]}]}'\ndone\n",
        )
        .unwrap();
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700)).unwrap();
        struct Cleanup {
            dir: std::path::PathBuf,
            executable: std::path::PathBuf,
        }
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = fs::remove_file(&self.executable);
                let _ = fs::remove_dir(&self.dir);
            }
        }
        let _cleanup = Cleanup { executable: executable.clone(), dir };

        let input = Input {
            format: FORMAT,
            width: 2,
            height: 2,
            pixels: vec![255; 4],
            strokes: Vec::new(),
            fingerprint: 1,
        };
        let batch = Batch { id: 7, lines: vec![Some(input), None], premise: None, scaffold: None, freeform: false, freeform_blocks: None, stated: Vec::new() };
        let mut worker = super::imp::Worker::start(&executable, None, TextFormat::Exact).unwrap();
        let reads = worker.read_batch(&batch, &AtomicBool::new(false)).unwrap();
        assert_eq!(reads.len(), 2);
        assert_eq!(reads[0].text.as_deref(), Some("x=4"));
        assert_eq!(reads[0].confidence, Confidence::Sure);
        assert_eq!(reads[1], Read::unsure());
    }

    #[cfg(unix)]
    #[test]
    fn worker_refuses_an_incomplete_reply() {
        use smartnotes::line_input::{Input, FORMAT};
        use smartnotes::reader::Batch;
        use std::fs;
        use std::os::unix::fs::PermissionsExt;
        use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

        static SERIAL: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!("smartnotes-reader-incomplete-{}-{}", std::process::id(), SERIAL.fetch_add(1, Ordering::Relaxed)));
        fs::create_dir(&dir).unwrap();
        let executable = dir.join("fake-reader");
        fs::write(
            &executable,
            "#!/bin/sh\nIFS= read -r line || exit 1\nprintf '%s' '{\"status\":\"ok\",\"results\":[{\"status\":\"ok\",\"text\":\"x=4\",\"symbol_confidence_available\":true,\"uncertain_spans\":[]}]}'\n",
        )
        .unwrap();
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700)).unwrap();
        struct Cleanup {
            dir: std::path::PathBuf,
            executable: std::path::PathBuf,
        }
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = fs::remove_file(&self.executable);
                let _ = fs::remove_dir(&self.dir);
            }
        }
        let _cleanup = Cleanup { executable: executable.clone(), dir };

        let input = Input {
            format: FORMAT,
            width: 2,
            height: 2,
            pixels: vec![255; 4],
            strokes: Vec::new(),
            fingerprint: 1,
        };
        let batch = Batch { id: 7, lines: vec![Some(input)], premise: None, scaffold: None, freeform: false, freeform_blocks: None, stated: Vec::new() };
        let mut worker = super::imp::Worker::start(&executable, None, TextFormat::Exact).unwrap();
        assert_eq!(worker.read_batch(&batch, &AtomicBool::new(false)), Err(()));
    }

    #[cfg(unix)]
    #[test]
    #[ignore = "requires an explicitly configured local handwriting reader"]
    fn configured_model_checks_generated_ink() {
        use smartnotes::app::{App, LiveMark, Screen};
        use smartnotes::check::LineState;
        use smartnotes::model::{Item, Nib, Question, State};
        use smartnotes::reader::transcript;
        use std::sync::atomic::AtomicBool;
        let (command, script, format) = super::imp::config().expect("select an offline reader");
        let mut worker = super::imp::Worker::start(&command, script.as_deref(), format).expect("open the configured reader");
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let Screen::Note(i) = app.screen else { panic!("a note is open") };
        let n = &mut app.notes[i];
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 420.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        let expected = ["2x+6=14", "x=4", "x=5", "4"];
        for (row, text) in expected.iter().enumerate() {
            let y = 100.0 + row as f32 * 100.0;
            for (_, strokes) in smartnotes::hand::write(text, 40.0, y, 48.0, 7 + row as u32) {
                for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points, Nib::Ball, smartnotes::theme::INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        let last = n.items().len() - 1;
        n.record(smartnotes::model::Undo::Flip(vec![last]));
        app.undo();
        app.frame(0.0);
        app.redo();
        assert!(app.take_reader_batch().is_none());
        app.frame(1.0);
        let pending = app.take_reader_batch().expect("one settled question");
        assert_eq!(pending.lines.len(), expected.len());
        let reads = worker.read_batch(&pending, &AtomicBool::new(false)).expect("the local reader responded");
        let seen: Vec<_> = reads.iter().map(|r| transcript(r, format).map(|s| s.chars().filter(|c| !c.is_whitespace()).collect::<String>())).collect();
        let wanted = expected.map(|s| Some(s.to_owned()));
        assert_eq!(seen[..3], wanted[..3]);
        assert!(seen[3].as_deref().is_none_or(|s| s == "4"));
        assert!(app.finish_reader_batch(pending.id, reads));
        let note = app.note().unwrap();
        eprintln!("generated reads: {seen:?}; exact states: {:?}", note.line_states()[&0]);
        let states: Vec<_> = note.lines(0).iter().map(|l| l.state).collect();
        assert_eq!(states, [State::Unread, State::Right, State::Wrong, State::Unread], "transcripts: {:?}; proof: {:?}", note.line_texts.get(&0), note.line_states().get(&0));
        assert_eq!(app.live_mark(0, 0), None);
        assert_eq!(app.live_mark(0, 1), Some(LiveMark::Check));
        assert_eq!(app.live_mark(0, 2), Some(LiveMark::Cross));
        assert_eq!(app.live_mark(0, 3), None);
        assert!(matches!(note.line_states()[&0][2], LineState::Wrong { ref counterexample } if counterexample.values() == [('x', smartnotes::math::Rational::from_int(4))]));
    }
}
