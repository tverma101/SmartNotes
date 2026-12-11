//! Optional offline handwriting-reader transport.
//!
//! The reader is a user-supplied executable. Its output is evidence for the
//! exact checker in core, never a verdict of its own.

#[cfg(any(unix, test))]
use serde_json::Value;
#[cfg(any(unix, test))]
use smartnotes::reader::Read;

/// How a reader's text is read: as written, or as LaTeX-ish math whose
/// digits may be split by spacing and whose exponents are braced.
#[cfg(any(unix, test))]
#[derive(Clone, Copy)]
enum TextFormat {
    Plain,
    Latex,
}

#[cfg(any(unix, test))]
impl TextFormat {
    #[cfg(unix)]
    fn from_env() -> Option<Self> {
        match std::env::var("SMARTNOTES_READER_FORMAT") {
            Err(std::env::VarError::NotPresent) => Some(Self::Plain),
            Ok(s) if s == "plain" => Some(Self::Plain),
            Ok(s) if s == "latex" => Some(Self::Latex),
            _ => None,
        }
    }
}

/// Decodes one untrusted reply row, failing closed unless every confidence
/// requirement is present and exact.
#[cfg(any(unix, test))]
fn decode_row(row: &Value, format: TextFormat) -> Read {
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
    match format {
        TextFormat::Plain => Read::sure(text),
        TextFormat::Latex => Read::sure(bridge_exponents(&join_latex_digits(text))),
    }
}

/// Joins ASCII spacing between math digits, as a LaTeX reader emits for a
/// split number. Spacing anywhere else is kept.
#[cfg(any(unix, test))]
fn join_latex_digits(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text.chars().peekable();
    while let Some(ch) = rest.next() {
        if matches!(ch, ' ' | '\t') && out.as_bytes().last().is_some_and(u8::is_ascii_digit) {
            let mut gap = String::from(ch);
            while rest.peek().is_some_and(|c| matches!(c, ' ' | '\t')) {
                gap.push(rest.next().unwrap());
            }
            if !rest.peek().is_some_and(char::is_ascii_digit) {
                out.push_str(&gap);
            }
        } else {
            out.push(ch);
        }
    }
    out
}

/// Accepts only `^{digits}`, `^{+digits}` and `^{-digits}`, turning that exact
/// segment into the parenthesized exponent form understood by core.
#[cfg(any(unix, test))]
fn bridge_exponents(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < text.len() {
        if bytes[i] == b'^' && bytes.get(i + 1) == Some(&b'{') {
            let mut end = i + 2;
            if matches!(bytes.get(end), Some(&b'+') | Some(&b'-')) {
                end += 1;
            }
            let digits = end;
            while bytes.get(end).is_some_and(|b| b.is_ascii_digit()) {
                end += 1;
            }
            if end > digits && bytes.get(end) == Some(&b'}') {
                out.push_str("^(");
                out.push_str(&text[i + 2..end]);
                out.push(')');
                i = end + 1;
                continue;
            }
        }
        let c = text[i..].chars().next().expect("inside text");
        out.push(c);
        i += c.len_utf8();
    }
    out
}

#[cfg(unix)]
mod imp {
    use super::{decode_row, TextFormat};
    use crate::Event;
    use serde_json::{json, Value};
    use smartnotes::line_input::Input;
    use smartnotes::reader::{transcript, Batch, Read};
    use std::fs::{self, OpenOptions};
    use std::io::{self, BufRead, Read as _, Write};
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError, SyncSender};
    use std::sync::Arc;
    use std::thread;
    use std::time::{Duration, Instant};
    use winit::event_loop::EventLoopProxy;

    const CHUNK: usize = 32;
    const MAX_REPLY: u64 = 512 * 1024;
    static TEMP_SERIAL: AtomicU64 = AtomicU64::new(0);

    pub(crate) struct Local {
        requests: Option<SyncSender<Batch>>,
        stop: Arc<AtomicBool>,
        thread: Option<thread::JoinHandle<()>>,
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
        Some((command, script, TextFormat::from_env()?))
    }

    impl Local {
        pub(crate) fn from_env(proxy: EventLoopProxy<Event>) -> Option<Self> {
            let (command, script, format) = config()?;
            let stop = Arc::new(AtomicBool::new(false));
            let (requests, jobs) = sync_channel(1);
            let supervisor_stop = stop.clone();
            let thread = thread::Builder::new().name("smartnotes-reader".into()).spawn(move || supervise(command, script, format, jobs, proxy, supervisor_stop)).ok()?;
            Some(Local { requests: Some(requests), stop, thread: Some(thread) })
        }

        pub(crate) fn send(&self, batch: Batch) -> bool {
            self.requests.as_ref().is_some_and(|send| send.try_send(batch).is_ok())
        }
    }

    impl smartnotes::reader::BatchSink for Local {
        fn send(&self, batch: Batch) -> bool {
            Local::send(self, batch)
        }
    }

    impl Drop for Local {
        fn drop(&mut self) {
            self.stop.store(true, Ordering::Relaxed);
            self.requests.take();
            if let Some(thread) = self.thread.take() {
                let _ = thread.join();
            }
        }
    }

    fn supervise(command: PathBuf, script: Option<PathBuf>, format: TextFormat, jobs: Receiver<Batch>, proxy: EventLoopProxy<Event>, stop: Arc<AtomicBool>) {
        let mut worker = None;
        let mut transport_failed = false;
        while let Ok(batch) = jobs.recv() {
            if stop.load(Ordering::Relaxed) {
                break;
            }
            let mut reads = vec![Read::unsure(); batch.lines.len()];
            if !transport_failed {
                if worker.is_none() {
                    match Worker::start(&command, script.as_deref(), format) {
                        Ok(started) => worker = Some(started),
                        Err(_) => transport_failed = true,
                    }
                }
                if !transport_failed {
                    let outcome = worker.as_mut().map(|active| active.read_batch(&batch, &stop));
                    if let Some(outcome) = outcome {
                        match outcome {
                            Ok(found) => reads = found,
                            Err(()) => {
                                transport_failed = true;
                                worker = None;
                            }
                        }
                    }
                }
            }
            if stop.load(Ordering::Relaxed) {
                break;
            }
            if proxy.send_event(Event::InkRead(batch.id, reads)).is_err() {
                return;
            }
        }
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

        pub(super) fn read_batch(&mut self, batch: &Batch, stop: &AtomicBool) -> Result<Vec<Read>, ()> {
            let mut reads = vec![Read::unsure(); batch.lines.len()];
            for start in (0..batch.lines.len()).step_by(CHUNK) {
                if stop.load(Ordering::Relaxed) {
                    return Err(());
                }
                let end = (start + CHUNK).min(batch.lines.len());
                let mut temp = TempDir::new().map_err(|_| ())?;
                let mut jobs = Vec::new();
                for (offset, line) in batch.lines[start..end].iter().enumerate() {
                    let Some(input) = line else { continue };
                    let path = temp.write_pgm(jobs.len(), input).map_err(|_| ())?;
                    let path = path.to_str().ok_or(())?.to_owned();
                    jobs.push((start + offset, path));
                }
                if jobs.is_empty() {
                    break;
                }
                let incomplete = jobs.len() < end - start;
                let paths: Vec<String> = jobs.iter().map(|(_, path)| path.clone()).collect();
                // Stringify once and refuse an oversized frame before writing,
                // so a child waiting on a bounded request cannot force one.
                let mut frame = json!({ "image_paths": paths }).to_string().into_bytes();
                if frame.len() + 1 > 4096 {
                    return Err(());
                }
                frame.push(b'\n');
                {
                    let input = self.input.as_mut().ok_or(())?;
                    input.write_all(&frame).map_err(|_| ())?;
                    input.flush().map_err(|_| ())?;
                }
                let reply = self.reply(stop)?;
                if reply.get("status").and_then(Value::as_str) != Some("ok") {
                    return Err(());
                }
                let results = reply.get("results").and_then(Value::as_array).ok_or(())?;
                if results.len() != jobs.len() {
                    return Err(());
                }
                let mut stop = false;
                for ((row, _), result) in jobs.iter().zip(results) {
                    let read = decode_row(result, self.format);
                    stop |= transcript(&read).is_none();
                    reads[*row] = read;
                }
                if stop || incomplete {
                    break;
                }
            }
            Ok(reads)
        }

        fn reply(&self, stop: &AtomicBool) -> Result<Value, ()> {
            let end = Instant::now() + Duration::from_secs(30);
            loop {
                if stop.load(Ordering::Relaxed) {
                    return Err(());
                }
                let left = end.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    return Err(());
                }
                match self.replies.recv_timeout(left.min(Duration::from_millis(100))) {
                    Ok(reply) => return Ok(reply),
                    Err(RecvTimeoutError::Timeout) => continue,
                    Err(RecvTimeoutError::Disconnected) => return Err(()),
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
}

pub(crate) use imp::Local;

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
        let read = decode_row(&row("2x+6=14"), TextFormat::Plain);
        assert_eq!(read.confidence, Confidence::Sure);
        assert_eq!(read.text.as_deref(), Some("2x+6=14"));
    }

    #[test]
    fn only_simple_braced_exponents_are_bridged() {
        assert_eq!(decode_row(&row("x^{2}=4"), TextFormat::Latex).text.as_deref(), Some("x^(2)=4"));
        assert_eq!(decode_row(&row("x^{-2}=4"), TextFormat::Latex).text.as_deref(), Some("x^(-2)=4"));
        assert_eq!(decode_row(&row("x^{+21}=4"), TextFormat::Latex).text.as_deref(), Some("x^(+21)=4"));
        assert_eq!(decode_row(&row("x^{2a}=4"), TextFormat::Latex).text.as_deref(), Some("x^{2a}=4"));
    }

    #[test]
    fn latex_format_joins_digits_split_by_spacing() {
        assert_eq!(decode_row(&row("2 x + 6 = 1 4"), TextFormat::Latex).text.as_deref(), Some("2 x + 6 = 14"));
        assert_eq!(decode_row(&row("2 x + 6 = 1 4"), TextFormat::Plain).text.as_deref(), Some("2 x + 6 = 1 4"));
        assert_eq!(decode_row(&row("x=1 or x=2"), TextFormat::Latex).text.as_deref(), Some("x=1 or x=2"));
        assert_eq!(decode_row(&row("x=1 or x=2"), TextFormat::Plain).text.as_deref(), Some("x=1 or x=2"));
        let padded = format!("{}x=4{}", " ".repeat(600), " ".repeat(600));
        assert_eq!(decode_row(&row(&padded), TextFormat::Plain), Read::unsure());
        assert_eq!(decode_row(&row(&padded), TextFormat::Latex), Read::unsure());
    }

    #[test]
    fn missing_or_weak_confidence_is_unsure() {
        let mut missing = row("x=4");
        missing.as_object_mut().unwrap().remove("symbol_confidence_available");
        assert_eq!(decode_row(&missing, TextFormat::Plain), Read::unsure());
        for confidence in [json!(false), json!(null), json!("yes")] {
            let mut value = row("x=4");
            value["symbol_confidence_available"] = confidence;
            assert_eq!(decode_row(&value, TextFormat::Plain), Read::unsure());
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
            assert_eq!(decode_row(&value, TextFormat::Plain), Read::unsure());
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

        let input = Input { format: FORMAT, width: 2, height: 2, pixels: vec![255; 4], strokes: Vec::new(), fingerprint: 1 };
        let batch = Batch { id: 7, lines: vec![Some(input), None] };
        let mut worker = super::imp::Worker::start(&executable, None, TextFormat::Plain).unwrap();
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

        let input = Input { format: FORMAT, width: 2, height: 2, pixels: vec![255; 4], strokes: Vec::new(), fingerprint: 1 };
        let batch = Batch { id: 7, lines: vec![Some(input)] };
        let mut worker = super::imp::Worker::start(&executable, None, TextFormat::Plain).unwrap();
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
        n.questions.push(Question { frame: smartnotes::draw::rect(20.0, 20.0, 500.0, 420.0), alive: true, script: None, completed: false });
        let expected = ["2x+6=14", "x=4", "x=5", "4"];
        for (row, text) in expected.iter().enumerate() {
            let y = 100.0 + row as f32 * 100.0;
            for (_, strokes) in smartnotes::hand::write(text, 40.0, y, 48.0, 7 + row as u32) {
                for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points, Nib::Ball, smartnotes::theme::INK);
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
        assert!(app.take_reader_batch().is_none());
        app.frame(1.0);
        let pending = app.take_reader_batch().expect("one settled question");
        assert_eq!(pending.lines.len(), expected.len());
        let reads = worker.read_batch(&pending, &AtomicBool::new(false)).expect("the local reader responded");
        let seen: Vec<_> = reads.iter().map(|r| transcript(r).map(|s| s.chars().filter(|c| !c.is_whitespace()).collect::<String>())).collect();
        let wanted = expected.map(|s| Some(s.to_owned()));
        assert_eq!(seen[..3], wanted[..3]);
        assert!(seen[3].as_deref().is_none_or(|s| s == "4"));
        assert!(app.finish_reader_batch(pending.id, reads));
        let note = app.note().unwrap();
        eprintln!("generated reads: {seen:?}; exact states: {:?}", note.line_states[&0]);
        let states: Vec<_> = note.lines(0).iter().map(|l| l.state).collect();
        assert_eq!(states, [State::Unread, State::Right, State::Wrong, State::Unread], "transcripts: {:?}; proof: {:?}", note.line_texts.get(&0), note.line_states.get(&0));
        assert_eq!(app.live_mark(0, 0), None);
        assert_eq!(app.live_mark(0, 1), Some(LiveMark::Check));
        assert_eq!(app.live_mark(0, 2), Some(LiveMark::Cross));
        assert_eq!(app.live_mark(0, 3), Some(LiveMark::Question));
        assert!(matches!(note.line_states[&0][2], LineState::Wrong { ref counterexample } if counterexample.values() == [('x', smartnotes::math::Rational::from_int(4))]));
    }
}
