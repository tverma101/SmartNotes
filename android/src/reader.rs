//! Android's reader transport.
//!
//! A normal build has no reader: `Reader::new` returns `None`, no thread is
//! started, and every handwritten line stays grey. The `reader-fixture`
//! feature is a test-only deterministic worker over generated ink; it never
//! ships in the ordinary APK. A worker returns transcripts only, never a
//! verdict, and the exact checker in core remains the authority.

use app::reader::{Batch, BatchSink, Read};
use std::sync::mpsc::SyncSender;

#[cfg(feature = "reader-fixture")]
use app::reader::{Fixture, LineReader};
#[cfg(feature = "reader-fixture")]
use std::sync::mpsc::{sync_channel, Receiver};
#[cfg(feature = "reader-fixture")]
use std::thread;

/// A worker handle. `send` is non-blocking and accepts one batch at a time.
pub(crate) struct Reader {
    jobs: SyncSender<Batch>,
}

impl BatchSink for Reader {
    fn send(&self, batch: Batch) -> bool {
        self.jobs.try_send(batch).is_ok()
    }
}

impl Reader {
    #[cfg(feature = "reader-fixture")]
    pub(crate) fn new(reply: impl Fn(u64, Vec<Read>) + Send + 'static) -> Option<Self> {
        let (jobs, requests) = sync_channel(1);
        thread::Builder::new()
            .name("smartnotes-reader".into())
            .spawn(move || run(fixture(), requests, reply))
            .ok()?;
        Some(Reader { jobs })
    }

    #[cfg(not(feature = "reader-fixture"))]
    pub(crate) fn new(_: impl Fn(u64, Vec<Read>) + Send + 'static) -> Option<Self> {
        None
    }
}

#[cfg(feature = "reader-fixture")]
fn run(
    mut reader: Fixture,
    jobs: Receiver<Batch>,
    reply: impl Fn(u64, Vec<Read>) + Send + 'static,
) {
    while let Ok(batch) = jobs.recv() {
        let reads = batch
            .lines
            .iter()
            .map(|line| match line {
                Some(input) => reader.read(input),
                None => Read::unsure(),
            })
            .collect();
        reply(batch.id, reads);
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
    note.questions.push(Question {
        frame: rect(20.0, 20.0, 500.0, 420.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
    });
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
