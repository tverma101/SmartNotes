#![cfg(not(target_os = "android"))]
//! The Android shell's deterministic reader fixture.
//!
//! This is not a model test: the worker checks in core and returns the
//! outcome, and the exact checker in core remains the authority. It proves
//! the worker matches exact generated ink, not row position, and that altered
//! ink is never given a transcript.

#[path = "../src/reader.rs"]
mod reader;

use app::line_input::{build, Input};
use app::lines::group;
use app::model::Note;
use app::check::LineState;
use app::reader::{Batch, BatchSink};
use std::sync::mpsc::channel;
use std::time::Duration;

fn inputs(note: &Note) -> Vec<Input> {
    let strokes: Vec<&app::model::Item> = note.in_question(0).collect();
    group(&strokes)
        .iter()
        .map(|line| build(&strokes, line).expect("generated line input"))
        .collect()
}

#[test]
fn fixture_worker_checks_only_exact_synthetic_ink() {
    let note = reader::fixture_note();
    let lines = inputs(&note);
    assert_eq!(lines.len(), 3);

    let (tx, rx) = channel();
    let worker = reader::Reader::new(
        move |id, outcome| {
            let _ = tx.send((id, outcome));
        },
        |_| {},
    )
    .expect("fixture worker");

    let batch = Batch {
        id: 7,
        lines: lines.iter().cloned().map(Some).collect(),
    };
    assert!(worker.send(batch));
    let (id, outcome) = rx
        .recv_timeout(Duration::from_secs(5))
        .expect("worker reply");
    assert_eq!(id, 7);
    assert_eq!(outcome.texts, ["2x+6=14", "2x=8", "x=4"]);
    assert_eq!(outcome.states.len(), 3);

    // Row order alone is not identity: the last line placed first must get the
    // last line's transcript, and a missing row stays unsure (grey, with no
    // transcript past it).
    let batch = Batch {
        id: 8,
        lines: vec![Some(lines[2].clone()), None],
    };
    assert!(worker.send(batch));
    let (id, outcome) = rx
        .recv_timeout(Duration::from_secs(5))
        .expect("worker reply");
    assert_eq!(id, 8);
    assert_eq!(outcome.texts, ["x=4"]);
    assert_eq!(outcome.states.len(), 2);
    assert!(matches!(outcome.states[1], LineState::Unsupported(_)));

    // Moving one stroke changes the fingerprint: that line gets no
    // transcript, so the checked prefix is empty and every row stays grey.
    let mut altered = note.clone();
    altered.items[0].shift(1.0, 0.0);
    let altered = inputs(&altered);
    assert_ne!(altered[0].fingerprint, lines[0].fingerprint);
    let batch = Batch {
        id: 9,
        lines: vec![Some(altered[0].clone()), Some(lines[1].clone())],
    };
    assert!(worker.send(batch));
    let (_, outcome) = rx
        .recv_timeout(Duration::from_secs(5))
        .expect("worker reply");
    assert!(outcome.texts.is_empty());
    assert!(outcome.states.iter().all(|s| matches!(s, LineState::Unsupported(_))));
}
