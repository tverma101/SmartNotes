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
        premise: None,
        scaffold: None,
        freeform: false,
        freeform_blocks: None,
        stated: Vec::new(),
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
        premise: None,
        scaffold: None,
        freeform: false,
        freeform_blocks: None,
        stated: Vec::new(),
    };
    assert!(worker.send(batch));
    let (id, outcome) = rx
        .recv_timeout(Duration::from_secs(5))
        .expect("worker reply");
    assert_eq!(id, 8);
    assert_eq!(outcome.texts, ["x=4"]);
    assert_eq!(outcome.states.len(), 2);
    assert!(matches!(outcome.states[1], LineState::Unsupported(_)));

    // Moving one stroke a long way changes the line's raster beyond the
    // template margin: that line gets no transcript, so the checked prefix
    // is empty and every row stays grey. (A whole-line shift would be a
    // replay through another camera, which the raster matcher allows;
    // moving a single stroke mangles the line itself.)
    let mut altered = note.clone();
    altered.items_mut()[0].shift(40.0, 0.0);
    let altered = inputs(&altered);
    assert_ne!(altered[0].fingerprint, lines[0].fingerprint);
    let batch = Batch {
        id: 9,
        lines: vec![Some(altered[0].clone()), Some(lines[1].clone())],
        premise: None,
        scaffold: None,
        freeform: false,
        freeform_blocks: None,
        stated: Vec::new(),
    };
    assert!(worker.send(batch));
    let (_, outcome) = rx
        .recv_timeout(Duration::from_secs(5))
        .expect("worker reply");
    assert!(outcome.texts.is_empty());
    assert!(outcome.states.iter().all(|s| matches!(s, LineState::Unsupported(_))));
}

/// The on-device replay, simulated on the host: generated strokes go in as pen
/// pointer events at screen points (through the app's camera, the way the
/// tablet delivers them), a pause releases one batch, and the Android
/// fixture worker must return the checked transcripts for that batch.
/// This is the shape of the on-device test run; it does not replace it.
#[test]
fn pen_replay_through_app_reaches_the_fixture_worker() {
    use app::app::{App, Kind, Phase, Pointer, Screen};
    use app::hand::write;
    use app::model::Question;

    let mut app = App::new(1200.0, 750.0, 2.0);
    app.new_note();
    let Screen::Note(i) = app.screen else { panic!("a note is open") };
    app.notes[i].questions.push(Question {
        frame: app::draw::rect(20.0, 20.0, 700.0, 500.0),
        alive: true,
        script: None,
        completed: false,
        formatted: false,
        premise: None,
        division: None,
        auto: false,
    });
    app.frame(0.0);
    let cam = app.scene.camera;
    let screen = |x: f32, y: f32| (x * cam.zoom + cam.x, y * cam.zoom + cam.y);

    let mut t = 0.1f64;
    let send = |app: &mut App,
                    phase: Phase,
                    page: (f32, f32),
                    t: &mut f64| {
        *t += 0.004;
        let (x, y) = screen(page.0, page.1);
        app.pointer(&Pointer {
            id: 1,
            kind: Kind::Pen,
            phase,
            x,
            y,
            pressure: 0.45,
            time: *t,
        });
    };
    for (row, text) in ["2x+6=14", "2x=8", "x=4"].iter().enumerate() {
        let y = 100.0 + row as f32 * 100.0;
        for (_, strokes) in write(text, 40.0, y, 48.0, 7 + row as u32) {
            for points in strokes.into_iter().filter(|p| !p.is_empty()) {
                send(&mut app, Phase::Down, (points[0].x, points[0].y), &mut t);
                for p in &points[1..] {
                    send(&mut app, Phase::Move, (p.x, p.y), &mut t);
                }
                let last = points[points.len() - 1];
                send(&mut app, Phase::Up, (last.x, last.y), &mut t);
            }
        }
    }
    // Rest past the read pause, one frame at a time like a real loop.
    for _ in 0..120 {
        t += 1.0 / 60.0;
        app.frame(t);
    }
    let batch = app.take_reader_batch().expect("one settled question after the pause");
    assert_eq!(batch.lines.len(), 3, "only the three written lines are grouped");
    let fps: Vec<u64> = batch.lines.iter().map(|l| l.as_ref().map_or(0, |i| i.fingerprint)).collect();
    eprintln!("replay fps={fps:x?}");

    let (tx, rx) = channel();
    let worker = reader::Reader::new(
        move |id, outcome| {
            let _ = tx.send((id, outcome));
        },
        |_| {},
    )
    .expect("fixture worker");
    assert!(worker.send(batch));
    let (id, outcome) = rx.recv_timeout(Duration::from_secs(5)).expect("worker reply");
    assert_eq!(outcome.texts, ["2x+6=14", "2x=8", "x=4"]);
    assert_eq!(outcome.states.len(), 3);
    assert!(app.apply_checked_batch(id, outcome), "reply applies to the same note and ink");
    let note = app.note().unwrap();
    assert_eq!(note.line_texts[&0], ["2x+6=14", "2x=8", "x=4"]);

    // Settled: frames stop being due.
    for _ in 0..300 {
        t += 1.0 / 60.0;
        app.frame(t);
        if app.wake().is_none() {
            break;
        }
    }
    assert!(app.wake().is_none(), "settled app goes idle, wake={:?}", app.wake());
}
