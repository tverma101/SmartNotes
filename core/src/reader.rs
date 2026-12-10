//! The boundary between a handwriting reader and the exact checker.
//!
//! A reader returns a transcript and confidence, never a verdict. Only a
//! confident, well-formed transcript reaches `check::check`; anything else is
//! grey and breaks the derivation.

use crate::check::{check, LineState};
use crate::line_input::{build, Input};
use crate::lines;
use crate::math::StepError;
use crate::model::{Item, Note};

/// A range in a transcript that the reader could not resolve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub from: usize,
    pub to: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Confidence {
    Sure,
    Unsure,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub text: Option<String>,
    pub confidence: Confidence,
    pub unreadable: Option<Span>,
}

impl Read {
    pub fn sure(text: impl Into<String>) -> Self {
        Read { text: Some(text.into()), confidence: Confidence::Sure, unreadable: None }
    }

    pub fn unsure() -> Self {
        Read { text: None, confidence: Confidence::Unsure, unreadable: None }
    }
}

/// A reader sees one bounded line and returns text it believes it saw.
pub trait LineReader {
    fn read(&mut self, line: &Input) -> Read;
}

/// A reader that never guesses. Useful until a real recognizer is fitted.
pub struct Unsure;

impl LineReader for Unsure {
    fn read(&mut self, _: &Input) -> Read {
        Read::unsure()
    }
}

/// Reads and proves every grouped line in a question. A reader's text is only
/// evidence for the checker; it never carries a right or wrong mark itself.
pub fn read_question(note: &Note, q: usize, reader: &mut dyn LineReader) -> Vec<LineState> {
    if note.questions.get(q).is_none_or(|q| !q.alive) {
        return Vec::new();
    }
    let strokes: Vec<&Item> = note.in_question(q).collect();
    let groups = lines::group(&strokes);
    if groups.is_empty() {
        return Vec::new();
    }
    let mut texts = Vec::new();
    let mut broken = groups.len();
    for (i, group) in groups.iter().enumerate() {
        let Ok(input) = build(&strokes, group) else {
            broken = i;
            break;
        };
        let read = reader.read(&input);
        let Some(text) = usable(&read) else {
            broken = i;
            break;
        };
        texts.push(text.to_string());
    }
    let mut states = if texts.is_empty() {
        Vec::new()
    } else {
        let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
        check(&refs).lines
    };
    if broken < groups.len() {
        states.push(LineState::Unsupported(StepError::Unreadable));
        while states.len() < groups.len() {
            states.push(LineState::Unsupported(StepError::NoContext));
        }
    }
    states
}

fn usable(read: &Read) -> Option<&str> {
    if read.confidence != Confidence::Sure || read.unreadable.is_some() {
        return None;
    }
    let text = read.text.as_deref()?.trim();
    (!text.is_empty() && !text.contains('\n') && !text.contains('\r')).then_some(text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::model::{Nib, Point, Question};
    use crate::theme::INK;
    use std::collections::HashMap;

    struct Mapped(HashMap<u64, Read>);

    impl LineReader for Mapped {
        fn read(&mut self, line: &Input) -> Read {
            self.0.get(&line.fingerprint).cloned().unwrap_or_else(Read::unsure)
        }
    }

    fn note() -> Note {
        let mut n = Note::blank(9, "reader", INK);
        n.questions.push(Question { frame: rect(20.0, 20.0, 400.0, 300.0), alive: true, script: None });
        for i in 0..3 {
            let y = 40.0 + i as f32 * 70.0;
            let points = vec![
                Point { x: 40.0, y, r: 2.0 },
                Point { x: 100.0, y: y - 3.0, r: 2.0 },
                Point { x: 160.0, y: y + 2.0, r: 2.0 },
            ];
            let mut item = Item::ink(points, Nib::Ball, INK);
            item.question = Some(0);
            n.items.push(item);
        }
        n
    }

    fn inputs(note: &Note) -> Vec<Input> {
        let strokes: Vec<&Item> = note.in_question(0).collect();
        lines::group(&strokes).iter().map(|g| build(&strokes, g).unwrap()).collect()
    }

    fn mapped(note: &Note, reads: &[Read]) -> Mapped {
        let mut map = HashMap::new();
        for (input, read) in inputs(note).into_iter().zip(reads) {
            map.insert(input.fingerprint, read.clone());
        }
        Mapped(map)
    }

    #[test]
    fn confident_transcripts_are_checked_exactly() {
        let n = note();
        let mut reader = mapped(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]);
        assert_eq!(
            read_question(&n, 0, &mut reader),
            [LineState::Premise, LineState::Proven, LineState::Proven]
        );
        let mut reader = mapped(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=5")]);
        assert!(matches!(read_question(&n, 0, &mut reader)[2], LineState::Wrong { .. }));
    }

    #[test]
    fn unsure_or_malformed_text_stays_grey() {
        let n = note();
        for read in [Read::unsure(), Read::sure("2x=8\nx=4"), Read::sure("  ")] {
            let mut reader = mapped(&n, &[Read::sure("2x+6=14"), read, Read::sure("x=4")]);
            let states = read_question(&n, 0, &mut reader);
            assert_eq!(states[0], LineState::Premise);
            assert_eq!(states[1], LineState::Unsupported(StepError::Unreadable));
            assert_eq!(states[2], LineState::Unsupported(StepError::NoContext));
            assert!(!states.iter().any(|s| matches!(s, LineState::Wrong { .. } | LineState::Proven)));
        }
    }

    #[test]
    fn a_null_reader_leaves_every_line_grey() {
        let n = note();
        assert!(read_question(&n, 0, &mut Unsure)
            .iter()
            .all(|s| matches!(s, LineState::Unsupported(_))));
    }

    #[test]
    fn an_unsupported_transcript_is_grey_and_breaks_the_chain() {
        let n = note();
        let mut reader = mapped(&n, &[Read::sure("x^2=2"), Read::sure("x=1.414"), Read::sure("x=2")]);
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Unsupported(StepError::NoRationalRoots));
        assert_eq!(states[1], LineState::Unsupported(StepError::NoContext));
        assert_eq!(states[2], LineState::Unsupported(StepError::NoContext));
    }

    #[test]
    fn a_reader_boundary_has_no_verdict() {
        // The only way to influence a mark is a transcript handed to the
        // checker; the reader cannot construct a LineState.
        let n = note();
        let mut reader = mapped(&n, &[Read::sure("2x+6=14"), Read::unsure(), Read::sure("x=4")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(states.iter().all(|s| !matches!(s, LineState::Wrong { .. } | LineState::Carried { .. })));
    }
}
