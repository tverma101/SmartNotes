//! A small, deterministic handwriting-reader benchmark.
//!
//! Fixtures are generated from the made-up pen in `hand`, never from real
//! notes. A reader's accepted transcript is scored exactly; unsure or
//! malformed output is counted separately instead of being hidden.

use crate::hand;
use crate::line_input::{build, Input};
use crate::lines::group;
use crate::model::{Item, Nib};
use crate::reader::{transcript, Confidence, Fixture, LineReader, Read};
use crate::theme::INK;
use serde::Serialize;
use std::time::Instant;

/// One generated line and the transcript it was written from.
#[derive(Clone, Debug, PartialEq)]
pub struct Sample {
    pub name: String,
    pub expected: String,
    pub input: Input,
}

/// One sample's outcome. `text` is what the reader said, even when rejected.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SampleResult {
    pub name: String,
    pub expected: String,
    pub text: Option<String>,
    pub confidence: String,
    pub accepted: bool,
    pub exact: bool,
    /// Character edits against the expected transcript, for accepted output.
    pub symbol_errors: Option<usize>,
    pub elapsed_nanos: u64,
}

/// Aggregate scoring. Accuracy is exact accepted lines over all samples;
/// rejection and calibration are reported beside it, never folded in.
#[derive(Clone, Debug, Default, PartialEq, Serialize)]
pub struct Scores {
    pub samples: usize,
    pub exact: usize,
    pub exact_accuracy: f64,
    pub accepted: usize,
    pub rejected: usize,
    pub symbol_errors: usize,
    pub mean_latency_nanos: u64,
    pub peak_memory_bytes: Option<u64>,
    pub calibration: Calibration,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize)]
pub struct Calibration {
    pub confident: usize,
    pub confident_correct: usize,
    pub confident_wrong: usize,
    pub unsure: usize,
    pub malformed: usize,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Report {
    pub reader: String,
    pub scores: Scores,
    pub results: Vec<SampleResult>,
}

/// Fixtures use only generated ink and short supported transcripts.
pub fn generated() -> Vec<Sample> {
    [
        ("add-six", "2x+6=14", 7),
        ("divide-three", "3x=9", 11),
        ("parentheses", "2(x+1)=8", 13),
        ("square", "x²=4", 17),
        ("minus", "5−3=2", 19),
        ("plain-sum", "7+2=9", 23),
    ]
    .into_iter()
    .map(|(name, text, seed)| make(name, text, seed))
    .collect()
}

fn make(name: &str, text: &str, seed: u32) -> Sample {
    let mut items = Vec::new();
    for (_, strokes) in hand::write(text, 40.0, 100.0, 48.0, seed) {
        for points in strokes {
            if !points.is_empty() {
                items.push(Item::ink(points, Nib::Ball, INK));
            }
        }
    }
    let refs: Vec<&Item> = items.iter().collect();
    let groups = group(&refs);
    assert_eq!(groups.len(), 1, "fixture {name} did not write one line");
    let input = build(&refs, &groups[0]).expect("fixture line input");
    Sample { name: name.into(), expected: text.into(), input }
}

/// A reader that returns the exact expected transcript for every fixture.
pub fn perfect(samples: &[Sample]) -> Fixture {
    let mut reader = Fixture::new();
    for sample in samples {
        reader.set(sample.input.fingerprint, Read::sure(sample.expected.clone()));
    }
    reader
}

/// Runs `reader` over `samples` and scores every accepted or rejected line.
pub fn run(samples: &[Sample], reader: &mut dyn LineReader, name: &str) -> Report {
    let format = reader.format();
    let mut results = Vec::with_capacity(samples.len());
    let mut scores = Scores::default();
    let mut elapsed_total = 0u64;
    for sample in samples {
        let started = Instant::now();
        let read = reader.read(&sample.input);
        let elapsed = started.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        elapsed_total = elapsed_total.saturating_add(elapsed);
        let accepted = transcript(&read, format);
        let text = read.text.clone();
        let exact = accepted.as_deref() == Some(sample.expected.as_str());
        let errors = accepted.as_deref().map(|t| edits(&sample.expected, t));
        scores.samples += 1;
        scores.accepted += usize::from(accepted.is_some());
        scores.rejected += usize::from(accepted.is_none());
        scores.exact += usize::from(exact);
        scores.symbol_errors += errors.unwrap_or(0);
        if accepted.is_some() {
            scores.calibration.confident += 1;
            if exact {
                scores.calibration.confident_correct += 1;
            } else {
                scores.calibration.confident_wrong += 1;
            }
        }
        if read.confidence == Confidence::Unsure {
            scores.calibration.unsure += 1;
        } else if accepted.is_none() {
            scores.calibration.malformed += 1;
        }
        results.push(SampleResult {
            name: sample.name.clone(),
            expected: sample.expected.clone(),
            text,
            confidence: match read.confidence {
                Confidence::Sure => "sure",
                Confidence::Unsure => "unsure",
            }
            .into(),
            accepted: accepted.is_some(),
            exact,
            symbol_errors: errors,
            elapsed_nanos: elapsed,
        });
    }
    scores.exact_accuracy = if samples.is_empty() { 0.0 } else { scores.exact as f64 / samples.len() as f64 };
    scores.mean_latency_nanos = if samples.is_empty() { 0 } else { elapsed_total / samples.len() as u64 };
    // Stable Rust has no portable peak-memory query. A caller may fill this in.
    scores.peak_memory_bytes = None;
    Report { reader: name.into(), scores, results }
}

/// Character-level Levenshtein distance, the symbol error count.
fn edits(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut next = vec![i + 1; b.len() + 1];
        for (j, cb) in b.iter().enumerate() {
            next[j + 1] = (prev[j] + usize::from(ca != *cb)).min(prev[j + 1] + 1).min(next[j] + 1);
        }
        prev = next;
    }
    prev[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_fixtures_are_deterministic_one_line_ink() {
        let samples = generated();
        assert_eq!(samples.len(), 6);
        assert_eq!(samples[0].expected, "2x+6=14");
        assert_eq!(samples[3].expected, "x²=4");
        for sample in &samples {
            assert!(!sample.input.pixels.is_empty());
            assert_eq!(sample.input.format, crate::line_input::FORMAT);
            assert_eq!(sample.input.width, crate::line_input::WIDTH);
        }
        assert_eq!(generated(), samples);
    }

    #[test]
    fn a_perfect_fixture_scores_every_line_exactly() {
        let samples = generated();
        let mut reader = perfect(&samples);
        let report = run(&samples, &mut reader, "fixture-perfect");
        assert_eq!(report.scores.samples, 6);
        assert_eq!(report.scores.exact, 6);
        assert_eq!(report.scores.exact_accuracy, 1.0);
        assert_eq!(report.scores.rejected, 0);
        assert_eq!(report.scores.symbol_errors, 0);
        assert_eq!(report.scores.calibration.confident, 6);
        assert_eq!(report.scores.calibration.confident_correct, 6);
        assert_eq!(report.scores.calibration.unsure, 0);
        assert!(report.results.iter().all(|r| r.exact && r.accepted));
    }

    #[test]
    fn unsure_output_is_rejected_and_kept_visible() {
        let samples = generated();
        let report = run(&samples, &mut crate::reader::Unsure, "null");
        assert_eq!(report.scores.exact, 0);
        assert_eq!(report.scores.accepted, 0);
        assert_eq!(report.scores.rejected, 6);
        assert_eq!(report.scores.calibration.unsure, 6);
        assert_eq!(report.scores.calibration.confident, 0);
        assert!(report.results.iter().all(|r| !r.accepted && !r.exact && r.symbol_errors.is_none()));
    }

    #[test]
    fn a_wrong_confident_transcript_costs_accuracy_and_symbols() {
        let samples = generated();
        let mut reader = perfect(&samples);
        reader.set(samples[0].input.fingerprint, Read::sure("2x+6=15"));
        let report = run(&samples, &mut reader, "one-wrong");
        assert_eq!(report.scores.exact, 5);
        assert_eq!(report.scores.accepted, 6);
        assert_eq!(report.scores.symbol_errors, 1);
        assert_eq!(report.scores.calibration.confident_wrong, 1);
        let first = &report.results[0];
        assert!(!first.exact);
        assert_eq!(first.text.as_deref(), Some("2x+6=15"));
        assert_eq!(first.symbol_errors, Some(1));
    }

    #[test]
    fn malformed_confident_text_is_counted_as_malformed_not_hidden() {
        struct Bad;
        impl LineReader for Bad {
            fn read(&mut self, _: &Input) -> Read {
                Read::sure("one\ntwo")
            }
        }
        let samples = generated();
        let report = run(&samples, &mut Bad, "malformed");
        assert_eq!(report.scores.rejected, 6);
        assert_eq!(report.scores.calibration.malformed, 6);
        assert_eq!(report.scores.calibration.unsure, 0);
        assert!(report.results.iter().all(|r| r.confidence == "sure" && !r.accepted));
    }

    #[test]
    fn the_json_report_separates_accuracy_from_rejection() {
        let samples = generated();
        let mut reader = perfect(&samples);
        let report = run(&samples, &mut reader, "fixture-perfect");
        let json = serde_json::to_string(&report).unwrap();
        for key in ["\"exact_accuracy\"", "\"rejected\"", "\"calibration\"", "\"confident_wrong\"", "\"peak_memory_bytes\":null"] {
            assert!(json.contains(key), "{key} missing from {json}");
        }
    }
}
