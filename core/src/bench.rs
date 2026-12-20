//! A small, deterministic handwriting-reader benchmark.
//!
//! Fixtures are generated from the made-up pen in `hand`, never from real
//! notes. A reader's accepted transcript is scored exactly; unsure or
//! malformed output is counted separately instead of being hidden.

use crate::hand;
use crate::line_input::{build, Input};
use crate::lines::group;
use crate::model::{Item, Nib, Point};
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

/// How a Calc I case's ink is produced. `Cannot` cases carry no ink: the
/// conventional glyph has no hand-glyph support, and a polyline stand-in
/// would state a different symbol, so the gap is reported, never faked.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Render {
    /// One `hand::write` string; every character has a glyph.
    Linear,
    /// Baseline segments plus raised/lowered scripts, stacked fractions,
    /// and simple drawn symbols (integral, root, infinity, arrow).
    Built,
    Cannot(&'static str),
}

/// The manually authored mathematical decision for one case. The checker
/// cross-check in the runner is reported beside it, never instead of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Oracle {
    IdentityTrue,
    IdentityFalse,
    ClaimTrue,
    ClaimFalse,
    Equation,
    ArithmeticTrue,
    ArithmeticFalse,
    /// No verdict exists without more context (for example `f` undefined).
    NoVerdict,
    /// The statement is true, but no checker lane judges it yet.
    NoLaneTrue,
}

/// One Calc I diagnostic case: generated ink (when renderable), the LaTeX a
/// reader should emit, its canonical checker spelling, and the oracle.
#[derive(Clone, Debug, PartialEq)]
pub struct CalcCase {
    pub name: &'static str,
    pub category: &'static str,
    pub render: Render,
    pub input: Option<Input>,
    pub expected_latex: &'static str,
    pub expected_canonical: &'static str,
    pub oracle: Oracle,
    /// Human witness or solution note, authored with the case.
    pub oracle_note: &'static str,
    /// True when a near-identical counterpart exists in the set, so a
    /// confident read of the wrong twin is tracked as its own failure.
    pub hard_negative: bool,
}

thread_local! {
    /// How much generated strokes are neatened, as the pen does on lift.
    static NEATEN: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}

/// [`calc_i`] with every stroke neatened at `level`, the way the pen neatens
/// a stroke as it lifts. Level 0 is [`calc_i`] itself.
pub fn calc_i_neatened(level: u8) -> Vec<CalcCase> {
    NEATEN.set(level);
    let cases = calc_i();
    NEATEN.set(0);
    cases
}

/// Width of one `hand::write` run at `size` under `seed`, in page units.
fn measure(s: &str, size: f32, seed: u32) -> f32 {
    let mut lo = f32::INFINITY;
    let mut hi = f32::NEG_INFINITY;
    for (_, strokes) in hand::write(s, 0.0, 0.0, size, seed) {
        for stroke in strokes {
            for p in stroke {
                lo = lo.min(p.x);
                hi = hi.max(p.x);
            }
        }
    }
    if hi.is_finite() { hi - lo } else { 0.0 }
}

/// Accumulates one generated line from hand segments and drawn strokes.
struct Builder {
    strokes: Vec<Vec<Point>>,
    seed: u32,
}

impl Builder {
    fn new(seed: u32) -> Builder {
        Builder { strokes: Vec::new(), seed: seed | 1 }
    }

    fn fresh(&mut self) -> u32 {
        self.seed = self.seed.wrapping_add(0x9e37_79b9) | 1;
        self.seed
    }

    /// Writes `s` with its baseline at `y`; returns the next pen x.
    fn text(&mut self, s: &str, x: f32, y: f32, size: f32) -> f32 {
        let seed = self.fresh();
        self.text_seeded(s, x, y, size, seed)
    }

    fn text_seeded(&mut self, s: &str, x: f32, y: f32, size: f32, seed: u32) -> f32 {
        let mut next = x;
        for (c, strokes) in hand::write(s, x, y, size, seed) {
            for (i, mut stroke) in strokes.into_iter().enumerate() {
                // The made-up pen floats i/j dots about a quarter size
                // above the stem, farther than a hand dot sits; lowered
                // onto the stem top the line groups as written.
                if matches!(c, 'i' | 'j') && i == 1 {
                    for p in &mut stroke {
                        p.y += 0.27 * size;
                    }
                }
                if !stroke.is_empty() {
                    next = next.max(stroke.iter().map(|p| p.x).fold(f32::NEG_INFINITY, f32::max));
                    self.strokes.push(stroke);
                }
            }
        }
        next + 0.1 * size
    }

    /// A raised script starting at `x`; returns the next pen x.
    fn sup(&mut self, s: &str, x: f32, baseline: f32, size: f32) -> f32 {
        self.text(s, x, baseline - 0.58 * size, size * 0.62)
    }

    /// A lowered script starting at `x`; returns the next pen x.
    fn sub(&mut self, s: &str, x: f32, baseline: f32, size: f32) -> f32 {
        self.text(s, x, baseline + 0.42 * size, size * 0.62)
    }

    /// One polyline stroke through relative `(rx, ry)` points in a box of
    /// `size` whose baseline-right corner sits at `(x, y)`.
    fn drawn(&mut self, rel: &[(f32, f32)], x: f32, y: f32, size: f32, r: f32) {
        let pts: Vec<Point> = rel
            .iter()
            .map(|&(rx, ry)| Point { x: x + rx * size, y: y - (1.0 - ry) * size, r })
            .collect();
        self.strokes.push(pts);
    }

    /// A rightward arrow whose shaft sits `0.38 * size` above baseline.
    fn arrow(&mut self, x: f32, y: f32, size: f32) -> f32 {
        let my = y - 0.38 * size;
        self.strokes.push(vec![
            Point { x, y: my, r: 1.6 },
            Point { x: x + 0.85 * size, y: my, r: 1.6 },
        ]);
        self.strokes.push(vec![
            Point { x: x + 0.6 * size, y: my - 0.18 * size, r: 1.6 },
            Point { x: x + 0.88 * size, y: my, r: 1.6 },
            Point { x: x + 0.6 * size, y: my + 0.18 * size, r: 1.6 },
        ]);
        x + size
    }

    /// The integral sign: one S stroke with entry and exit hooks. The top
    /// hook ends right, the stroke sweeps left, inflects, bulges right low,
    /// and the bottom hook ends left, as a hand-drawn integral does. (An
    /// earlier stand-in ran from upper right to lower right through a left
    /// bulge only, which is a parenthesis curve, not an integral.)
    fn integral(&mut self, x: f32, y: f32, size: f32) -> f32 {
        self.drawn(
            &[
                (0.66, 0.0),
                (0.5, 0.05),
                (0.36, 0.16),
                (0.28, 0.34),
                (0.3, 0.52),
                (0.42, 0.68),
                (0.58, 0.8),
                (0.62, 0.9),
                (0.5, 0.98),
                (0.34, 1.0),
            ],
            x,
            y,
            size,
            1.6,
        );
        x + 0.72 * size
    }

    /// Infinity: one lemniscate loop sampled as a single stroke.
    fn infinity(&mut self, x: f32, y: f32, size: f32) -> f32 {
        let mut pts = Vec::new();
        for k in 0..28 {
            let t = k as f32 / 28.0 * std::f32::consts::TAU;
            let (sn, cs) = t.sin_cos();
            pts.push(Point {
                x: x + (0.32 + 0.3 * sn) * size,
                y: y - (0.62 - 0.2 * sn * cs) * size,
                r: 1.6,
            });
        }
        self.strokes.push(pts);
        x + 0.66 * size
    }

    /// Height of `s` above its baseline at `size` under `seed`.
    fn above(s: &str, size: f32, seed: u32) -> f32 {
        let mut top = 0.0f32;
        for (_, strokes) in hand::write(s, 0.0, 0.0, size, seed) {
            for stroke in strokes {
                for p in stroke {
                    top = top.min(p.y);
                }
            }
        }
        -top
    }

    /// A stacked fraction. `num` and `den` are baseline texts at fraction
    /// size; returns the next pen x past the bar.
    fn frac(&mut self, num: &str, den: &str, x: f32, baseline: f32, size: f32) -> f32 {
        let fs = size * 0.72;
        let bar_y = baseline - 0.36 * size;
        let (nseed_w, dseed_w) = (self.seed.wrapping_add(11), self.seed.wrapping_add(23));
        let nw = measure(num, fs, nseed_w);
        let dw = measure(den, fs, dseed_w);
        let w = nw.max(dw) + 0.34 * size;
        let nx = x + (w - measure(num, fs, nseed_w)) / 2.0;
        self.text_seeded(num, nx, bar_y - 0.1 * size, fs, nseed_w);
        let dx = x + (w - measure(den, fs, dseed_w)) / 2.0;
        // Place the denominator by its measured top, a small gap under
        // the bar, so short glyphs (x-height letters) stay with the bar.
        let den_baseline = bar_y + 0.14 * fs + Self::above(den, fs, dseed_w);
        self.text_seeded(den, dx, den_baseline, fs, dseed_w);
        self.strokes.push(vec![
            Point { x, y: bar_y, r: 1.8 },
            Point { x: x + w, y: bar_y, r: 1.8 },
        ]);
        x + w + 0.08 * size
    }

    fn finish(self, name: &str) -> Input {
        let items: Vec<Item> = self
            .strokes
            .into_iter()
            .filter(|p| !p.is_empty())
            .map(|points| Item::ink(crate::neaten::neaten(&points, NEATEN.get()), Nib::Ball, INK))
            .collect();
        let refs: Vec<&Item> = items.iter().collect();
        let groups = group(&refs);
        assert_eq!(groups.len(), 1, "calc case {name} did not write one line");
        build(&refs, &groups[0]).expect("calc case line input")
    }
}

/// The Calc I qualification set: generated ink only, with manually
/// authored LaTeX, canonical spellings, and mathematical oracles. Ink is
/// deterministic for a fixed seed, like [`generated`].
pub fn calc_i() -> Vec<CalcCase> {
    const X0: f32 = 40.0;
    const Y0: f32 = 118.0;
    const S: f32 = 48.0;
    fn lin(name: &'static str, text: &str, seed: u32) -> Input {
        let mut b = Builder::new(seed);
        b.text(text, X0, Y0, S);
        b.finish(name)
    }
    fn case(
        name: &'static str,
        category: &'static str,
        render: Render,
        input: Option<Input>,
        (expected_latex, expected_canonical): (&'static str, &'static str),
        (oracle, oracle_note): (Oracle, &'static str),
        hard_negative: bool,
    ) -> CalcCase {
        CalcCase { name, category, render, input, expected_latex, expected_canonical, oracle, oracle_note, hard_negative }
    }
    let mut seed = 1000u32;
    let mut next_seed = move || {
        seed += 101;
        seed
    };
    let mut cases: Vec<CalcCase> = Vec::new();

    cases.push(case(
        "alg-frac-slash", "algebra", Render::Linear,
        Some(lin("alg-frac-slash", "x/2=3", next_seed())),
        ("x/2=3", "x/2=3"), (Oracle::Equation, "x = 6"), false,
    ));
    cases.push(case(
        "alg-square", "algebra", Render::Linear,
        Some(lin("alg-square", "x²=9", next_seed())),
        (r"x^{2}=9", "x^(2)=9"), (Oracle::Equation, "x = 3 or x = -3"), false,
    ));
    {
        let name = "alg-power3";
        let mut b = Builder::new(next_seed());
        let cx = b.text("x", X0, Y0, S);
        let cx = b.sup("3", cx, Y0, S);
        b.text("=8", cx, Y0, S);
        cases.push(case(name, "algebra", Render::Built, Some(b.finish(name)), (r"x^{3}=8", "x^(3)=8"), (Oracle::Equation, "x = 2"), true));
    }
    {
        let name = "alg-power-neg1";
        let mut b = Builder::new(next_seed());
        let cx = b.text("x", X0, Y0, S);
        let cx = b.sup("−1", cx, Y0, S);
        b.text("=2", cx, Y0, S);
        cases.push(case(name, "algebra", Render::Built, Some(b.finish(name)), (r"x^{-1}=2", "x^(-1)=2"), (Oracle::Equation, "x = 1/2"), true));
    }
    {
        let name = "alg-frac-stack";
        let mut b = Builder::new(next_seed());
        let cx = b.frac("x+1", "2", X0, Y0, S);
        b.text("=4", cx, Y0, S);
        cases.push(case(name, "algebra", Render::Built, Some(b.finish(name)), (r"\frac{x+1}{2}=4", "(x+1)/(2)=4"), (Oracle::Equation, "x = 7"), false));
    }
    cases.push(case(
        "alg-minus-true", "algebra", Render::Linear,
        Some(lin("alg-minus-true", "5−3=2", next_seed())),
        ("5-3=2", "5-3=2"), (Oracle::ArithmeticTrue, "5 - 3 = 2"), true,
    ));
    cases.push(case(
        "alg-plus-false", "algebra", Render::Linear,
        Some(lin("alg-plus-false", "5+3=2", next_seed())),
        ("5+3=2", "5+3=2"), (Oracle::ArithmeticFalse, "5 + 3 = 8, not 2"), true,
    ));
    {
        let name = "pre-sqrt";
        let mut b = Builder::new(next_seed());
        b.drawn(&[(0.02, 0.55), (0.24, 0.98), (0.44, 0.3), (0.56, 0.16), (1.02, 0.16)], X0, Y0, S, 1.6);
        let cx = b.text("x", X0 + 0.6 * S, Y0 - 0.14 * S, S * 0.78);
        b.text("=3", cx, Y0, S);
        cases.push(case(name, "precalc", Render::Built, Some(b.finish(name)), (r"\sqrt{x}=3", "sqrt(x)=3"), (Oracle::Equation, "x = 9"), false));
    }
    cases.push(case(
        "pre-ln", "precalc", Render::Linear,
        Some(lin("pre-ln", "ln(x)=1", next_seed())),
        (r"\ln(x)=1", "ln(x)=1"), (Oracle::Equation, "x = e"), false,
    ));
    {
        let name = "pre-log2";
        let mut b = Builder::new(next_seed());
        let cx = b.text("log", X0, Y0, S);
        let cx = b.sub("2", cx, Y0, S);
        b.text("(x)=3", cx, Y0, S);
        cases.push(case(name, "precalc", Render::Built, Some(b.finish(name)), (r"\log_{2}(x)=3", "log_(2)(x)=3"), (Oracle::Equation, "x = 8"), false));
    }
    cases.push(case(
        "pre-exp", "precalc", Render::Linear,
        Some(lin("pre-exp", "exp(x)=1", next_seed())),
        (r"\exp(x)=1", "exp(x)=1"), (Oracle::Equation, "x = 0"), false,
    ));
    cases.push(case(
        "trig-sin-eq", "trig", Render::Linear,
        Some(lin("trig-sin-eq", "sin(x)=0", next_seed())),
        (r"\sin(x)=0", "sin(x)=0"), (Oracle::Equation, "x = k*pi for integer k"), true,
    ));
    cases.push(case(
        "trig-cos-eq", "trig", Render::Linear,
        Some(lin("trig-cos-eq", "cos(x)=1", next_seed())),
        (r"\cos(x)=1", "cos(x)=1"), (Oracle::Equation, "x = 2*k*pi for integer k"), true,
    ));
    {
        let name = "trig-ident-true";
        let mut b = Builder::new(next_seed());
        let cx = b.text("sin", X0, Y0, S);
        let cx = b.sup("2", cx, Y0, S);
        let cx = b.text("(x)", cx, Y0, S);
        let cx = b.text("+", cx, Y0, S);
        let cx = b.text("cos", cx, Y0, S);
        let cx = b.sup("2", cx, Y0, S);
        let cx = b.text("(x)", cx, Y0, S);
        b.text("=1", cx, Y0, S);
        cases.push(case(name, "trig", Render::Built, Some(b.finish(name)), (r"\sin^{2}(x)+\cos^{2}(x)=1", "sin(x)^(2)+cos(x)^(2)=1"), (Oracle::IdentityTrue, "sin^2 + cos^2 is 1 for every x"), true));
    }
    cases.push(case(
        "trig-ident-false", "trig", Render::Linear,
        Some(lin("trig-ident-false", "sin(x)+cos(x)=1", next_seed())),
        (r"\sin(x)+\cos(x)=1", "sin(x)+cos(x)=1"), (Oracle::IdentityFalse, "witness x = pi: 0 + (-1) = -1, not 1"), true,
    ));
    /// `lim` with a lowered `x`, drawn arrow, and value, then `rest`.
    fn lim_head(b: &mut Builder, value: &str, rest: &str) -> f32 {
        let cx = b.text("lim", X0, Y0, S);
        let cx = b.sub("x", cx, Y0, S);
        let cx = b.arrow(cx, Y0 + 0.42 * S, S * 0.62) + 0.08 * S;
        let cx = b.text(value, cx, Y0 + 0.42 * S, S * 0.62);
        b.text(rest, cx, Y0, S)
    }
    {
        let name = "lim-poly";
        let mut b = Builder::new(next_seed());
        lim_head(&mut b, "2", "(3x+1)=7");
        cases.push(case(name, "limits", Render::Built, Some(b.finish(name)), (r"\lim_{x\to2}(3x+1)=7", "lim_{x->2}(3x+1)=7"), (Oracle::ClaimTrue, "3x+1 at x=2 is 7"), true));
    }
    {
        let name = "lim-poly-wrong";
        let mut b = Builder::new(next_seed());
        lim_head(&mut b, "2", "(3x+1)=8");
        cases.push(case(name, "limits", Render::Built, Some(b.finish(name)), (r"\lim_{x\to2}(3x+1)=8", "lim_{x->2}(3x+1)=8"), (Oracle::ClaimFalse, "actual limit is 7, not 8"), true));
    }
    {
        let name = "lim-frac";
        let mut b = Builder::new(next_seed());
        let cx = b.text("lim", X0, Y0, S);
        let cx = b.sub("x", cx, Y0, S);
        let cx = b.arrow(cx, Y0 + 0.42 * S, S * 0.62) + 0.08 * S;
        let cx = b.text("1", cx, Y0 + 0.42 * S, S * 0.62);
        let cx = b.frac("x²−1", "x−1", cx, Y0, S);
        b.text("=2", cx, Y0, S);
        cases.push(case(name, "limits", Render::Built, Some(b.finish(name)), (r"\lim_{x\to1}\frac{x^{2}-1}{x-1}=2", "lim_{x->1}(x^(2)-1)/(x-1)=2"), (Oracle::ClaimTrue, "(x^2-1)/(x-1) = x+1 near 1, limit 2"), false));
    }
    {
        let name = "lim-inf";
        let mut b = Builder::new(next_seed());
        let cx = b.text("lim", X0, Y0, S);
        let cx = b.sub("x", cx, Y0, S);
        let cx = b.arrow(cx, Y0 + 0.42 * S, S * 0.62) + 0.08 * S;
        let cx = b.infinity(cx, Y0 + 0.42 * S, S * 0.62) + 0.08 * S;
        let cx = b.frac("1", "x", cx, Y0, S);
        b.text("=0", cx, Y0, S);
        cases.push(case(name, "limits", Render::Built, Some(b.finish(name)), (r"\lim_{x\to\infty}\frac{1}{x}=0", "lim_{x->inf}(1)/(x)=0"), (Oracle::ClaimTrue, "1/x tends to 0 at infinity"), false));
    }
    {
        let name = "der-poly";
        let mut b = Builder::new(next_seed());
        let cx = b.frac("d", "dx", X0, Y0, S);
        let cx = b.text("(x", cx, Y0, S);
        let cx = b.sup("2", cx, Y0, S);
        let cx = b.text(")", cx, Y0, S);
        b.text("=2x", cx, Y0, S);
        cases.push(case(name, "derivatives", Render::Built, Some(b.finish(name)), (r"\frac{d}{dx}(x^{2})=2x", "((d)/(dx)) (x^(2))=2x"), (Oracle::ClaimTrue, "derivative of x^2 is 2x"), true));
    }
    {
        let name = "der-poly-wrong";
        let mut b = Builder::new(next_seed());
        let cx = b.frac("d", "dx", X0, Y0, S);
        let cx = b.text("(x", cx, Y0, S);
        let cx = b.sup("2", cx, Y0, S);
        let cx = b.text(")", cx, Y0, S);
        b.text("=x", cx, Y0, S);
        cases.push(case(name, "derivatives", Render::Built, Some(b.finish(name)), (r"\frac{d}{dx}(x^{2})=x", "((d)/(dx)) (x^(2))=x"), (Oracle::ClaimFalse, "actual derivative is 2x; at x=1 slopes are 2 and 1"), true));
    }
    {
        let name = "der-sin";
        let mut b = Builder::new(next_seed());
        let cx = b.frac("d", "dx", X0, Y0, S);
        let cx = b.text("(sin(x))", cx, Y0, S);
        b.text("=cos(x)", cx, Y0, S);
        cases.push(case(name, "derivatives", Render::Built, Some(b.finish(name)), (r"\frac{d}{dx}(\sin(x))=\cos(x)", "((d)/(dx)) (sin(x))=cos(x)"), (Oracle::ClaimTrue, "derivative of sin is cos"), false));
    }
    cases.push(case(
        "der-prime", "derivatives", Render::Linear,
        Some(lin("der-prime", "f'(x)=2x", next_seed())),
        ("f'(x)=2x", "f'(x)=2x"), (Oracle::NoVerdict, "f is undefined, so no verdict exists"), false,
    ));
    /// Drawn integral with stacked-free bounds, then the integrand tail.
    fn int_head(b: &mut Builder) -> f32 {
        let ix = b.integral(X0, Y0, S);
        let lo = b.sub("0", ix, Y0, S);
        let hi = b.sup("1", ix, Y0, S);
        lo.max(hi)
    }
    {
        let name = "int-definite";
        let mut b = Builder::new(next_seed());
        let cx = int_head(&mut b);
        let cx = b.text("x", cx, Y0, S);
        let cx = b.text("dx", cx, Y0, S);
        let cx = b.text("=", cx, Y0, S);
        b.frac("1", "2", cx, Y0, S);
        cases.push(case(name, "integrals", Render::Built, Some(b.finish(name)), (r"\int_{0}^{1}x\,dx=\frac{1}{2}", "int_0^1 x dx=(1)/(2)"), (Oracle::ClaimTrue, "integral of x from 0 to 1 is 1/2"), true));
    }
    {
        let name = "int-definite-wrong";
        let mut b = Builder::new(next_seed());
        let cx = int_head(&mut b);
        let cx = b.text("x", cx, Y0, S);
        let cx = b.text("dx", cx, Y0, S);
        b.text("=1", cx, Y0, S);
        cases.push(case(name, "integrals", Render::Built, Some(b.finish(name)), (r"\int_{0}^{1}x\,dx=1", "int_0^1 x dx=1"), (Oracle::ClaimFalse, "actual value is 1/2, not 1"), true));
    }
    {
        let name = "int-antideriv";
        let mut b = Builder::new(next_seed());
        let ix = b.integral(X0, Y0, S);
        let cx = b.text("cos(x)", ix, Y0, S);
        let cx = b.text("dx", cx, Y0, S);
        let cx = b.text("=", cx, Y0, S);
        b.text("sin(x)", cx, Y0, S);
        cases.push(case(name, "integrals", Render::Built, Some(b.finish(name)), (r"\int \cos(x)\,dx=\sin(x)", "int cos(x) dx=sin(x)"), (Oracle::ClaimTrue, "an antiderivative of cos is sin"), false));
    }
    cases.push(case(
        "cannot-partial", "derivatives", Render::Cannot("no partial-sign glyph in hand"),
        None, (r"\frac{\partial}{\partial x}(x^{2})=2x", "(∂)/(∂ x)(x^(2))=2x"), (Oracle::NoLaneTrue, "derivative of x^2 is 2x; no hand glyph and no checker lane"), false,
    ));
    cases.push(case(
        "cannot-prod", "series", Render::Cannot("no product-sign glyph in hand; the pi glyph is a different symbol"),
        None, (r"\prod_{n=1}^{3}n=6", "prod_{n=1}^{3}n=6"), (Oracle::NoLaneTrue, "1*2*3 = 6; no hand glyph and no checker lane"), false,
    ));
    cases.push(case(
        "cannot-iint", "integrals", Render::Cannot("no double-integral glyph in hand"),
        None, (r"\iint_{0}^{1}x\,dx\,dy=\frac{1}{2}", "iint_0^(1)x dx dy=(1)/(2)"), (Oracle::NoLaneTrue, "double integral of x over the unit square is 1/2; no hand glyph and no checker lane"), false,
    ));
    cases
}

/// Diagnostic bars for this qualification pass. They are chosen here, in
/// the open, so a run either clears them or names the blocker; they are
/// not product claims about any device.
pub const QUAL_COVERAGE_MIN: f64 = 0.80;
pub const QUAL_P95_MAX_NANOS: u64 = 1_000_000_000;

/// One reader observation for one case, as collected by a runner. `raw`
/// is the recognizer text before translation; `canonical` is that text
/// under the reader's declared format, when translation accepts it.
#[derive(Clone, Debug, Default, PartialEq, Serialize)]
pub struct CalcObs {
    pub name: String,
    pub raw: Option<String>,
    pub canonical: Option<String>,
    /// Why the reader stayed grey, when it did (`LowConfidence`,
    /// `CanonicalRefused` when translation alone refused, and so on).
    pub why: Option<String>,
    pub min_p: Option<f64>,
    pub elapsed_nanos: u64,
    /// Short checker state label for the canonical text, when checked.
    pub checker_state: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CalcCaseResult {
    pub name: String,
    pub category: String,
    pub render: String,
    pub expected_latex: String,
    pub expected_canonical: String,
    pub oracle: String,
    pub oracle_note: String,
    pub hard_negative: bool,
    pub raw: Option<String>,
    pub canonical: Option<String>,
    pub why: Option<String>,
    pub min_p: Option<f64>,
    pub elapsed_nanos: u64,
    pub exact_raw: bool,
    pub exact_canonical: bool,
    pub accepted: bool,
    pub confident_wrong: bool,
    pub abstained: bool,
    pub symbol_errors: Option<usize>,
    pub checker_state: Option<String>,
    pub checker_agree: Option<bool>,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize)]
pub struct CategoryScores {
    pub ink: usize,
    pub canonical_exact: usize,
    pub accepted: usize,
    pub confident_wrong: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize)]
pub struct CalcScores {
    pub total: usize,
    pub ink: usize,
    pub cannot: usize,
    pub raw_exact: usize,
    pub canonical_exact: usize,
    pub canonical_coverage: f64,
    pub accepted: usize,
    pub abstained: usize,
    pub confident_wrong: usize,
    pub hard_negative_total: usize,
    pub hard_negative_confident_wrong: usize,
    pub symbol_errors: usize,
    pub checker_agree: usize,
    pub checker_disagree: usize,
    pub mean_latency_nanos: u64,
    pub p50_latency_nanos: u64,
    pub p95_latency_nanos: u64,
    pub max_latency_nanos: u64,
    pub abstain_reasons: std::collections::BTreeMap<String, usize>,
    pub categories: std::collections::BTreeMap<String, CategoryScores>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CalcGates {
    pub coverage_min: f64,
    pub p95_max_nanos: u64,
    pub coverage_pass: bool,
    pub hard_negative_pass: bool,
    pub latency_pass: bool,
    pub go: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CalcReport {
    pub reader: String,
    pub bundle_digest_prefix: Option<String>,
    pub runtime_version: Option<String>,
    pub scores: CalcScores,
    pub gates: CalcGates,
    pub results: Vec<CalcCaseResult>,
}

fn render_label(render: Render) -> String {
    match render {
        Render::Linear => "linear".to_string(),
        Render::Built => "built".to_string(),
        Render::Cannot(why) => format!("cannot:{why}"),
    }
}

fn oracle_label(oracle: Oracle) -> &'static str {
    match oracle {
        Oracle::IdentityTrue => "identity-true",
        Oracle::IdentityFalse => "identity-false",
        Oracle::ClaimTrue => "claim-true",
        Oracle::ClaimFalse => "claim-false",
        Oracle::Equation => "equation",
        Oracle::ArithmeticTrue => "arithmetic-true",
        Oracle::ArithmeticFalse => "arithmetic-false",
        Oracle::NoVerdict => "no-verdict",
        Oracle::NoLaneTrue => "no-lane-true",
    }
}

/// Whether a checker state label agrees with the manual oracle. Only
/// meaningful when the canonical text was exact; callers pass `None`
/// otherwise.
fn checker_agrees(oracle: Oracle, state: &str) -> bool {
    let proven = !matches!(state, "premise" | "wrong" | "unsupported" | "other");
    match oracle {
        Oracle::IdentityTrue | Oracle::ClaimTrue | Oracle::ArithmeticTrue => proven,
        Oracle::IdentityFalse | Oracle::ClaimFalse | Oracle::ArithmeticFalse => state == "wrong",
        Oracle::Equation => state == "premise" || proven,
        Oracle::NoVerdict | Oracle::NoLaneTrue => state == "unsupported" || state == "premise",
    }
}

/// Nearest-rank percentile over ascending samples; empty input is 0.
pub fn nanos_percentile(sorted: &[u64], pct: f64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let rank = (pct.clamp(0.0, 1.0) * sorted.len() as f64).ceil() as usize;
    sorted[rank.max(1).min(sorted.len()) - 1]
}

/// Whether a read's canonical text is the expected line. Readers have no
/// space token, so a read that differs only in spaces (`xdx` for `x dx`)
/// is the same line when the checker gives both spellings the same state.
/// A space the checker reads as meaning, such as the one around a joining
/// `or`, keeps the spellings apart.
fn same_line(expected: &str, read: &str) -> bool {
    if read == expected {
        return true;
    }
    let bare = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
    bare(expected) == bare(read)
        && crate::check::check(&[expected]).lines == crate::check::check(&[read]).lines
}

/// Scores collected observations against their cases. Pure: a runner
/// supplies timing and checker labels, this function only counts.
pub fn score_calc(reader: &str, cases: &[CalcCase], obs: &[CalcObs]) -> CalcReport {
    let by_name: std::collections::HashMap<&str, &CalcObs> =
        obs.iter().map(|o| (o.name.as_str(), o)).collect();
    let mut scores = CalcScores::default();
    let mut results = Vec::with_capacity(cases.len());
    let mut latencies: Vec<u64> = Vec::new();
    for case in cases {
        scores.total += 1;
        let (Render::Linear | Render::Built) = case.render else {
            scores.cannot += 1;
            results.push(CalcCaseResult {
                name: case.name.into(),
                category: case.category.into(),
                render: render_label(case.render),
                expected_latex: case.expected_latex.into(),
                expected_canonical: case.expected_canonical.into(),
                oracle: oracle_label(case.oracle).into(),
                oracle_note: case.oracle_note.into(),
                hard_negative: case.hard_negative,
                raw: None,
                canonical: None,
                why: Some("cannot-render".into()),
                min_p: None,
                elapsed_nanos: 0,
                exact_raw: false,
                exact_canonical: false,
                accepted: false,
                confident_wrong: false,
                abstained: false,
                symbol_errors: None,
                checker_state: None,
                checker_agree: None,
            });
            continue;
        };
        scores.ink += 1;
        if case.hard_negative {
            scores.hard_negative_total += 1;
        }
        let cat = scores.categories.entry(case.category.into()).or_default();
        cat.ink += 1;
        let o = by_name.get(case.name).copied();
        let raw = o.and_then(|o| o.raw.clone());
        let canonical = o.and_then(|o| o.canonical.clone());
        let exact_raw = raw.as_deref() == Some(case.expected_latex);
        let exact_canonical = canonical.as_deref().is_some_and(|t| same_line(case.expected_canonical, t));
        let accepted = canonical.is_some();
        let confident_wrong = accepted && !exact_canonical;
        let abstained = !accepted;
        let errors = canonical
            .as_deref()
            .map(|t| if exact_canonical { 0 } else { edits(case.expected_canonical, t) });
        scores.raw_exact += usize::from(exact_raw);
        scores.canonical_exact += usize::from(exact_canonical);
        scores.accepted += usize::from(accepted);
        scores.abstained += usize::from(abstained);
        scores.confident_wrong += usize::from(confident_wrong);
        if case.hard_negative && confident_wrong {
            scores.hard_negative_confident_wrong += 1;
        }
        scores.symbol_errors += errors.unwrap_or(0);
        cat.canonical_exact += usize::from(exact_canonical);
        cat.accepted += usize::from(accepted);
        cat.confident_wrong += usize::from(confident_wrong);
        let elapsed = o.map_or(0, |o| o.elapsed_nanos);
        if o.is_some() {
            latencies.push(elapsed);
        }
        let why = if accepted {
            None
        } else {
            let w = o.and_then(|o| o.why.clone()).unwrap_or_else(|| {
                if raw.is_some() { "CanonicalRefused".into() } else { "NoText".into() }
            });
            *scores.abstain_reasons.entry(w.clone()).or_default() += 1;
            Some(w)
        };
        let checker_state = o.and_then(|o| o.checker_state.clone());
        let checker_agree = match (&checker_state, exact_canonical) {
            (Some(state), true) => Some(checker_agrees(case.oracle, state)),
            _ => None,
        };
        match checker_agree {
            Some(true) => scores.checker_agree += 1,
            Some(false) => scores.checker_disagree += 1,
            None => {}
        }
        results.push(CalcCaseResult {
            name: case.name.into(),
            category: case.category.into(),
            render: render_label(case.render),
            expected_latex: case.expected_latex.into(),
            expected_canonical: case.expected_canonical.into(),
            oracle: oracle_label(case.oracle).into(),
            oracle_note: case.oracle_note.into(),
            hard_negative: case.hard_negative,
            raw,
            canonical,
            why,
            min_p: o.and_then(|o| o.min_p),
            elapsed_nanos: elapsed,
            exact_raw,
            exact_canonical,
            accepted,
            confident_wrong,
            abstained,
            symbol_errors: errors,
            checker_state,
            checker_agree,
        });
    }
    scores.canonical_coverage = if scores.ink == 0 { 0.0 } else { scores.canonical_exact as f64 / scores.ink as f64 };
    latencies.sort_unstable();
    if !latencies.is_empty() {
        scores.mean_latency_nanos = latencies.iter().sum::<u64>() / latencies.len() as u64;
        scores.p50_latency_nanos = nanos_percentile(&latencies, 0.50);
        scores.p95_latency_nanos = nanos_percentile(&latencies, 0.95);
        scores.max_latency_nanos = *latencies.last().unwrap();
    }
    let gates = CalcGates {
        coverage_min: QUAL_COVERAGE_MIN,
        p95_max_nanos: QUAL_P95_MAX_NANOS,
        coverage_pass: scores.canonical_coverage >= QUAL_COVERAGE_MIN,
        hard_negative_pass: scores.hard_negative_confident_wrong == 0,
        latency_pass: scores.p95_latency_nanos <= QUAL_P95_MAX_NANOS,
        go: false,
    };
    let go = gates.coverage_pass && gates.hard_negative_pass && gates.latency_pass;
    CalcReport {
        reader: reader.into(),
        bundle_digest_prefix: None,
        runtime_version: None,
        scores,
        gates: CalcGates { go, ..gates },
        results,
    }
}

/// One line of a scoped derivation: generated ink (absent only for the
/// blank negative), with the checker-canonical text it was written from.
#[derive(Clone, Debug, PartialEq)]
pub struct ScopedLine {
    pub name: String,
    pub input: Option<Input>,
    pub expected_canonical: String,
}

/// A boxed multi-step derivation in the first-release scope (linear and
/// factorable-quadratic algebra), or one hard negative that must stay
/// grey. The mathematical oracle is not stored: a runner derives it by
/// running the exact checker on the true canonical texts, so the oracle
/// can never drift from the shipped checker.
#[derive(Clone, Debug, PartialEq)]
pub struct ScopedDerivation {
    pub name: String,
    pub negative: bool,
    pub lines: Vec<ScopedLine>,
}

/// Declared gates for the scoped generated set (see
/// `docs/reader-qualification.md`). Chosen before the qualification run;
/// a run either clears them or names the blocker.
pub const QUAL_SCOPED_EXACT_MIN: f64 = 0.80;
/// Upper end of the 95% Wilson interval for the incorrect-coloured-verdict
/// rate must stay at or below this bound.
pub const QUAL_COLOURED_UPPER_MAX: f64 = 0.02;

/// The 95% Wilson score interval for `k` events in `n` trials. With zero
/// events the upper end is `z^2 / (n + z^2)`, so bounding a rate at 2%
/// with no observed event needs at least 189 trials.
pub fn wilson_interval(k: usize, n: usize) -> (f64, f64) {
    if n == 0 {
        return (0.0, 1.0);
    }
    let z = 1.959_964f64;
    let (k, n) = (k as f64, n as f64);
    let p = k / n;
    let denom = 1.0 + z * z / n;
    let centre = (p + z * z / (2.0 * n)) / denom;
    let half = z * (p * (1.0 - p) / n + z * z / (4.0 * n * n)).sqrt() / denom;
    ((centre - half).clamp(0.0, 1.0), (centre + half).clamp(0.0, 1.0))
}

fn scoped_canonical(glyph_text: &str) -> String {
    glyph_text.replace('−', "-").replace('²', "^(2)")
}

fn scoped_line(template: &str, variant: usize, idx: usize, glyph_text: &str, seed: u32, size: f32) -> ScopedLine {
    let name = format!("{template}-{variant}/L{}.{}", idx + 1, glyph_text);
    let mut b = Builder::new(seed);
    b.text(glyph_text, 40.0, 118.0, size);
    ScopedLine { name: name.clone(), input: Some(b.finish(&name)), expected_canonical: scoped_canonical(glyph_text) }
}

/// The scoped verdict-level set: generated derivations only. Each
/// main template is written at three seeds and three pen sizes, so a
/// competent read must survive ordinary writing variation, not one
/// lucky raster. Hard negatives (incomplete lines, unrelated ink,
/// ambiguous symbols, blank) must never take a colour.
pub fn scoped_derivations() -> Vec<ScopedDerivation> {
    // (template, glyph lines) — the oracle verdicts come from the
    // checker on the canonical texts at run time.
    let main: &[(&str, &[&str])] = &[
        ("lin-basic", &["2x+6=14", "2x=8", "x=4"]),
        ("lin-minus", &["3x−5=16", "3x=21", "x=7"]),
        ("lin-divide", &["5x=45", "x=9"]),
        ("lin-shift", &["x+7=12", "x=5"]),
        ("lin-paren", &["2(x+1)=8", "2x+2=8", "x=3"]),
        ("lin-sign", &["7x−3=11", "7x=14", "x=2"]),
        ("lin-wrong-step", &["2x+6=14", "2x=9", "x=4"]),
        ("lin-wrong-final", &["4x+4=24", "4x=20", "x=6"]),
        ("lin-wrong-sign", &["3x−5=16", "3x=11", "x=7"]),
        ("quad-factor", &["x²+5x+6=0", "(x+2)(x+3)=0"]),
        ("quad-factor2", &["x²−4x+3=0", "(x−1)(x−3)=0"]),
        ("quad-wrong-factor", &["x²+5x+6=0", "(x+2)(x+4)=0"]),
        ("quad-rearrange", &["x²=9", "x²−9=0"]),
        ("quad-scale", &["2x²+10x+12=0", "x²+5x+6=0"]),
        ("single-frac-slash", &["x/2=3"]),
        ("single-arith-true", &["5−3=2"]),
        ("single-square", &["x²=9"]),
    ];
    let negatives: &[(&str, &str)] = &[
        ("neg-incomplete-plus", "2x+"),
        ("neg-incomplete-eq", "x="),
        ("neg-incomplete-paren", "(x+1"),
        ("neg-word", "hello"),
        ("neg-two-var", "x+t=7"),
        ("neg-ell", "lx=7"),
    ];
    let mut out: Vec<ScopedDerivation> = Vec::new();
    let mut variant = 0usize;
    for seed in [7u32, 107, 207] {
        for size in [36.0f32, 48.0, 60.0] {
            for (ti, (template, lines)) in main.iter().enumerate() {
                let ls: Vec<ScopedLine> = lines
                    .iter()
                    .enumerate()
                    .map(|(i, text)| {
                        scoped_line(template, variant, i, text, seed.wrapping_add((ti as u32) * 1009 + (i as u32) * 131), size)
                    })
                    .collect();
                out.push(ScopedDerivation { name: format!("{template}-{variant}"), negative: false, lines: ls });
            }
            variant += 1;
        }
    }
    let mut n = 0usize;
    for (template, text) in negatives {
        for seed in [7u32, 107] {
            let line = scoped_line(template, n, 0, text, seed, 48.0);
            out.push(ScopedDerivation { name: format!("{template}-{n}"), negative: true, lines: vec![line] });
            n += 1;
        }
    }
    for (template, pts) in [
        ("neg-scribble-zigzag", &[(0.0f32, 0.5f32), (0.2, 0.1), (0.4, 0.9), (0.6, 0.15), (0.8, 0.85), (1.0, 0.4)][..]),
        ("neg-scribble-loop", &[(0.1, 0.5), (0.3, 0.15), (0.6, 0.08), (0.85, 0.3), (0.9, 0.6), (0.65, 0.9), (0.35, 0.92), (0.12, 0.7), (0.1, 0.5)][..]),
    ] {
        let mut b = Builder::new(31);
        b.drawn(pts, 40.0, 118.0, 48.0, 1.6);
        out.push(ScopedDerivation {
            name: template.into(),
            negative: true,
            lines: vec![ScopedLine { name: template.into(), input: Some(b.finish(template)), expected_canonical: String::new() }],
        });
    }
    out.push(ScopedDerivation {
        name: "neg-blank".into(),
        negative: true,
        lines: vec![ScopedLine { name: "neg-blank".into(), input: None, expected_canonical: String::new() }],
    });
    out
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

    fn state_label(state: &crate::check::LineState) -> &'static str {
        use crate::check::LineState::*;
        match state {
            Premise => "premise",
            Proven => "proven",
            Wrong { .. } => "wrong",
            Carried { .. } => "carried",
            Recovered => "recovered",
            Limit { .. } => "limit",
            Derivative { .. } => "derivative",
            Trig { .. } => "trig",
            TrigDomainOnly { .. } => "trig-domain-only",
            ImplicitDomainOnly { .. } => "implicit-domain-only",
            Unit => "unit",
            Application => "application",
            Integral { .. } => "integral",
            Definite => "definite",
            Improper { .. } => "improper",
            Area => "area",
            Series { .. } => "series",
            Given => "given",
            Discrete => "discrete",
            LongDivision => "long-division",
            Probability => "probability",
            Stats => "stats",
            Unsupported(_) => "unsupported",
        }
    }

    #[test]
    fn calc_cases_are_deterministic_single_lines() {
        let cases = calc_i();
        assert_eq!(cases.len(), 29);
        assert_eq!(cases.iter().filter(|c| c.input.is_some()).count(), 26);
        assert_eq!(cases.iter().filter(|c| matches!(c.render, Render::Cannot(_))).count(), 3);
        assert_eq!(calc_i(), cases);
        assert_eq!(calc_i_neatened(0), cases, "level 0 is the plain set");
        let neat = calc_i_neatened(crate::neaten::DEFAULT);
        assert!(neat.iter().zip(&cases).all(|(a, b)| a.input.is_some() == b.input.is_some()), "neatening keeps every line one line");
        assert_eq!(calc_i(), cases, "the level does not stick");
        let mut fingerprints: Vec<u64> = Vec::new();
        for case in &cases {
            if let Some(input) = &case.input {
                assert!(!input.pixels.is_empty(), "{}", case.name);
                assert!(!input.strokes.is_empty(), "{}", case.name);
                fingerprints.push(input.fingerprint);
            }
        }
        fingerprints.sort_unstable();
        fingerprints.dedup();
        assert_eq!(fingerprints.len(), 26, "fingerprints must be unique");
    }

    #[test]
    fn calc_linear_texts_use_only_supported_glyphs() {
        // Mirrors the `lin(...)` calls in `calc_i`; keep the two in step.
        let linear: &[(&str, &str)] = &[
            ("alg-frac-slash", "x/2=3"),
            ("alg-square", "x²=9"),
            ("alg-minus-true", "5−3=2"),
            ("alg-plus-false", "5+3=2"),
            ("pre-ln", "ln(x)=1"),
            ("pre-exp", "exp(x)=1"),
            ("trig-sin-eq", "sin(x)=0"),
            ("trig-cos-eq", "cos(x)=1"),
            ("trig-ident-false", "sin(x)+cos(x)=1"),
            ("der-prime", "f'(x)=2x"),
        ];
        let cases = calc_i();
        assert_eq!(cases.iter().filter(|c| c.render == Render::Linear).count(), linear.len());
        for (name, text) in linear {
            assert!(cases.iter().any(|c| c.name == *name), "{name} missing");
            for (c, strokes) in hand::write(text, 0.0, 0.0, 48.0, 5) {
                assert!(!strokes.is_empty(), "{name}: glyph for {c:?} is unsupported");
            }
            assert!(hand::stroke_count(text) > 0, "{name}");
        }
    }

    #[test]
    fn calc_expected_canonical_matches_translation() {
        use crate::reader::TextFormat;
        use crate::transcript::canonical;
        for case in calc_i() {
            assert_eq!(
                canonical(TextFormat::Latex, case.expected_latex).as_deref(),
                Some(case.expected_canonical),
                "{}",
                case.name
            );
        }
    }

    #[test]
    fn calc_manual_oracles_match_checker_where_a_lane_judges() {
        // Self-contained claims are judged on their own line. Plain
        // equations and bare arithmetic are context (Premise) by design,
        // so they are not asserted here; their oracles stay manual.
        for case in calc_i() {
            let want = match case.oracle {
                Oracle::IdentityTrue | Oracle::ClaimTrue => Some(true),
                Oracle::IdentityFalse | Oracle::ClaimFalse => Some(false),
                _ => None,
            };
            let Some(want_proven) = want else { continue };
            let derivation = crate::check::check(&[case.expected_canonical]);
            let label = state_label(&derivation.lines[0]);
            let proven = !matches!(label, "premise" | "wrong" | "unsupported" | "other");
            let correct = if want_proven { proven } else { label == "wrong" };
            assert!(correct, "{}: checker said {label}", case.name);
        }
    }

    #[test]
    fn calc_scoring_counts_coverage_abstention_and_latency() {
        let cases = calc_i();
        let ink: Vec<&CalcCase> = cases.iter().filter(|c| c.input.is_some()).take(3).collect();
        let obs = vec![
            CalcObs { name: ink[0].name.into(), raw: Some(ink[0].expected_latex.into()), canonical: Some(ink[0].expected_canonical.into()), why: None, min_p: Some(0.99), elapsed_nanos: 100, checker_state: Some("premise".into()) },
            CalcObs { name: ink[1].name.into(), raw: Some("x^{2}=8".into()), canonical: None, why: Some("LowConfidence".into()), min_p: Some(0.5), elapsed_nanos: 200, checker_state: None },
            CalcObs { name: ink[2].name.into(), raw: Some("x^{3}=9".into()), canonical: Some("x^(3)=9".into()), why: None, min_p: Some(0.97), elapsed_nanos: 400, checker_state: None },
        ];
        let report = score_calc("synthetic", &cases, &obs);
        // Only the three observed ink cases can score; the rest abstain.
        assert_eq!(report.scores.ink, 26);
        assert_eq!(report.scores.cannot, 3);
        assert_eq!(report.scores.canonical_exact, 1);
        assert_eq!(report.scores.raw_exact, 1);
        assert_eq!(report.scores.accepted, 2);
        assert_eq!(report.scores.confident_wrong, 1);
        assert_eq!(report.scores.symbol_errors, 1);
        assert_eq!(report.scores.abstain_reasons.get("LowConfidence"), Some(&1));
        assert_eq!(report.scores.p50_latency_nanos, 200);
        assert_eq!(report.scores.p95_latency_nanos, 400);
        assert_eq!(report.scores.max_latency_nanos, 400);
        assert!(!report.gates.go);
        assert_eq!(nanos_percentile(&[], 0.95), 0);
        assert_eq!(nanos_percentile(&[10, 20, 30, 40], 0.95), 40);
        assert_eq!(nanos_percentile(&[10, 20, 30, 40], 0.50), 20);
    }

    #[test]
    fn calc_scoring_never_calls_a_reader_spelling_a_misread() {
        use crate::reader::TextFormat;
        use crate::transcript::canonical;
        let cases = calc_i();
        let read = |name: &str, raw: &str| {
            let text = canonical(TextFormat::Latex, raw).unwrap();
            let state = state_label(&crate::check::check(&[text.as_str()]).lines[0]);
            CalcObs { name: name.into(), raw: Some(raw.into()), canonical: Some(text), checker_state: Some(state.into()), ..Default::default() }
        };
        // Readers write the differential tight and raise the prime, and the
        // slash is what this ink draws. Every read is right, and the checker
        // still tells the true integral from the false one.
        let obs = [
            read("int-definite", r"\int_{0}^{1}xdx=\frac{1}{2}"),
            read("int-definite-wrong", r"\int_{0}^{1}xdx=1"),
            read("int-antideriv", r"\int\cos(x)dx=\sin(x)"),
            read("alg-frac-slash", "x/2=3"),
            read("der-prime", r"f^{\prime}(x)=2x"),
        ];
        let s = score_calc("synthetic", &cases, &obs).scores;
        assert_eq!((s.canonical_exact, s.confident_wrong, s.symbol_errors), (5, 0, 0));
        assert_eq!((s.checker_agree, s.checker_disagree, s.hard_negative_confident_wrong), (5, 0, 0));

        // A real misread of the same ink is still caught.
        let obs = [read("int-definite-wrong", r"\int_{0}^{1}xdx=7")];
        let s = score_calc("synthetic", &cases, &obs).scores;
        assert_eq!((s.canonical_exact, s.hard_negative_confident_wrong), (0, 1));
    }

    #[test]
    fn a_space_the_checker_reads_keeps_two_spellings_apart() {
        // Same letters, different lines: the joining word needs its spaces.
        assert!(super::same_line("x=2 or x=-2", "x=2 or x=-2"));
        assert!(!super::same_line("x=2 or x=-2", "x=2orx=-2"));
        assert!(super::same_line("int_0^1 x dx=1", "int_0^1 xdx=1"));
        assert!(!super::same_line("int_0^1 x dx=1", "int_0^1 x dx=2"));
    }

    #[test]
    fn scoped_set_is_deterministic_with_unique_ink() {
        let set = scoped_derivations();
        assert_eq!(set, scoped_derivations());
        let main: Vec<_> = set.iter().filter(|d| !d.negative).collect();
        let negs: Vec<_> = set.iter().filter(|d| d.negative).collect();
        assert_eq!(main.len(), 153);
        assert_eq!(negs.len(), 15);
        let ink_lines: usize = main.iter().map(|d| d.lines.len()).sum();
        assert_eq!(ink_lines, 342);
        let mut prints: Vec<u64> = Vec::new();
        for d in &set {
            for line in &d.lines {
                if let Some(input) = &line.input {
                    assert!(!input.pixels.is_empty(), "{}", line.name);
                    assert_eq!(input.format, crate::line_input::FORMAT, "{}", line.name);
                    prints.push(input.fingerprint);
                }
            }
        }
        prints.sort_unstable();
        prints.dedup();
        assert_eq!(prints.len(), 342 + 14, "every scoped ink line must be distinct ink");
    }

    #[test]
    fn scoped_templates_carry_green_and_red_oracles() {
        // The checker on the true canonical texts is the oracle: correct
        // steps must prove, wrong steps must be judged wrong, or the
        // template is not testing the verdict it claims to test.
        let set = scoped_derivations();
        let base = |prefix: &str| {
            set.iter()
                .find(|d| !d.negative && d.name.starts_with(prefix))
                .unwrap_or_else(|| panic!("{prefix} missing"))
        };
        let labels = |d: &ScopedDerivation| -> Vec<&'static str> {
            let texts: Vec<&str> = d.lines.iter().map(|l| l.expected_canonical.as_str()).collect();
            crate::check::check(&texts).lines.iter().map(state_label).collect()
        };
        assert_eq!(labels(base("lin-basic")), vec!["premise", "proven", "proven"]);
        assert_eq!(labels(base("lin-wrong-step"))[1], "wrong");
        assert_eq!(labels(base("lin-wrong-final"))[2], "wrong");
        assert_eq!(labels(base("quad-factor"))[1], "proven");
        assert_eq!(labels(base("quad-wrong-factor"))[1], "wrong");
        // Every negative's true text (when it has one) stays grey.
        for d in set.iter().filter(|d| d.negative) {
            for line in &d.lines {
                if line.expected_canonical.is_empty() {
                    continue;
                }
                let one = crate::check::check(&[&line.expected_canonical]);
                assert!(
                    matches!(state_label(&one.lines[0]), "premise" | "unsupported"),
                    "{}: {} judged {}",
                    d.name,
                    line.expected_canonical,
                    state_label(&one.lines[0])
                );
            }
        }
    }

    #[test]
    fn wilson_interval_matches_known_bounds() {
        assert_eq!(wilson_interval(0, 0), (0.0, 1.0));
        let (_, hi) = wilson_interval(0, 189);
        assert!(hi <= 0.02, "0/189 upper {hi} must clear the 2% gate");
        assert!(wilson_interval(0, 188).1 > 0.02, "0/188 upper must not clear it");
        let (_, hi19) = wilson_interval(0, 19);
        assert!((hi19 - 0.168).abs() < 0.002, "0/19 upper {hi19}");
        let (lo, hi) = wilson_interval(5, 10);
        assert!(lo < 0.5 && hi > 0.5, "5/10 interval must bracket 0.5");
        assert!(wilson_interval(189, 189).0 > 0.98);
    }
}
