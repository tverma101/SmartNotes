//! Offline math practice: generated questions, exact grading, the review
//! schedule, and the one small file that remembers misses and quiz cards.
//!
//! A question is only offered after the exact checker itself has judged
//! the known answer right and a planted wrong answer not right, through
//! the same typed-box checks the app uses (`words::checks`). Anything a
//! generator makes that the checker will not verify is dropped, never
//! shipped unverified. Nothing here generates past Calculus 1.

use crate::check::LineState;
use crate::concepts::Concept;
use crate::model::Id;
use serde::{Deserialize, Serialize};
use std::path::Path;

/// A small seeded generator: xorshift64*, so a set is deterministic from
/// its seed and needs no other randomness source.
pub(crate) struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed })
    }

    pub fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A value in `0..n`.
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            return 0;
        }
        (self.next() >> 11) % n
    }

    /// An integer in `lo..=hi`.
    pub fn range(&mut self, lo: i64, hi: i64) -> i64 {
        if hi <= lo {
            return lo;
        }
        lo + self.below((hi - lo + 1) as u64) as i64
    }

    pub fn chance(&mut self, yes_one_in: u64) -> bool {
        yes_one_in > 0 && self.below(yes_one_in) == 0
    }
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

/// A reduced rational as text: `3`, `-2`, `7/2`.
fn rat(mut p: i64, mut q: i64) -> String {
    if q < 0 {
        p = -p;
        q = -q;
    }
    let g = gcd(p, q);
    p /= g;
    q /= g;
    if q == 1 {
        p.to_string()
    } else {
        format!("{p}/{q}")
    }
}

/// `p/q` as a rational pair, reduced.
fn rat_pair(p: i64, q: i64) -> (i64, i64) {
    let (p, q) = if q < 0 { (-p, -q) } else { (p, q) };
    let g = gcd(p, q);
    (p / g, q / g)
}

/// One signed term of a polynomial in `x`: coefficient first.
fn term(coef: i64, pow: u32) -> String {
    if coef == 0 {
        return String::new();
    }
    let body = match pow {
        0 => return coef.to_string(),
        1 => {
            if coef == 1 {
                "x".into()
            } else if coef == -1 {
                "-x".into()
            } else {
                format!("{coef}x")
            }
        }
        p => {
            if coef == 1 {
                format!("x^{p}")
            } else if coef == -1 {
                format!("-x^{p}")
            } else {
                format!("{coef}x^{p}")
            }
        }
    };
    body
}

/// Joins signed terms with ` + ` / ` - `.
fn poly(terms: &[(i64, u32)]) -> String {
    let mut out = String::new();
    for &(coef, pow) in terms {
        if coef == 0 {
            continue;
        }
        let t = term(coef.abs(), pow);
        if out.is_empty() {
            if coef < 0 {
                out.push('-');
            }
            out.push_str(&t);
        } else if coef < 0 {
            out.push_str(" - ");
            out.push_str(&t);
        } else {
            out.push_str(" + ");
            out.push_str(&t);
        }
    }
    if out.is_empty() {
        "0".into()
    } else {
        out
    }
}

/// A linear form `ax + b` in `x` (or `y` when `var` is `y`).
fn lin(a: i64, b: i64) -> String {
    lin_var(a, b, 'x')
}

fn lin_var(a: i64, b: i64, var: char) -> String {
    let head = match a {
        1 => var.to_string(),
        -1 => format!("-{var}"),
        _ => format!("{a}{var}"),
    };
    if b == 0 {
        head
    } else if b > 0 {
        format!("{head} + {b}")
    } else {
        format!("{head} - {}", -b)
    }
}

/// Signed integer as a factor: `+ 3`, `- 2`.
fn signed(v: i64) -> String {
    if v < 0 {
        format!("- {}", -v)
    } else {
        format!("+ {v}")
    }
}

/// A factor `(x + b)` / `(x - b)` / `(ax + b)`.
fn factor(a: i64, b: i64) -> String {
    let head = match a {
        1 => "x".to_string(),
        -1 => "-x".to_string(),
        _ => format!("{a}x"),
    };
    if b == 0 {
        format!("({head})")
    } else {
        format!("({head} {} {})", if b > 0 { "+" } else { "-" }, b.abs())
    }
}

/// Everything with spaces removed, for form comparisons.
fn squashed(s: &str) -> String {
    s.chars().filter(|c| !c.is_whitespace()).collect()
}

fn fnv(parts: &[&str]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for part in parts {
        for b in part.as_bytes() {
            h ^= *b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// How a question is graded. The kind drives the asked-form checks; the
/// verdict itself always comes from the checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    /// Work out an expression; the answer is a bare value (or `x = value`).
    Compute,
    /// Solve an equation; the answer is a solution line.
    SolveEq,
    /// Solve an inequality.
    SolveIneq,
    /// Solve a two-equation system; answers may be comma-separated.
    SystemEq,
    /// Factor: the answer must be in product form.
    Factored,
    /// Expand: the answer must no longer be in product form.
    Expanded,
    /// Simplify an expression to an equivalent one.
    Plain,
    /// A self-contained claim: `claim = answer` is judged on its own
    /// (derivative, integral, limit, trig value, unit, coordinate).
    SelfClaim,
}

/// One generated question.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Question {
    pub id: u64,
    pub topic: Concept,
    /// "Solve", "Factor", "Differentiate", ...
    pub instruction: String,
    /// What is shown. For a system, one equation per line.
    pub prompt: String,
    /// Whether the prompt is math to typeset (false for sentences).
    pub math: bool,
    pub kind: Kind,
    /// Premise lines the answer is judged against, for premise kinds.
    pub premise: Vec<String>,
    /// For `SelfClaim`, the whole claim prefix before ` = answer`.
    pub claim: Option<String>,
    /// The known answer, as the learner could type it.
    pub answer: String,
    /// A planted wrong answer, used to verify the question before offering.
    pub wrong: String,
}

impl Question {
    #[allow(clippy::too_many_arguments)]
    fn new(
        topic: Concept,
        instruction: &str,
        prompt: &str,
        math: bool,
        kind: Kind,
        premise: Vec<String>,
        claim: Option<String>,
        answer: String,
        wrong: String,
    ) -> Self {
        Question {
            id: fnv(&[topic.name(), instruction, prompt]),
            topic,
            instruction: instruction.into(),
            prompt: prompt.into(),
            math,
            kind,
            premise,
            claim,
            answer,
            wrong,
        }
    }
}

/// The result of grading one typed answer. `CannotTell` and `NotThereYet`
/// never count as a miss and never use the question up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Right,
    Wrong,
    CannotTell,
    /// The right kind of reply is still missing: the prompt restated, or
    /// an unfactored reply to "Factor", and so on.
    NotThereYet,
    /// Nothing typed yet.
    Empty,
}

fn relation_chars(s: &str) -> bool {
    s.contains(['=', '<', '>', '≤', '≥', '≠', '≈'])
}

/// The side of an equation-shaped reply that carries the answer, so
/// `prompt = answer` and `answer = prompt` both yield the answer.
fn other_side(typed: &str, prompt: &str) -> String {
    let Some(eq) = typed.find('=') else {
        return typed.trim().to_string();
    };
    let (l, r) = (typed[..eq].trim(), typed[eq + 1..].trim());
    if squashed(l) == squashed(prompt) {
        r.to_string()
    } else if squashed(r) == squashed(prompt) {
        l.to_string()
    } else {
        r.to_string()
    }
}

/// Whether an expression is visibly a product of factors: `(x + 2)(x + 3)`,
/// `(x + 2)^2`, `2(x + 3)`, `3x(x + 2)`. A single bracket around the whole thing is not.
fn is_product_form(expr: &str) -> bool {
    let t = squashed(expr);
    if !t.contains('(') {
        return false;
    }
    if t.contains(")(") || t.contains(")^") {
        return true;
    }
    let Some(open) = t.find('(') else { return false };
    if open == 0 {
        return false;
    }
    let prefix = &t[..open];
    prefix
        .chars()
        .all(|c| c.is_ascii_digit() || matches!(c, 'x' | '*' | '-' | '.'))
        && prefix.chars().any(|c| c.is_ascii_digit())
}

/// The asked-form gate, before the checker sees anything.
fn form_gate(q: &Question, typed: &str) -> Option<Verdict> {
    match q.kind {
        Kind::Factored => {
            let expr = other_side(typed, &q.prompt);
            if !is_product_form(&expr) {
                return Some(Verdict::NotThereYet);
            }
        }
        Kind::Expanded | Kind::Plain => {
            let expr = other_side(typed, &q.prompt);
            if squashed(&expr) == squashed(&q.prompt) {
                return Some(Verdict::NotThereYet);
            }
            if q.kind == Kind::Expanded && is_product_form(&expr) {
                return Some(Verdict::NotThereYet);
            }
        }
        Kind::SolveEq | Kind::SolveIneq => {
            let prompt = q.premise.first().map_or("", |s| s.as_str());
            if squashed(typed) == squashed(prompt) {
                return Some(Verdict::NotThereYet);
            }
            if let Some(eq) = typed.find('=') {
                let (l, r) = (typed[..eq].trim(), typed[eq + 1..].trim());
                let swapped = format!("{r} = {l}");
                if squashed(&swapped) == squashed(prompt) {
                    return Some(Verdict::NotThereYet);
                }
            }
        }
        Kind::SelfClaim => {
            if let Some(prefix) = &q.claim {
                if prefix.starts_with("d/dx") && typed.contains("d/dx") {
                    return Some(Verdict::NotThereYet);
                }
                if prefix.starts_with('∫') && typed.contains('∫') {
                    return Some(Verdict::NotThereYet);
                }
            }
        }
        Kind::Compute | Kind::SystemEq => {}
    }
    None
}

fn rightish(s: &LineState) -> bool {
    matches!(
        s,
        LineState::Proven
            | LineState::Recovered
            | LineState::Limit { .. }
            | LineState::Derivative { .. }
            | LineState::Trig { .. }
            | LineState::Unit
            | LineState::Application
            | LineState::Integral { .. }
            | LineState::Definite
            | LineState::Area
            | LineState::Series { .. }
            | LineState::Given
            | LineState::Discrete
            | LineState::Probability
            | LineState::Stats
            | LineState::LongDivision
            | LineState::Improper { .. }
    )
}

/// Grades a typed answer through the exact checker, exactly as a typed
/// box would be judged: premise lines first, then the answer lines (or
/// one self-contained claim). Any equivalent form the checker proves
/// right is right; a provably incomplete solution set is wrong, because
/// the complete answer was asked for.
pub fn grade(q: &Question, typed_raw: &str) -> Verdict {
    let typed = typed_raw.trim();
    if typed.is_empty() {
        return Verdict::Empty;
    }
    if let Some(v) = form_gate(q, typed) {
        return v;
    }
    let mut lines: Vec<String> = Vec::new();
    let claim_at: usize;
    match q.kind {
        Kind::SelfClaim => {
            let Some(prefix) = &q.claim else { return Verdict::CannotTell };
            lines.push(format!("{prefix} = {typed}"));
            claim_at = 0;
        }
        Kind::Compute => {
            // The premise `x = <expr>` is the question; a bare value and
            // `x = value` are the same answer.
            let premise = q.premise.first().cloned().unwrap_or_default();
            let rhs = premise.split_once('=').map(|(_, r)| r.trim().to_string()).unwrap_or_default();
            let value = if let Some(eq) = typed.find('=') {
                let (l, r) = (typed[..eq].trim(), typed[eq + 1..].trim());
                if l == "x" || squashed(l) == squashed(&rhs) {
                    r.to_string()
                } else {
                    typed.to_string()
                }
            } else {
                typed.to_string()
            };
            if squashed(&value) == squashed(&rhs) {
                return Verdict::NotThereYet;
            }
            lines.push(premise);
            lines.push(format!("x = {value}"));
            claim_at = 1;
        }
        Kind::SystemEq => {
            lines.extend(q.premise.iter().cloned());
            claim_at = lines.len();
            for seg in typed.split(',') {
                let seg = seg.trim();
                if !seg.is_empty() {
                    lines.push(seg.to_string());
                }
            }
            if lines.len() == claim_at {
                return Verdict::CannotTell;
            }
        }
        Kind::SolveEq => {
            lines.extend(q.premise.iter().cloned());
            claim_at = lines.len();
            if relation_chars(typed) {
                lines.push(typed.to_string());
            } else {
                lines.push(format!("x = {typed}"));
            }
        }
        Kind::SolveIneq | Kind::Factored | Kind::Expanded | Kind::Plain => {
            lines.extend(q.premise.iter().cloned());
            claim_at = lines.len();
            if matches!(q.kind, Kind::Factored | Kind::Expanded | Kind::Plain) {
                lines.push(other_side(typed, &q.prompt));
            } else {
                lines.push(typed.to_string());
            }
        }
    }
    let text = lines.join("\n");
    let states = crate::words::checks(&text);
    let claims = &states[claim_at..];
    if claims
        .iter()
        .any(|s| matches!(s, Some(LineState::Wrong { .. } | LineState::Carried { .. })))
    {
        return Verdict::Wrong;
    }
    // A partial solution set proves nothing written is false, so the
    // checker stays grey; the complete answer was asked for, so it is wrong.
    if claims.iter().any(|s| {
        matches!(
            s,
            Some(LineState::Unsupported(crate::math::StepError::IncompleteSolutions))
        )
    }) {
        return Verdict::Wrong;
    }
    if !claims.is_empty() && claims.iter().all(|s| s.as_ref().is_some_and(rightish)) {
        return Verdict::Right;
    }
    Verdict::CannotTell
}

/// Whether this question may be offered: the checker proves the known
/// answer right and does not prove the planted wrong answer right.
fn verified(q: &Question) -> bool {
    grade(q, &q.answer) == Verdict::Right && grade(q, &q.wrong) != Verdict::Right
}

/// A compute question from an expression text and its exact value.
fn compute(topic: Concept, expr: &str, p: i64, qd: i64) -> Question {
    let (p, qd) = rat_pair(p, qd);
    Question::new(
        topic,
        "Work out",
        expr,
        true,
        Kind::Compute,
        vec![format!("x = {expr}")],
        None,
        rat(p, qd),
        rat(p + qd, qd),
    )
}

fn gen_arithmetic(r: &mut Rng) -> Option<Question> {
    match r.below(3) {
        0 => {
            let mut a = r.range(3, 60);
            let mut b = r.range(3, 60);
            if r.chance(2) {
                if a < b {
                    std::mem::swap(&mut a, &mut b);
                }
                Some(compute(Concept::Arithmetic, &format!("{a} - {b}"), a - b, 1))
            } else {
                Some(compute(Concept::Arithmetic, &format!("{a} + {b}"), a + b, 1))
            }
        }
        1 => {
            if r.chance(2) {
                let (b, q) = (r.range(3, 12), r.range(2, 12));
                Some(compute(Concept::Arithmetic, &format!("{} / {b}", b * q), q, 1))
            } else {
                let (a, b) = (r.range(3, 12), r.range(3, 12));
                Some(compute(Concept::Arithmetic, &format!("{a} * {b}"), a * b, 1))
            }
        }
        _ => {
            if r.chance(2) {
                // Same-denominator fraction addition, kept proper-ish.
                let d = r.range(2, 9);
                let p = r.range(1, d - 1);
                let s = r.range(1, d - 1);
                if p + s == 0 {
                    return None;
                }
                Some(compute(
                    Concept::Arithmetic,
                    &format!("{p}/{d} + {s}/{d}"),
                    p + s,
                    d,
                ))
            } else {
                // Tenths: answers are exact decimals or whole numbers.
                let (a, b) = (r.range(2, 19), r.range(2, 19));
                let expr = format!("{}.{} + {}.{}", a / 10, a % 10, b / 10, b % 10);
                let sum = a + b;
                let ans = if sum % 10 == 0 {
                    (sum / 10).to_string()
                } else {
                    format!("{}.{}", sum / 10, sum % 10)
                };
                let mut q = compute(Concept::Arithmetic, &expr, sum, 10);
                q.answer = ans;
                Some(q)
            }
        }
    }
}

fn solve_q(topic: Concept, prompt: &str, answer: String, wrong: String) -> Question {
    Question::new(
        topic,
        "Solve",
        prompt,
        true,
        Kind::SolveEq,
        vec![prompt.to_string()],
        None,
        answer,
        wrong,
    )
}

fn gen_linear(r: &mut Rng) -> Option<Question> {
    match r.below(3) {
        0 => {
            if r.chance(3) {
                // Half-integer solution: 2x = odd.
                let c = 2 * r.range(2, 11) + 1;
                Some(solve_q(
                    Concept::LinearEquations,
                    &format!("2x = {c}"),
                    format!("x = {}", rat(c, 2)),
                    format!("x = {}", rat(c + 2, 2)),
                ))
            } else {
                let (a, x0, b) = (r.range(2, 7), r.range(1, 12), r.range(1, 12));
                Some(solve_q(
                    Concept::LinearEquations,
                    &format!("{} = {}", lin(a, b), a * x0 + b),
                    format!("x = {x0}"),
                    format!("x = {}", x0 + 1),
                ))
            }
        }
        1 => {
            // x on both sides.
            let x0 = r.range(1, 10);
            let a = r.range(1, 7);
            let mut c = r.range(1, 7);
            if c == a {
                c += 1;
            }
            let d = r.range(1, 9);
            let b = c * x0 + d - a * x0;
            if b < 1 {
                return None;
            }
            Some(solve_q(
                Concept::LinearEquations,
                &format!("{} = {}", lin(a, b), lin(c, d)),
                format!("x = {x0}"),
                format!("x = {}", x0 + 1),
            ))
        }
        _ => {
            let (a, b, x0) = (r.range(2, 5), r.range(1, 9), r.range(1, 9));
            Some(solve_q(
                Concept::LinearEquations,
                &format!("{a}{} = {}", factor(1, b), a * (x0 + b)),
                format!("x = {x0}"),
                format!("x = {}", x0 + 1),
            ))
        }
    }
}

fn gen_expanding(r: &mut Rng) -> Option<Question> {
    let expand = |prompt: String, ans: String, wrong: String| {
        Question::new(
            Concept::Expanding,
            "Expand",
            &prompt,
            true,
            Kind::Expanded,
            vec![prompt.clone()],
            None,
            ans,
            wrong,
        )
    };
    match r.below(3) {
        0 => {
            let a = r.range(2, 9);
            let b = r.range(1, 9) * if r.chance(2) { -1 } else { 1 };
            let ans = poly(&[(a, 1), (a * b, 0)]);
            let wrong = poly(&[(a, 1), (a * b + 1, 0)]);
            Some(expand(format!("{a}{}", factor(1, b)), ans, wrong))
        }
        1 => {
            let a = r.range(1, 9) * if r.chance(2) { -1 } else { 1 };
            let b = r.range(1, 9) * if r.chance(2) { -1 } else { 1 };
            let ans = poly(&[(1, 2), (a + b, 1), (a * b, 0)]);
            let wrong = poly(&[(1, 2), (a + b, 1), (a * b + 1, 0)]);
            Some(expand(format!("{}{}", factor(1, a), factor(1, b)), ans, wrong))
        }
        _ => {
            let (a, c) = (r.range(2, 4), r.range(2, 4));
            let b = r.range(1, 6) * if r.chance(2) { -1 } else { 1 };
            let d = r.range(1, 6) * if r.chance(2) { -1 } else { 1 };
            let ans = poly(&[(a * c, 2), (a * d + c * b, 1), (b * d, 0)]);
            let wrong = poly(&[(a * c, 2), (a * d + c * b, 1), (b * d + 1, 0)]);
            Some(expand(format!("{}{}", factor(a, b), factor(c, d)), ans, wrong))
        }
    }
}

fn gen_factoring(r: &mut Rng) -> Option<Question> {
    let factored = |prompt: String, ans: String, wrong: String| {
        Question::new(
            Concept::Factoring,
            "Factor",
            &prompt,
            true,
            Kind::Factored,
            vec![prompt.clone()],
            None,
            ans,
            wrong,
        )
    };
    match r.below(3) {
        0 => {
            // Monic quadratic from two integer roots.
            let sign = if r.chance(2) { -1 } else { 1 };
            let (a, b) = (r.range(1, 9), r.range(1, 9));
            let prompt = poly(&[(1, 2), (sign * (a + b), 1), (a * b, 0)]);
            let ans = format!("{}{}", factor(1, sign * a), factor(1, sign * b));
            let wrong = format!("{}{}", factor(1, sign * a), factor(1, sign * (b + 1)));
            Some(factored(prompt, ans, wrong))
        }
        1 => {
            if r.chance(2) {
                let a = r.range(2, 12);
                Some(factored(
                    format!("x^2 - {}", a * a),
                    format!("{}{}", factor(1, a), factor(1, -a)),
                    format!("{}{}", factor(1, a), factor(1, a)),
                ))
            } else {
                let (a, b) = (r.range(2, 5), r.range(2, 9));
                Some(factored(
                    format!("{}x^2 - {}", a * a, b * b),
                    format!("{}{}", factor(a, b), factor(a, -b)),
                    format!("{}{}", factor(a, b), factor(a, b)),
                ))
            }
        }
        _ => {
            if r.chance(2) {
                let (a, b) = (r.range(2, 9), r.range(1, 9));
                Some(factored(
                    poly(&[(a, 1), (a * b, 0)]),
                    format!("{a}{}", factor(1, b)),
                    format!("{a}{}", factor(1, b + 1)),
                ))
            } else {
                let (a, b) = (r.range(2, 6), r.range(1, 9));
                Some(factored(
                    poly(&[(a, 2), (a * b, 1)]),
                    format!("{a}x{}", factor(1, b)),
                    format!("{a}x{}", factor(1, b + 1)),
                ))
            }
        }
    }
}

fn roots_answer(r1: (i64, i64), r2: (i64, i64)) -> String {
    format!("x = {} or x = {}", rat(r1.0, r1.1), rat(r2.0, r2.1))
}

fn gen_quadratics(r: &mut Rng) -> Option<Question> {
    match r.below(3) {
        0 => {
            let pick = |r: &mut Rng| -> i64 {
                let v = r.range(1, 9);
                if r.chance(2) { -v } else { v }
            };
            let (r1, r2) = (pick(r), pick(r));
            if r1 == r2 || r1 == 0 || r2 == 0 {
                return None;
            }
            let prompt = format!("{} = 0", poly(&[(1, 2), (-(r1 + r2), 1), (r1 * r2, 0)]));
            Some(solve_q(
                Concept::Quadratics,
                &prompt,
                roots_answer((r1, 1), (r2, 1)),
                roots_answer((r1, 1), (r2 + 1, 1)),
            ))
        }
        1 => {
            // Non-monic with rational roots -b/a and -d/c.
            let (a, c) = (r.range(2, 4), r.range(2, 4));
            let b = r.range(1, 6) * if r.chance(2) { -1 } else { 1 };
            let d = r.range(1, 6) * if r.chance(2) { -1 } else { 1 };
            let (ra, rb) = rat_pair(-b, a);
            let (rc, rd) = rat_pair(-d, c);
            if (ra, rb) == (rc, rd) {
                return None;
            }
            let prompt = format!(
                "{} = 0",
                poly(&[(a * c, 2), (a * d + c * b, 1), (b * d, 0)])
            );
            Some(solve_q(
                Concept::Quadratics,
                &prompt,
                roots_answer((ra, rb), (rc, rd)),
                roots_answer((ra, rb), (rc + rd, rd)),
            ))
        }
        _ => {
            if r.chance(2) {
                let a = r.range(2, 12);
                Some(solve_q(
                    Concept::Quadratics,
                    &format!("x^2 - {} = 0", a * a),
                    roots_answer((a, 1), (-a, 1)),
                    roots_answer((a, 1), (-a + 1, 1)),
                ))
            } else {
                let a = r.range(1, 9) * if r.chance(2) { -1 } else { 1 };
                // (x - a)^2 expanded, one (double) root.
                let prompt = format!("{} = 0", poly(&[(1, 2), (-2 * a, 1), (a * a, 0)]));
                Some(solve_q(
                    Concept::Quadratics,
                    &prompt,
                    format!("x = {a}"),
                    format!("x = {}", a + 1),
                ))
            }
        }
    }
}

fn gen_systems(r: &mut Rng) -> Option<Question> {
    let sys = |prompt: String, premise: Vec<String>, answer: String, wrong: String| {
        Question::new(
            Concept::Systems,
            "Solve",
            &prompt,
            true,
            Kind::SystemEq,
            premise,
            None,
            answer,
            wrong,
        )
    };
    match r.below(3) {
        0 => {
            let (x0, y0) = (r.range(1, 12), r.range(1, 12));
            let s = x0 + y0;
            let d = x0 - y0;
            let e1 = format!("x + y = {s}");
            let e2 = if d < 0 {
                format!("x - y = -{}", -d)
            } else {
                format!("x - y = {d}")
            };
            let (e1, e2) = if r.chance(2) { (e2, e1) } else { (e1, e2) };
            Some(sys(
                format!("{e1}\n{e2}"),
                vec![e1, e2],
                format!("x = {x0}, y = {y0}"),
                format!("x = {x0}, y = {}", y0 + 1),
            ))
        }
        1 => {
            for _ in 0..8 {
                let (x0, y0) = (r.range(-6, 9), r.range(-6, 9));
                if x0 == 0 || y0 == 0 {
                    continue;
                }
                let (a, b) = (r.range(1, 4), r.range(-4, 4));
                let (c, d) = (r.range(-4, 4), r.range(1, 4));
                if b == 0 || c == 0 || a * d - b * c == 0 {
                    continue;
                }
                let side = |u: i64, v: i64, w: i64| -> String {
                    // u*x + v*y (either sign on v), w on the right.
                    let vs = if v < 0 { format!(" - {}y", -v) } else { format!(" + {v}y") };
                    format!("{}x{} = {}", u, vs, w)
                };
                let e1 = side(a, b, a * x0 + b * y0);
                let e2 = side(c, d, c * x0 + d * y0);
                return Some(sys(
                    format!("{e1}\n{e2}"),
                    vec![e1, e2],
                    format!("x = {x0}, y = {y0}"),
                    format!("x = {x0}, y = {}", y0 + 1),
                ));
            }
            None
        }
        _ => {
            let (x0, y0) = (r.range(1, 12), r.range(1, 12));
            let d = y0 - x0;
            let e1 = format!("x + y = {}", x0 + y0);
            let e2 = if d < 0 {
                format!("y = x - {}", -d)
            } else if d > 0 {
                format!("y = x + {d}")
            } else {
                "y = x".into()
            };
            Some(sys(
                format!("{e1}\n{e2}"),
                vec![e1, e2],
                format!("x = {x0}, y = {y0}"),
                format!("x = {x0}, y = {}", y0 + 1),
            ))
        }
    }
}

fn gen_inequalities(r: &mut Rng) -> Option<Question> {
    let ineq = |prompt: String, answer: String, wrong: String| {
        Question::new(
            Concept::Inequalities,
            "Solve",
            &prompt,
            true,
            Kind::SolveIneq,
            vec![prompt.clone()],
            None,
            answer,
            wrong,
        )
    };
    match r.below(3) {
        0 => {
            let op = if r.chance(2) { "<" } else { ">" };
            let (a, b, x0) = (r.range(2, 7), r.range(1, 12), r.range(1, 12));
            Some(ineq(
                format!("{} {op} {}", lin(a, b), a * x0 + b),
                format!("x {op} {x0}"),
                format!("x {op} {}", x0 + 1),
            ))
        }
        1 => {
            let op = if r.chance(2) { ">=" } else { "<=" };
            let (a, b) = (r.range(2, 6), r.range(1, 9));
            let c = r.range(5, 30);
            let (p, qd) = rat_pair(c - b, a);
            let wrong_p = p + qd;
            Some(ineq(
                format!("{} {op} {c}", lin(a, b)),
                format!("x {op} {}", rat(p, qd)),
                format!("x {op} {}", rat(wrong_p, qd)),
            ))
        }
        _ => {
            if r.chance(2) {
                let op = if r.chance(2) { "<=" } else { ">" };
                let (b, x0) = (r.range(1, 12), r.range(1, 12));
                let left = format!("x {}", signed(b));
                Some(ineq(
                    format!("{left} {op} {}", x0 + b),
                    format!("x {op} {x0}"),
                    format!("x {op} {}", x0 + 1),
                ))
            } else {
                // Negative coefficient: the inequality flips.
                let (a, x0) = (r.range(2, 6), r.range(1, 9));
                let c = a * x0;
                Some(ineq(
                    format!("-{}x < {c}", a),
                    format!("x > -{x0}"),
                    format!("x < -{x0}"),
                ))
            }
        }
    }
}

fn self_claim(
    topic: Concept,
    instruction: &str,
    prompt: &str,
    math: bool,
    prefix: String,
    answer: String,
    wrong: String,
) -> Question {
    Question::new(topic, instruction, prompt, math, Kind::SelfClaim, Vec::new(), Some(prefix), answer, wrong)
}

fn gen_exponents(r: &mut Rng) -> Option<Question> {
    match r.below(3) {
        0 => {
            if r.chance(3) {
                let (b, e) = (r.range(2, 5), r.range(2, 3));
                let q = compute(Concept::Exponents, &format!("{b}^-{e}"), 1, b.pow(e as u32));
                Some(q)
            } else {
                let (b, e) = (r.range(2, 9), r.range(2, 5));
                let v = b.pow(e as u32);
                if v > 100_000 {
                    return None;
                }
                Some(compute(Concept::Exponents, &format!("{b}^{e}"), v, 1))
            }
        }
        1 => {
            let plain = |prompt: String, ans: String, wrong: String| {
                Question::new(
                    Concept::Exponents,
                    "Simplify",
                    &prompt,
                    true,
                    Kind::Plain,
                    vec![prompt.clone()],
                    None,
                    ans,
                    wrong,
                )
            };
            if r.chance(2) {
                let (a, b) = (r.range(2, 6), r.range(2, 6));
                Some(plain(format!("x^{a} * x^{b}"), format!("x^{}", a + b), format!("x^{}", a + b + 1)))
            } else {
                let b = r.range(2, 5);
                let a = b + r.range(1, 4);
                Some(plain(format!("x^{a} / x^{b}"), format!("x^{}", a - b), format!("x^{}", a - b + 1)))
            }
        }
        _ => {
            match r.below(3) {
                0 => {
                    let n = r.range(3, 15);
                    let expr = format!("sqrt({})", n * n);
                    Some(self_claim(Concept::Exponents, "Work out", &expr, true, expr.clone(), n.to_string(), (n + 1).to_string()))
                }
                1 => {
                    let n = r.range(2, 5);
                    let expr = format!("{}^(1/3)", n * n * n);
                    Some(self_claim(Concept::Exponents, "Work out", &expr, true, expr.clone(), n.to_string(), (n + 1).to_string()))
                }
                _ => {
                    let n = r.range(2, 12);
                    let expr = format!("{}^(1/2)", n * n);
                    Some(self_claim(Concept::Exponents, "Work out", &expr, true, expr.clone(), n.to_string(), (n + 1).to_string()))
                }
            }
        }
    }
}

fn gen_logs(r: &mut Rng) -> Option<Question> {
    let bases = [2i64, 3, 5, 10];
    let b = bases[r.below(4) as usize];
    let kmax = if b == 10 { 3 } else { 5 };
    let k = r.range(2, kmax);
    let v = b.pow(k as u32);
    match r.below(3) {
        0 => {
            let expr = format!("log_{b}({v})");
            Some(self_claim(Concept::Logarithms, "Work out", &expr, true, expr.clone(), k.to_string(), (k + 1).to_string()))
        }
        1 => {
            let prompt = format!("log_{b}(x) = {k}");
            Some(solve_q(Concept::Logarithms, &prompt, format!("x = {v}"), format!("x = {}", v * b)))
        }
        _ => {
            let expr = format!("log_{b}(1/{v})");
            Some(self_claim(Concept::Logarithms, "Work out", &expr, true, expr.clone(), (-k).to_string(), (1 - k).to_string()))
        }
    }
}

fn gen_trig(r: &mut Rng) -> Option<Question> {
    match r.below(3) {
        0 => {
            // Special values with rational results.
            let table: &[(&str, &str, i64, i64)] = &[
                ("sin", "pi/6", 1, 2),
                ("cos", "pi/3", 1, 2),
                ("tan", "pi/4", 1, 1),
                ("sin", "pi/2", 1, 1),
                ("cos", "0", 1, 1),
                ("sin", "0", 0, 1),
                ("cos", "pi/2", 0, 1),
                ("sin", "pi", 0, 1),
                ("cos", "pi", -1, 1),
                ("tan", "0", 0, 1),
            ];
            let (f, ang, p, qd) = table[r.below(table.len() as u64) as usize];
            let expr = format!("{f}({ang})");
            Some(self_claim(
                Concept::Trigonometry,
                "Work out",
                &expr,
                true,
                expr.clone(),
                rat(p, qd),
                rat(p + qd, qd),
            ))
        }
        1 => {
            let pairs: &[(&str, &str, &str)] = &[
                ("sin(x)^2 + cos(x)^2", "1", "0"),
                ("1 - sin(x)^2", "cos(x)^2", "sin(x)^2"),
                ("1 - cos(x)^2", "sin(x)^2", "cos(x)^2"),
                ("sec(x)^2 - tan(x)^2", "1", "0"),
                ("tan(x) * cos(x)", "sin(x)", "cos(x)"),
            ];
            let (lhs, ans, wrong) = pairs[r.below(pairs.len() as u64) as usize];
            Some(self_claim(Concept::Trigonometry, "Simplify", lhs, true, lhs.into(), ans.into(), wrong.into()))
        }
        _ => {
            let pairs: &[(&str, &str, &str)] = &[
                ("cos(x)^2 - sin(x)^2", "cos(2x)", "sin(2x)"),
                ("2sin(x)cos(x)", "sin(2x)", "cos(2x)"),
                ("sin(x)^2 - cos(x)^2", "-cos(2x)", "cos(2x)"),
            ];
            let (lhs, ans, wrong) = pairs[r.below(pairs.len() as u64) as usize];
            Some(self_claim(Concept::Trigonometry, "Simplify", lhs, true, lhs.into(), ans.into(), wrong.into()))
        }
    }
}

fn gen_geometry(r: &mut Rng) -> Option<Question> {
    match r.below(3) {
        0 => {
            // 3-4-5 scaled and translated, so the distance is whole.
            let s = r.range(1, 3);
            let (dx, dy) = (3 * s, 4 * s);
            let (x1, y1) = (r.range(-5, 8), r.range(-5, 8));
            let swap = r.chance(2);
            let (x2, y2) = if swap { (x1 + dy, y1 + dx) } else { (x1 + dx, y1 + dy) };
            let prefix = format!("distance(({x1}, {y1}), ({x2}, {y2}))");
            let prompt = format!("Distance between ({x1}, {y1}) and ({x2}, {y2})");
            Some(self_claim(
                Concept::Geometry,
                "Work out",
                &prompt,
                false,
                prefix,
                (5 * s).to_string(),
                (5 * s + 1).to_string(),
            ))
        }
        1 => {
            let (x1, y1) = (r.range(-6, 9), r.range(-6, 9));
            // Even sums keep the midpoint whole, usually.
            let (x2, y2) = (x1 + 2 * r.range(-6, 6), y1 + 2 * r.range(-6, 6));
            if x1 == x2 && y1 == y2 {
                return None;
            }
            let prefix = format!("midpoint(({x1}, {y1}), ({x2}, {y2}))");
            let prompt = format!("Midpoint of ({x1}, {y1}) and ({x2}, {y2})");
            let ans = format!("({}, {})", (x1 + x2) / 2, (y1 + y2) / 2);
            let wrong = format!("({}, {})", (x1 + x2) / 2 + 1, (y1 + y2) / 2);
            Some(self_claim(Concept::Geometry, "Work out", &prompt, false, prefix, ans, wrong))
        }
        _ => {
            let (x1, y1) = (r.range(-6, 9), r.range(-6, 9));
            if r.chance(4) {
                // Vertical: undefined slope.
                let y2 = y1 + r.range(1, 8);
                let prefix = format!("slope(({x1}, {y1}), ({x1}, {y2}))");
                let prompt = format!("Slope through ({x1}, {y1}) and ({x1}, {y2})");
                Some(self_claim(Concept::Geometry, "Work out", &prompt, false, prefix, "undefined".into(), "0".into()))
            } else {
                let dx = r.range(1, 6) * if r.chance(2) { -1 } else { 1 };
                let dy = r.range(-6, 6);
                if dy == 0 {
                    return None;
                }
                let (x2, y2) = (x1 + dx, y1 + dy);
                let prefix = format!("slope(({x1}, {y1}), ({x2}, {y2}))");
                let prompt = format!("Slope through ({x1}, {y1}) and ({x2}, {y2})");
                let (p, qd) = rat_pair(dy, dx);
                Some(self_claim(
                    Concept::Geometry,
                    "Work out",
                    &prompt,
                    false,
                    prefix,
                    rat(p, qd),
                    rat(p + qd, qd),
                ))
            }
        }
    }
}

fn gen_limits(r: &mut Rng) -> Option<Question> {
    match r.below(4) {
        0 => {
            // Direct substitution into a rational expression.
            let x0 = r.range(1, 6);
            let (a, b, c, d) = (r.range(1, 5), r.range(-4, 6), r.range(1, 4), r.range(-3, 6));
            if c * x0 + d == 0 {
                return None;
            }
            let expr = format!("({})/({})", lin(a, b), lin(c, d));
            let prefix = format!("lim_{{x->{x0}}} {expr}");
            let (p, qd) = rat_pair(a * x0 + b, c * x0 + d);
            Some(self_claim(
                Concept::Limits,
                "Find the limit",
                &prefix,
                true,
                prefix.clone(),
                rat(p, qd),
                rat(p + qd, qd),
            ))
        }
        1 => {
            // A removable hole: (x - a)(x + c) / (x - a) at x = a.
            let (a, c) = (r.range(1, 5), r.range(1, 5));
            if r.chance(2) {
                let expr = format!("(x^2 - {})/(x - {})", a * a, a);
                let prefix = format!("lim_{{x->{a}}} {expr}");
                Some(self_claim(
                    Concept::Limits,
                    "Find the limit",
                    &prefix,
                    true,
                    prefix.clone(),
                    (2 * a).to_string(),
                    (2 * a + 1).to_string(),
                ))
            } else {
                let num = poly(&[(1, 2), (c - a, 1), (-(a * c), 0)]);
                let expr = format!("({num})/(x - {a})");
                let prefix = format!("lim_{{x->{a}}} {expr}");
                Some(self_claim(
                    Concept::Limits,
                    "Find the limit",
                    &prefix,
                    true,
                    prefix.clone(),
                    (a + c).to_string(),
                    (a + c + 1).to_string(),
                ))
            }
        }
        2 => {
            let (a, b, c, d) = (r.range(1, 6), r.range(-5, 6), r.range(1, 6), r.range(-5, 6));
            let expr = format!("({})/({})", lin(a, b), lin(c, d));
            let prefix = format!("lim_{{x->inf}} {expr}");
            let (p, qd) = rat_pair(a, c);
            Some(self_claim(
                Concept::Limits,
                "Find the limit",
                &prefix,
                true,
                prefix.clone(),
                rat(p, qd),
                rat(p + qd, qd),
            ))
        }
        _ => {
            let a = r.range(1, 4);
            let expr = if a == 1 { "sin(x)/x".into() } else { format!("sin({a}x)/x") };
            let prefix = format!("lim_{{x->0}} {expr}");
            Some(self_claim(
                Concept::Limits,
                "Find the limit",
                &prefix,
                true,
                prefix.clone(),
                a.to_string(),
                (a + 1).to_string(),
            ))
        }
    }
}

fn gen_derivatives(r: &mut Rng) -> Option<Question> {
    let deriv = |body: String, ans: String, wrong: String| {
        let prefix = format!("d/dx ({body})");
        Question::new(
            Concept::Derivatives,
            "Differentiate",
            &body,
            true,
            Kind::SelfClaim,
            Vec::new(),
            Some(prefix),
            ans,
            wrong,
        )
    };
    match r.below(3) {
        0 => {
            // Polynomial by the power rule.
            let mut terms: Vec<(i64, u32)> = Vec::new();
            let n1 = r.range(2, 4);
            terms.push((r.range(1, 5) * if r.chance(3) { -1 } else { 1 }, n1 as u32));
            if r.chance(2) {
                terms.push((r.range(1, 6), 1));
            } else {
                terms.push((r.range(1, 5), 1));
            }
            if r.chance(2) {
                terms.push((r.range(-5, 6), 0));
            }
            terms.sort_by_key(|t| std::cmp::Reverse(t.1));
            let body = poly(&terms);
            let dterms: Vec<(i64, u32)> = terms
                .iter()
                .filter(|&&(_, p)| p > 0)
                .map(|&(c, p)| (c * p as i64, p - 1))
                .collect();
            if dterms.is_empty() {
                return None;
            }
            let ans = poly(&dterms);
            let mut wterms = dterms.clone();
            wterms[0].0 += 1;
            Some(deriv(body, ans, poly(&wterms)))
        }
        1 => {
            match r.below(3) {
                0 => Some(deriv("1/x".into(), "-1/x^2".into(), "1/x^2".into())),
                1 => Some(deriv("1/x^2".into(), "-1/x^3".into(), "1/x^3".into())),
                _ => {
                    let (a, b) = (r.range(1, 9), r.range(1, 9));
                    let body = format!("{}{}", factor(1, a), factor(1, b));
                    let ans = poly(&[(2, 1), (a + b, 0)]);
                    let wrong = poly(&[(2, 1), (a + b + 1, 0)]);
                    Some(deriv(body, ans, wrong))
                }
            }
        }
        _ => {
            let a = r.range(1, 4);
            match r.below(4) {
                0 => {
                    let body = if a == 1 { "sin(x)".into() } else { format!("sin({a}x)") };
                    let ans = if a == 1 { "cos(x)".into() } else { format!("{a}cos({a}x)") };
                    Some(deriv(body, ans.clone(), ans.replacen("cos", "sin", 1)))
                }
                1 => {
                    let body = if a == 1 { "cos(x)".into() } else { format!("cos({a}x)") };
                    let ans = if a == 1 { "-sin(x)".into() } else { format!("-{}sin({a}x)", a) };
                    let wrong = ans.replacen('-', "", 1);
                    Some(deriv(body, ans, wrong))
                }
                2 => {
                    let body = if a == 1 { "e^x".into() } else { format!("e^({a}x)") };
                    let ans = if a == 1 { "e^x".into() } else { format!("{a}e^({a}x)") };
                    let wrong = if a == 1 { "e^(2x)".into() } else { format!("e^({a}x)") };
                    Some(deriv(body, ans, wrong))
                }
                _ => {
                    let body = if a == 1 { "ln(x)".into() } else { format!("ln({a}x)") };
                    Some(deriv(body, "1/x".into(), "x".into()))
                }
            }
        }
    }
}

fn gen_integrals(r: &mut Rng) -> Option<Question> {
    let anti = |body: String, ans: String, wrong: String| {
        let prefix = format!("∫({body}) dx");
        Question::new(
            Concept::Integrals,
            "Integrate",
            &body,
            true,
            Kind::SelfClaim,
            Vec::new(),
            Some(prefix),
            ans,
            wrong,
        )
    };
    match r.below(4) {
        0 => {
            // Power rule: ax^n term plus a constant term.
            let (a, n) = (r.range(1, 6), r.range(1, 3));
            let b = r.range(1, 8);
            let body = poly(&[(a, n as u32), (b, 0)]);
            let ans = format!(
                "{} + {}",
                {
                    let (p, qd) = rat_pair(a, n + 1);
                    if qd == 1 {
                        match n + 1 {
                            1 => "x".to_string(),
                            2 => format!("{p}x^2"),
                            e => format!("{p}x^{e}"),
                        }
                    } else {
                        format!("{}/{}x^{}", p, qd, n + 1)
                    }
                },
                {
                    let (p, qd) = rat_pair(b, 1);
                    let _ = qd;
                    format!("{p}x")
                }
            );
            let wrong = format!("{ans} + x");
            Some(anti(body, ans, wrong))
        }
        1 => match r.below(5) {
            0 => Some(anti("sin(x)".into(), "-cos(x)".into(), "cos(x)".into())),
            1 => Some(anti("cos(x)".into(), "sin(x)".into(), "-sin(x)".into())),
            2 => Some(anti("e^x".into(), "e^x".into(), "-e^x".into())),
            3 => {
                let a = r.range(2, 4);
                Some(anti(format!("e^({a}x)"), format!("e^({a}x)/{a}"), format!("e^({a}x)")))
            }
            _ => Some(anti("1/x".into(), "ln(x)".into(), "ln(x)^2".into())),
        },
        2 => {
            // Simple substitution: (ax + b)^n.
            let (a, b, n) = (r.range(2, 3), r.range(-4, 5), r.range(2, 3));
            if b == 0 {
                return None;
            }
            let inner = lin(a, b);
            let body = format!("({inner})^{n}");
            let ans = format!("({inner})^{}/{}", n + 1, a * (n + 1));
            let wrong = format!("({inner})^{}/{}", n + 1, n + 1);
            Some(anti(body, ans, wrong))
        }
        _ => {
            // A simple definite integral over 0..h (or 1..h).
            let (a, n) = (r.range(1, 5), r.range(1, 3));
            let lo = if r.chance(2) { 0 } else { 1 };
            let hi = lo + r.range(1, 2);
            let integrand = poly(&[(a, n as u32)]);
            let prefix = format!("∫{lo}^{hi} {integrand} dx");
            let num = a * (hi.pow(n as u32 + 1) - lo.pow(n as u32 + 1));
            let (p, qd) = rat_pair(num, n + 1);
            Some(self_claim(
                Concept::Integrals,
                "Integrate",
                &prefix,
                true,
                prefix.clone(),
                rat(p, qd),
                rat(p + qd, qd),
            ))
        }
    }
}

fn gen_units(r: &mut Rng) -> Option<Question> {
    // (from, to, from-values that convert cleanly, answer for each from)
    let convert = |from_val: i64, from_u: &str, to_val: (i64, i64), to_u: &str| {
        let prefix = format!("{from_val} {from_u}");
        let prompt = format!("Convert {from_val} {from_u} to {to_u}");
        self_claim(
            Concept::Units,
            "Convert",
            &prompt,
            false,
            prefix,
            format!("{} {to_u}", rat(to_val.0, to_val.1)),
            format!("{} {to_u}", rat(to_val.0 + to_val.1, to_val.1)),
        )
    };
    match r.below(3) {
        0 => match r.below(4) {
            0 => {
                let v = r.range(1, 40);
                Some(convert(v, "m", (v * 100, 1), "cm"))
            }
            1 => {
                let v = r.range(1, 40);
                Some(convert(v * 100, "cm", (v, 1), "m"))
            }
            2 => {
                let v = r.range(1, 20);
                Some(convert(v, "km", (v * 1000, 1), "m"))
            }
            _ => {
                let v = r.range(1, 60);
                Some(convert(v, "m", (v * 1000, 1), "mm"))
            }
        },
        1 => match r.below(4) {
            0 => {
                let v = r.range(1, 30);
                Some(convert(v, "kg", (v * 1000, 1), "g"))
            }
            1 => {
                let v = r.range(1, 30);
                Some(convert(v, "L", (v * 1000, 1), "mL"))
            }
            2 => {
                let v = r.range(1, 24);
                Some(convert(v, "h", (v * 60, 1), "min"))
            }
            _ => {
                let v = r.range(1, 30);
                Some(convert(v, "min", (v * 60, 1), "s"))
            }
        },
        _ => {
            if r.chance(2) {
                let v = [18i64, 36, 54, 72, 90][r.below(5) as usize];
                Some(convert(v, "km/h", (v * 5, 18), "m/s"))
            } else {
                let v = r.range(1, 30) * 5;
                Some(convert(v, "m/s", (v * 18, 5), "km/h"))
            }
        }
    }
}

fn generate(topic: Concept, r: &mut Rng) -> Option<Question> {
    Some(match topic {
        Concept::Arithmetic => gen_arithmetic(r)?,
        Concept::LinearEquations => gen_linear(r)?,
        Concept::Expanding => gen_expanding(r)?,
        Concept::Factoring => gen_factoring(r)?,
        Concept::Quadratics => gen_quadratics(r)?,
        Concept::Systems => gen_systems(r)?,
        Concept::Inequalities => gen_inequalities(r)?,
        Concept::Exponents => gen_exponents(r)?,
        Concept::Logarithms => gen_logs(r)?,
        Concept::Trigonometry => gen_trig(r)?,
        Concept::Geometry => gen_geometry(r)?,
        Concept::Limits => gen_limits(r)?,
        Concept::Derivatives => gen_derivatives(r)?,
        Concept::Integrals => gen_integrals(r)?,
        Concept::Units => gen_units(r)?,
    })
}

/// A practice set for a topic, deterministic from the seed. Every
/// question in it has been verified by the exact checker (see
/// `verified`); generators the checker cannot verify are dropped here,
/// never offered.
pub fn set(topic: Concept, seed: u64, count: usize) -> Vec<Question> {
    let mut r = Rng::new(seed ^ fnv(&[topic.name(), "practice"]));
    let mut out: Vec<Question> = Vec::new();
    let mut tries = 0;
    while out.len() < count && tries < count * 80 + 120 {
        tries += 1;
        let Some(q) = generate(topic, &mut r) else { continue };
        if out.iter().any(|o| o.id == q.id) {
            continue;
        }
        if verified(&q) {
            out.push(q);
        }
    }
    out
}

/// A set that serves past misses for the topic first (until answered
/// right, when they leave the store), then fresh questions.
pub fn set_including(topic: Concept, seed: u64, count: usize, misses: &[Question]) -> Vec<Question> {
    let mut out: Vec<Question> = misses
        .iter()
        .filter(|q| q.topic == topic)
        .take(count)
        .cloned()
        .collect();
    if out.len() < count {
        for q in set(topic, seed, count) {
            if out.len() >= count {
                break;
            }
            if !out.iter().any(|o| o.id == q.id) {
                out.push(q);
            }
        }
    }
    out
}

/// The SM-2 style review schedule shared by math misses and quiz cards:
/// ease starts at 2.5 with a floor of 1.3, the first intervals are 1 and
/// 6 days, then interval times ease with half-up rounding, capped at
/// 365 days. A miss is due again today and restarts the repetitions.
/// Late reviews schedule from the actual review day. Days are calendar
/// days since the epoch; a clock that goes backwards cannot panic.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Sched {
    pub ease: f64,
    pub reps: u32,
    pub interval: i64,
    pub due: i64,
}

impl Default for Sched {
    fn default() -> Self {
        Sched { ease: 2.5, reps: 0, interval: 0, due: 0 }
    }
}

impl Sched {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_due(&self, today: i64) -> bool {
        self.due <= today
    }

    pub fn review(&mut self, right: bool, today: i64) {
        if !right {
            self.reps = 0;
            self.interval = 0;
            self.due = today;
            return;
        }
        let ease = if self.ease.is_finite() { self.ease.max(1.3) } else { 2.5 };
        self.ease = ease;
        let next = match self.reps {
            0 => 1,
            1 => 6,
            _ => {
                let scaled = (self.interval as f64) * ease;
                // Half-up for the non-negative values intervals take.
                let rounded = if scaled >= 0.0 {
                    (scaled + 0.5).floor()
                } else {
                    (scaled - 0.5).ceil()
                };
                if rounded.is_finite() {
                    rounded as i64
                } else {
                    365
                }
            }
        };
        self.interval = next.clamp(1, 365);
        self.reps = self.reps.saturating_add(1);
        self.due = today.saturating_add(self.interval);
    }
}

/// A stored math miss: the exact question, with its schedule.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Miss {
    pub q: Question,
    pub sched: Sched,
}

/// A stored quiz card schedule, keyed by note and the hash of the pair's
/// text. The text itself lives in the note, never here.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CardEntry {
    pub note: Id,
    pub hash: u64,
    pub sched: Sched,
}

const STORE_VERSION: u8 = 1;
const MAX_MISSES: usize = 500;
const MAX_CARDS: usize = 2000;
const MAX_BYTES: u64 = 1 << 20;

/// The practice store: past misses and quiz-card schedules, in one
/// versioned file in the app's private folder.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Store {
    version: u8,
    misses: Vec<Miss>,
    cards: Vec<CardEntry>,
    #[serde(skip)]
    dirty: bool,
}

impl Default for Store {
    fn default() -> Self {
        Store { version: STORE_VERSION, misses: Vec::new(), cards: Vec::new(), dirty: false }
    }
}

impl Store {
    fn fresh() -> Self {
        Store::default()
    }

    /// Loads the store from `dir`. A file that will not open is set
    /// aside as `practice.unreadable`, never overwritten.
    pub fn load(dir: &Path) -> Store {
        let path = dir.join("practice.json");
        let bytes = match std::fs::read(&path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Store::fresh(),
            // There, but unreadable: set aside below like any other bad file.
            Err(_) => Vec::new(),
        };
        let parsed = if (bytes.len() as u64) > MAX_BYTES {
            None
        } else {
            serde_json::from_slice::<Store>(&bytes).ok().filter(|s| s.version == STORE_VERSION)
        };
        match parsed {
            Some(mut s) => {
                s.dirty = false;
                s
            }
            None => {
                let aside = dir.join("practice.unreadable");
                let _ = std::fs::remove_file(&aside);
                let _ = std::fs::rename(&path, &aside);
                Store::fresh()
            }
        }
    }

    /// Writes the store atomically, the way the notes files are written.
    pub fn save(&self, dir: &Path) -> std::io::Result<()> {
        let text = serde_json::to_string(self)?;
        let tmp = dir.join("practice.new.json");
        std::fs::write(&tmp, text)?;
        std::fs::rename(&tmp, dir.join("practice.json"))?;
        Ok(())
    }

    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    pub fn mark_saved(&mut self) {
        self.dirty = false;
    }

    /// Records a decided miss. Re-missing the same question refreshes it.
    pub fn record_miss(&mut self, q: &Question, today: i64) {
        if let Some(m) = self.misses.iter_mut().find(|m| m.q.id == q.id) {
            m.q = q.clone();
            m.sched.review(false, today);
        } else {
            let mut sched = Sched::new();
            sched.review(false, today);
            self.misses.push(Miss { q: q.clone(), sched });
            if self.misses.len() > MAX_MISSES {
                let drop_at = self.misses.len() - MAX_MISSES;
                self.misses.drain(0..drop_at);
            }
        }
        self.dirty = true;
    }

    /// A question answered right leaves the miss list.
    pub fn record_right(&mut self, id: u64) {
        let before = self.misses.len();
        self.misses.retain(|m| m.q.id != id);
        if self.misses.len() != before {
            self.dirty = true;
        }
    }

    pub fn misses(&self) -> &[Miss] {
        &self.misses
    }

    /// Past misses for one topic, oldest first.
    pub fn misses_for(&self, topic: Concept) -> Vec<Question> {
        self.misses.iter().filter(|m| m.q.topic == topic).map(|m| m.q.clone()).collect()
    }

    pub fn topic_due(&self, topic: Concept, today: i64) -> usize {
        self.misses
            .iter()
            .filter(|m| m.q.topic == topic && m.sched.is_due(today))
            .count()
    }

    /// Syncs one note's card schedules with the pairs its text now
    /// yields: editing a pair retires the old card, a new pair starts due.
    pub fn sync_cards(&mut self, note: Id, hashes: &[u64], today: i64) {
        let before = self.cards.len();
        self.cards.retain(|c| c.note != note || hashes.contains(&c.hash));
        for &h in hashes {
            if !self.cards.iter().any(|c| c.note == note && c.hash == h) {
                let mut sched = Sched::new();
                sched.due = today;
                self.cards.push(CardEntry { note, hash: h, sched });
            }
        }
        if self.cards.len() > MAX_CARDS {
            let drop_at = self.cards.len() - MAX_CARDS;
            self.cards.drain(0..drop_at);
        }
        if self.cards.len() != before {
            self.dirty = true;
        }
    }

    pub fn card_sched(&self, note: Id, hash: u64) -> Option<&Sched> {
        self.cards.iter().find(|c| c.note == note && c.hash == hash).map(|c| &c.sched)
    }

    pub fn review_card(&mut self, note: Id, hash: u64, right: bool, today: i64) {
        if let Some(c) = self.cards.iter_mut().find(|c| c.note == note && c.hash == hash) {
            c.sched.review(right, today);
            self.dirty = true;
        }
    }

    pub fn cards(&self) -> &[CardEntry] {
        &self.cards
    }

    /// Drops cards whose note is gone for good. Trashed notes keep
    /// theirs (hidden at read time); deleted notes lose them here.
    pub fn retain_notes(&mut self, live: &[Id]) {
        let before = self.cards.len();
        self.cards.retain(|c| live.contains(&c.note));
        if self.cards.len() != before {
            self.dirty = true;
        }
    }

    /// How much is due today over notes whose cards may be shown
    /// (`visible` holds the note ids that count: present, not trashed,
    /// not locked).
    pub fn due_count(&self, today: i64, visible: &[Id]) -> usize {
        let math = self.misses.iter().filter(|m| m.sched.is_due(today)).count();
        let quiz = self
            .cards
            .iter()
            .filter(|c| c.sched.is_due(today) && visible.contains(&c.note))
            .count();
        math + quiz
    }

    /// Merges a restored backup's store without duplicates. `known` is
    /// every (note, pair hash) the current notes yield, so a card from
    /// the backup re-keys to the note that now holds its pair, under
    /// whatever id that note has here.
    pub fn merge(&mut self, other: Store, known: &[(Id, u64)]) {
        for m in other.misses {
            if !self.misses.iter().any(|x| x.q.id == m.q.id) {
                self.misses.push(m);
                self.dirty = true;
            }
        }
        if self.misses.len() > MAX_MISSES {
            let drop_at = self.misses.len() - MAX_MISSES;
            self.misses.drain(0..drop_at);
        }
        for c in other.cards {
            let target = if known.contains(&(c.note, c.hash)) {
                Some(c.note)
            } else {
                known.iter().find(|&&(_, h)| h == c.hash).map(|&(n, _)| n)
            };
            let Some(note) = target else { continue };
            if !self.cards.iter().any(|x| x.note == note && x.hash == c.hash) {
                self.cards.push(CardEntry { note, hash: c.hash, sched: c.sched });
                self.dirty = true;
            }
        }
        if self.cards.len() > MAX_CARDS {
            let drop_at = self.cards.len() - MAX_CARDS;
            self.cards.drain(0..drop_at);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn skeleton(prompt: &str) -> String {
        prompt
            .chars()
            .map(|c| if c.is_ascii_digit() { '#' } else { c })
            .collect::<String>()
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    }

    #[test]
    fn every_topic_set_is_checked_by_the_checker() {
        for topic in Concept::ALL {
            let mut shapes = std::collections::HashSet::new();
            for seed in 0..200u64 {
                let qs = set(topic, seed, 5);
                assert_eq!(qs.len(), 5, "{topic:?} seed {seed} gave {} questions", qs.len());
                for q in &qs {
                    assert_eq!(q.topic, topic);
                    assert_eq!(
                        grade(q, &q.answer),
                        Verdict::Right,
                        "{topic:?} seed {seed}: known answer {:?} for {:?} not right",
                        q.answer,
                        q.prompt
                    );
                    assert_ne!(
                        grade(q, &q.wrong),
                        Verdict::Right,
                        "{topic:?} seed {seed}: planted wrong {:?} for {:?} judged right",
                        q.wrong,
                        q.prompt
                    );
                    assert_eq!(grade(q, ""), Verdict::Empty);
                    assert_eq!(grade(q, "   "), Verdict::Empty);
                    shapes.insert(skeleton(&q.prompt));
                }
            }
            assert!(
                shapes.len() >= 3,
                "{topic:?} has only {} prompt shapes in 200 seeds",
                shapes.len()
            );
        }
    }

    #[test]
    fn sets_are_deterministic_and_misses_come_first() {
        let a = set(Concept::Quadratics, 42, 5);
        let b = set(Concept::Quadratics, 42, 5);
        assert_eq!(a, b);
        let miss = a[0].clone();
        let with = set_including(Concept::Quadratics, 42, 5, std::slice::from_ref(&miss));
        assert_eq!(with[0].id, miss.id);
        assert_eq!(with.len(), 5);
        let ids: Vec<u64> = with.iter().map(|q| q.id).collect();
        let mut sorted = ids.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(ids.len(), sorted.len(), "duplicate ids in set");
    }

    #[test]
    fn equivalent_forms_are_right_and_restatements_are_not_there_yet() {
        let quad = set(Concept::Quadratics, 7, 5).into_iter().find(|q| q.answer.contains(" or ")).unwrap();
        let swapped: String = quad
            .answer
            .split(" or ")
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect::<Vec<_>>()
            .join(" or ");
        assert_eq!(grade(&quad, &swapped), Verdict::Right);
        assert_eq!(grade(&quad, &quad.prompt), Verdict::NotThereYet);

        let half = Question::new(
            Concept::Arithmetic,
            "Work out",
            "1/4 + 1/4",
            true,
            Kind::Compute,
            vec!["x = 1/4 + 1/4".into()],
            None,
            "1/2".into(),
            "3/2".into(),
        );
        assert_eq!(grade(&half, "0.5"), Verdict::Right);
        assert_eq!(grade(&half, "1/2"), Verdict::Right);
        assert_eq!(grade(&half, "x = 0.5"), Verdict::Right);
        assert_eq!(grade(&half, "1/4 + 1/4"), Verdict::NotThereYet);

        let factor = set(Concept::Factoring, 3, 5).into_iter().next().unwrap();
        assert_eq!(grade(&factor, &factor.prompt), Verdict::NotThereYet);
        assert_eq!(grade(&factor, &factor.answer), Verdict::Right);

        let deriv = set(Concept::Derivatives, 11, 5).into_iter().next().unwrap();
        assert_eq!(grade(&deriv, "d/dx (x^2)"), Verdict::NotThereYet);

        let integ = set(Concept::Integrals, 11, 5).into_iter().next().unwrap();
        assert_eq!(grade(&integ, "∫ x dx"), Verdict::NotThereYet);
    }

    #[test]
    fn schedule_follows_sm2_shapes() {
        let mut s = Sched::new();
        assert_eq!((s.ease, s.reps, s.interval), (2.5, 0, 0));
        s.review(true, 100);
        assert_eq!((s.reps, s.interval, s.due), (1, 1, 101));
        s.review(true, 101);
        assert_eq!((s.reps, s.interval, s.due), (2, 6, 107));
        s.review(true, 107);
        assert_eq!((s.reps, s.interval, s.due), (3, 15, 122));
        // A miss restarts repetition and is due again today.
        s.review(false, 122);
        assert_eq!((s.reps, s.interval, s.due), (0, 0, 122));
        s.review(true, 122);
        assert_eq!((s.reps, s.interval, s.due), (1, 1, 123));
        // Half-up rounding: 7 * 2.5 = 17.5 -> 18.
        let mut h = Sched { ease: 2.5, reps: 2, interval: 7, due: 0 };
        h.review(true, 10);
        assert_eq!(h.interval, 18);
        // The 365-day cap and the 1.3 ease floor.
        let mut cap = Sched { ease: 1.0, reps: 9, interval: 365, due: 0 };
        cap.review(true, 10);
        assert_eq!(cap.interval, 365);
        assert_eq!(cap.ease, 1.3);
        // Late reviews schedule from the actual review day.
        let mut late = Sched { ease: 2.5, reps: 1, interval: 6, due: 10 };
        late.review(true, 100);
        assert_eq!(late.due, 106);
        // A clock going backwards does not panic.
        let mut back = Sched::new();
        back.review(true, -50);
        assert_eq!(back.due, -49);
        let mut huge = Sched { ease: f64::INFINITY, reps: 3, interval: i64::MAX, due: 0 };
        huge.review(true, i64::MAX - 10);
        assert_eq!(huge.interval, 365);
    }

    #[test]
    fn store_round_trips_sets_aside_and_merges() {
        let dir = std::env::temp_dir().join(format!("smartnotes-practice-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let q = set(Concept::Arithmetic, 5, 5).into_iter().next().unwrap();
        let mut store = Store::fresh();
        store.record_miss(&q, 200);
        assert_eq!(store.misses_for(Concept::Arithmetic).len(), 1);
        assert_eq!(store.topic_due(Concept::Arithmetic, 200), 1);
        store.save(&dir).unwrap();
        let loaded = Store::load(&dir);
        assert_eq!(loaded.misses().len(), 1);
        assert_eq!(loaded.misses()[0].q.id, q.id);
        // Answered right: the miss leaves.
        let mut loaded = loaded;
        loaded.record_right(q.id);
        assert!(loaded.misses().is_empty());
        // A file that will not open is set aside, not overwritten.
        std::fs::write(dir.join("practice.json"), "not json").unwrap();
        let fresh = Store::load(&dir);
        assert!(fresh.misses().is_empty());
        assert!(dir.join("practice.unreadable").exists());
        assert!(!dir.join("practice.json").exists());
        // Merge adds without duplicating.
        let mut a = Store::fresh();
        a.record_miss(&q, 200);
        let mut b = Store::fresh();
        b.record_miss(&q, 200);
        let other_q = set(Concept::Arithmetic, 6, 5).into_iter().next().unwrap();
        b.record_miss(&other_q, 200);
        a.merge(b, &[]);
        assert_eq!(a.misses().len(), 2);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn cards_sync_retire_and_rekey_on_merge() {
        let mut store = Store::fresh();
        let note: Id = 77;
        store.sync_cards(note, &[10, 20], 200);
        assert_eq!(store.cards().len(), 2);
        assert_eq!(store.due_count(200, &[note]), 2);
        store.review_card(note, 10, true, 200);
        assert_eq!(store.card_sched(note, 10).unwrap().due, 201);
        // Editing the note retires the changed pair.
        store.sync_cards(note, &[30], 200);
        assert_eq!(store.cards().len(), 1);
        assert_eq!(store.cards()[0].hash, 30);
        // Deleting the note forever drops its cards via retain_notes.
        store.retain_notes(&[1]);
        assert!(store.cards().is_empty());
        // Merge re-keys by pair hash to the note that holds the pair now.
        let mut other = Store::fresh();
        other.sync_cards(99, &[55], 200);
        let mut mine = Store::fresh();
        mine.merge(other, &[(5, 55)]);
        assert_eq!(mine.cards().len(), 1);
        assert_eq!(mine.cards()[0].note, 5);
        mine.merge(Store::fresh(), &[(5, 55)]);
        assert_eq!(mine.cards().len(), 1);
    }
}
