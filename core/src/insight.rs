//! Where a wrong step slips, and what lies between two right steps.
//!
//! Pure functions over checker text. Nothing here can change a verdict:
//! every candidate is only ever offered after the existing checker proves
//! the repaired line, or proves every shown line in sequence, and any
//! doubt (several single changes, an unparseable line, work past the
//! budget) refuses rather than guesses. Calculus 1 is the ceiling.

use crate::math::{check_step, is_derivative, parse, AngleUnit, Expr, Polynomial, Rational, Step};

const MAX_BYTES: usize = 400;
const MAX_TERMS: usize = 8;
const MAX_DEGREE: usize = 6;
const MAX_BETWEEN: usize = 5;

/// Which side of the equals sign a slipped term sits on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

impl Side {
    fn word(self) -> &'static str {
        match self {
            Side::Left => "left",
            Side::Right => "right",
        }
    }
    fn dir(self) -> i32 {
        match self {
            Side::Left => 1,
            Side::Right => -1,
        }
    }
}

/// What kind of slip the single proved change repairs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlipKind {
    Sign,
    DroppedTerm,
    Arithmetic,
    Distribution,
    Exponent,
    LostSolution,
    DerivativeRule,
}

/// One proved single change: the term at `term_index` on one side.
/// `start`/`end` are byte offsets in the line; for a dropped term the
/// span is empty at the place the term belongs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    pub side: Side,
    pub term_index: usize,
    pub kind: SlipKind,
    pub start: usize,
    pub end: usize,
    /// The whole line with that one change made, as the checker proved it.
    pub fixed: String,
}

/// A wrong line and the proved line it should have been, with the stretch
/// that changed in each. Byte offsets; `wrong` is empty where something was
/// left out, `right` where something has to go.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Correction {
    pub line: String,
    pub wrong: std::ops::Range<usize>,
    pub right: std::ops::Range<usize>,
    /// Only one single change repairs the line, so `wrong` is the mistake
    /// and may be pointed at. Otherwise another small change would repair it
    /// too, and only the corrected line may be shown.
    pub sure: bool,
}

/// The proved correction of `line` against `previous`, or nothing when no
/// small change is proved to repair it.
pub fn correction(previous: &str, line: &str) -> Option<Correction> {
    if let Some(slip) = locate(previous, line) {
        let right = slip.start..slip.fixed.len().checked_sub(line.len() - slip.end)?;
        return Some(Correction { line: slip.fixed, wrong: slip.start..slip.end, right, sure: true });
    }
    let crate::hint::Hint::Repair(r) = crate::hint::hint(previous, line)? else { return None };
    let byte = |n: usize| line.char_indices().nth(n).map_or(line.len(), |(i, _)| i);
    let (start, end) = (byte(r.start), byte(r.end));
    Some(Correction { line: r.apply(line)?, wrong: start..end, right: start..start + r.to.len(), sure: false })
}

/// The first-level hint for a located slip: where to look and what kind
/// of slip it may be. It never carries the correction or any value from
/// it, so it is safe to show before the answer.
pub fn located_hint(located: &Located) -> String {
    let side = located.side.word();
    match located.kind {
        SlipKind::Sign => format!("Check the sign on the {side} side."),
        SlipKind::DroppedTerm => format!("Check for a missing term on the {side} side."),
        SlipKind::Arithmetic => format!("Check the arithmetic on the {side} side."),
        SlipKind::Distribution => {
            format!("Check whether every term was spread on the {side} side.")
        }
        SlipKind::Exponent => format!("Check the exponent on the {side} side."),
        SlipKind::LostSolution => {
            format!("Check whether a solution went missing on the {side} side.")
        }
        SlipKind::DerivativeRule => {
            format!("Check which derivative rule fits on the {side} side.")
        }
    }
}

// ---- polynomials as plain coefficient lists (index is the power) ----

type Poly = Vec<Rational>;

fn coeff(p: &Poly, d: usize) -> Rational {
    p.get(d).copied().unwrap_or(Rational::ZERO)
}

fn degree(p: &Poly) -> Option<usize> {
    (0..p.len()).rev().find(|&d| !coeff(p, d).is_zero())
}

fn trim(mut p: Poly) -> Poly {
    while p.last().is_some_and(|c| c.is_zero()) {
        p.pop();
    }
    p
}

fn padd(a: &Poly, b: &Poly) -> Option<Poly> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for d in 0..n {
        out.push(coeff(a, d).plus(coeff(b, d))?);
    }
    Some(trim(out))
}

fn psub(a: &Poly, b: &Poly) -> Option<Poly> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for d in 0..n {
        out.push(coeff(a, d).minus(coeff(b, d))?);
    }
    Some(trim(out))
}

fn pscale(a: &Poly, k: Rational) -> Option<Poly> {
    let mut out = Vec::with_capacity(a.len());
    for &c in a {
        out.push(c.times(k)?);
    }
    Some(trim(out))
}

fn poly_of(e: &Expr) -> Option<Poly> {
    let p = Polynomial::from_expr(e).ok()?;
    let top = p.degree().unwrap_or(0);
    if top > MAX_DEGREE {
        return None;
    }
    let mut out = Vec::with_capacity(top + 1);
    for d in 0..=top {
        out.push(p.coeff(d));
    }
    Some(trim(out))
}

fn monomial(p: &Poly) -> Option<(Rational, usize)> {
    let d = degree(p)?;
    if p.iter().filter(|c| !c.is_zero()).count() == 1 {
        Some((coeff(p, d), d))
    } else {
        None
    }
}

fn is_single_monomial(p: &Poly) -> bool {
    monomial(p).is_some()
}

/// A whole-number scale or its reciprocal: the scales a written step
/// plausibly carries (whole both sides, or divide both sides by a
/// whole number). Other scales are arithmetic coincidences.
fn whole_scale(k: Rational) -> bool {
    if k.is_zero() {
        return false;
    }
    let (n, d) = (k.numer(), k.denom());
    let ok = |v: i128| v != 0 && v.unsigned_abs() <= 128;
    (d == 1 && ok(n)) || (n.abs() <= 1 && ok(d))
}

// ---- rendering polynomials and expressions back to checker text ----

fn rat_text(r: Rational) -> String {
    if r.denom() == 1 {
        r.numer().to_string()
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

fn coeff_text(c: Rational, with_var: bool) -> String {
    let a = c.numer().abs();
    if with_var {
        if a == c.denom() {
            String::new()
        } else if c.denom() == 1 {
            a.to_string()
        } else {
            format!("({a}/{})", c.denom())
        }
    } else if c.denom() == 1 {
        a.to_string()
    } else {
        format!("{a}/{}", c.denom())
    }
}

/// A polynomial side as text: descending powers, `3x - 6 + 4` style.
fn render_poly(p: &Poly) -> String {
    let mut out = String::new();
    let top = degree(p);
    let Some(top) = top else { return "0".into() };
    for d in (0..=top).rev() {
        let c = coeff(p, d);
        if c.is_zero() {
            continue;
        }
        let var = match d {
            0 => String::new(),
            1 => "x".into(),
            _ => format!("x^{d}"),
        };
        let body = format!("{}{var}", coeff_text(c, d > 0));
        if out.is_empty() {
            if c.numer() < 0 {
                out.push('-');
            }
            out.push_str(&body);
        } else {
            out.push_str(if c.numer() < 0 { " - " } else { " + " });
            out.push_str(&body);
        }
    }
    if out.is_empty() { "0".into() } else { out }
}

/// A replacement term as it must appear inside a side: indexed terms
/// after the first carry their join sign.
fn signed_term(p: &Poly, index: usize) -> String {
    let body = render_poly(p);
    if index == 0 {
        body
    } else if let Some(rest) = body.strip_prefix('-') {
        format!(" - {rest}")
    } else {
        format!(" + {body}")
    }
}

fn num_text(r: &Rational) -> String {
    if r.denom() == 1 {
        r.numer().to_string()
    } else {
        format!("({}/{})", r.numer(), r.denom())
    }
}

/// An expression as checker text, with just enough parentheses for the
/// parser to read it back as the same tree.
fn render_expr(e: &Expr) -> String {
    expr_at(e, 0)
}

fn expr_at(e: &Expr, min_prec: u8) -> String {
    match e {
        Expr::Number(r) => {
            if r.numer() < 0 && min_prec > 1 {
                format!("({})", rat_text(*r))
            } else {
                rat_text(*r)
            }
        }
        Expr::X => "x".into(),
        Expr::Pi => "pi".into(),
        Expr::E => "e".into(),
        Expr::Neg(inner) => {
            let body = expr_at(inner, 3);
            let body = if matches!(inner.as_ref(), Expr::Add(..) | Expr::Sub(..)) {
                format!("({body})")
            } else {
                body
            };
            format!("-{body}")
        }
        Expr::Add(..) | Expr::Sub(..) => {
            let s = render_sum(e);
            if min_prec > 1 { format!("({s})") } else { s }
        }
        Expr::Mul(..) => {
            let s = render_product(e);
            if min_prec > 2 { format!("({s})") } else { s }
        }
        Expr::Div(a, b) => {
            let num = expr_at(a, 3);
            let den = match b.as_ref() {
                Expr::Number(r) if r.numer() >= 0 => rat_text(*r),
                Expr::X | Expr::Pow(..) | Expr::Sqrt(_) => expr_at(b, 0),
                _ => format!("({})", expr_at(b, 0)),
            };
            let s = format!("{num}/{den}");
            if min_prec > 2 { format!("({s})") } else { s }
        }
        Expr::Pow(base, n) => {
            let b = match base.as_ref() {
                Expr::X => expr_at(base, 0),
                Expr::Number(r) if r.numer() >= 0 => expr_at(base, 0),
                Expr::Sqrt(_) | Expr::Sin(_) | Expr::Cos(_) => expr_at(base, 0),
                _ => format!("({})", expr_at(base, 0)),
            };
            if *n >= 0 {
                format!("{b}^{n}")
            } else {
                format!("{b}^({n})")
            }
        }
        Expr::Exp(a, b) => format!("{}^({})", expr_at(a, 4), expr_at(b, 0)),
        Expr::Sqrt(a) => format!("sqrt({})", expr_at(a, 0)),
        Expr::Abs(a) => format!("|{}|", expr_at(a, 0)),
        Expr::Log { base, arg } => {
            format!("log_{}({})", expr_at(base, 4), expr_at(arg, 0))
        }
        Expr::Sin(a) => format!("sin({})", expr_at(a, 0)),
        Expr::Cos(a) => format!("cos({})", expr_at(a, 0)),
        Expr::Tan(a) => format!("tan({})", expr_at(a, 0)),
        Expr::Sec(a) => format!("sec({})", expr_at(a, 0)),
        Expr::Csc(a) => format!("csc({})", expr_at(a, 0)),
        Expr::Cot(a) => format!("cot({})", expr_at(a, 0)),
        Expr::Asin(a) => format!("asin({})", expr_at(a, 0)),
        Expr::Acos(a) => format!("acos({})", expr_at(a, 0)),
        Expr::Atan(a) => format!("atan({})", expr_at(a, 0)),
        Expr::Angle(a, unit) => {
            let suffix = match unit {
                AngleUnit::Degrees => "deg",
                AngleUnit::Radians => "rad",
            };
            format!("{} {suffix}", expr_at(a, 0))
        }
    }
}

fn render_sum(e: &Expr) -> String {
    fn flatten<'a>(e: &'a Expr, neg: bool, out: &mut Vec<(bool, &'a Expr)>) {
        match e {
            Expr::Add(a, b) => {
                flatten(a, neg, out);
                flatten(b, neg, out);
            }
            Expr::Sub(a, b) => {
                flatten(a, neg, out);
                flatten(b, !neg, out);
            }
            Expr::Neg(a) => flatten(a, !neg, out),
            other => out.push((neg, other)),
        }
    }
    let mut terms = Vec::new();
    flatten(e, false, &mut terms);
    let mut out = String::new();
    for (neg, t) in terms {
        let body = expr_at(t, 2);
        if out.is_empty() {
            if neg {
                out.push('-');
            }
            out.push_str(&body);
        } else {
            out.push_str(if neg { " - " } else { " + " });
            out.push_str(&body);
        }
    }
    if out.is_empty() { "0".into() } else { out }
}

fn render_product(e: &Expr) -> String {
    fn flatten<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        match e {
            Expr::Mul(a, b) => {
                flatten(a, out);
                flatten(b, out);
            }
            other => out.push(other),
        }
    }
    let mut factors = Vec::new();
    flatten(e, &mut factors);
    let mut out = String::new();
    for (i, f) in factors.iter().enumerate() {
        let body = match f {
            Expr::Number(r) if i + 1 < factors.len() => num_text(r),
            Expr::Number(r) => rat_text(*r),
            Expr::Neg(inner) => format!("(-{})", expr_at(inner, 3)),
            Expr::Add(..) | Expr::Sub(..) | Expr::Div(..) => {
                format!("({})", expr_at(f, 0))
            }
            _ => expr_at(f, 3),
        };
        if i == 0 || (i == 1 && matches!(factors[0], Expr::Number(_))) {
            out.push_str(&body);
        } else {
            out.push('*');
            out.push_str(&body);
        }
    }
    if out.is_empty() { "1".into() } else { out }
}

// ---- splitting a line into sides and additive terms ----

/// The single top-level `=` of a plain equation, as byte offsets of the
/// two sides. Chains, inequalities and `or` forms are not plain here.
fn split_eq(s: &str) -> Option<(usize, usize)> {
    if s.contains(" or ") || s.contains('<') || s.contains('>') || s.contains('≠') {
        return None;
    }
    let mut depth = 0i32;
    let mut found: Option<usize> = None;
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => {
                if found.is_some() {
                    return None;
                }
                found = Some(i);
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    found.map(|i| (i, i + 1))
}

struct Term {
    start: usize,
    end: usize,
}

/// Additive pieces of one side, each carrying its join sign. Spans are
/// byte offsets in `side`. A piece is a run between top-level signs; a
/// sign right after `^` belongs to the exponent, not a new term.
fn terms_of(side: &str) -> Vec<Term> {
    let bytes: Vec<(usize, char)> = side.char_indices().collect();
    let mut cuts: Vec<usize> = Vec::new();
    let mut depth = 0i32;
    let mut prev: Option<char> = None;
    for &(i, c) in &bytes {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '+' | '-' | '−' | '–' if depth == 0 && prev.is_some() && prev != Some('^') => {
                cuts.push(i);
            }
            _ => {}
        }
        if !c.is_whitespace() {
            prev = Some(c);
        }
    }
    let mut out = Vec::new();
    let mut starts: Vec<usize> = vec![0];
    starts.extend(cuts);
    for (k, &st) in starts.iter().enumerate() {
        let en = starts.get(k + 1).copied().unwrap_or(side.len());
        let text = &side[st..en];
        let lead = text.len() - text.trim_start().len();
        let trail = text.len() - text.trim_end().len();
        if st + lead + trail <= en && text.trim().is_empty() {
            continue;
        }
        out.push(Term { start: st + lead, end: en - trail });
    }
    out
}

fn term_poly(side: &str, t: &Term) -> Option<(Expr, Poly)> {
    let e = parse(side[t.start..t.end].trim()).ok()?;
    let p = poly_of(&e)?;
    Some((e, p))
}

/// Does this term spread a factor over a sum, as written?
fn factored(e: &Expr) -> bool {
    fn inner(e: &Expr) -> bool {
        match e {
            Expr::Add(..) | Expr::Sub(..) => true,
            Expr::Mul(a, b) => inner(a) || inner(b),
            Expr::Pow(a, _) => inner(a),
            Expr::Neg(a) => inner(a),
            _ => false,
        }
    }
    match e {
        Expr::Mul(..) | Expr::Pow(..) => inner(e),
        _ => false,
    }
}

/// Rebuild a line with one side's piece `index` replaced by `repl`
/// (already signed for its place), or inserted before `index` when
/// `insert` holds.
fn rebuild(line: &str, eq: (usize, usize), side: Side, index: usize, insert: bool, repl: &str) -> String {
    let (ls, rs) = side_span(line, eq, side);
    let text = &line[ls..rs];
    let pieces = terms_of(text);
    let next = if insert {
        let at = if index < pieces.len() {
            pieces[index].start
        } else {
            text.trim_end().len()
        };
        let mut s = String::with_capacity(text.len() + repl.len());
        s.push_str(&text[..at]);
        // A join is needed when what precedes does not end at a sign
        // or at the start; a positive inserted term carries its own
        // leading `+` from `signed_term` at this index, and when the
        // insertion lands at the very start a leading `+` is dropped
        // by the parser's unary plus anyway.
        s.push_str(repl);
        s.push_str(&text[at..]);
        s
    } else {
        let Some(p) = pieces.get(index) else { return line.into() };
        let mut s = String::with_capacity(text.len() + repl.len());
        s.push_str(&text[..p.start]);
        s.push_str(repl);
        s.push_str(&text[p.end..]);
        s
    };
    let mut out = String::with_capacity(line.len() + repl.len());
    out.push_str(&line[..ls]);
    out.push_str(&next);
    out.push_str(&line[rs..]);
    out
}

fn side_span(line: &str, eq: (usize, usize), side: Side) -> (usize, usize) {
    match side {
        Side::Left => (0, eq.0),
        Side::Right => (eq.1, line.len()),
    }
}

fn side_text(line: &str, eq: (usize, usize), side: Side) -> &str {
    let (a, b) = side_span(line, eq, side);
    line[a..b].trim()
}

fn proven(previous: &str, line: &str) -> bool {
    check_step(previous, line) == Step::Right
}

/// A derivative claim is judged on its own line, whatever stands
/// before it; `check_step(line, line)` is that judgement.
fn proven_deriv(before: &str, line: &str) -> bool {
    proven(before, line) || (is_derivative(line) && check_step(line, line) == Step::Right)
}

fn norm(s: &str) -> String {
    s.chars().filter(|c| !c.is_whitespace()).collect()
}

// ---- symbolic derivative, structural and unsimplified ----

fn num_expr(r: Rational) -> Expr {
    Expr::Number(r)
}

fn mk_add(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(x), Expr::Number(y)) => {
            if let Some(s) = x.plus(*y) {
                return num_expr(s);
            }
            Expr::Add(Box::new(a), Box::new(b))
        }
        (Expr::Number(x), _) if x.is_zero() => b,
        (_, Expr::Number(y)) if y.is_zero() => a,
        _ => Expr::Add(Box::new(a), Box::new(b)),
    }
}

fn mk_sub(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(x), Expr::Number(y)) => {
            if let Some(s) = x.minus(*y) {
                return num_expr(s);
            }
            Expr::Sub(Box::new(a), Box::new(b))
        }
        (_, Expr::Number(y)) if y.is_zero() => a,
        (Expr::Number(x), _) if x.is_zero() => match b {
            Expr::Number(y) => num_expr(y.negated().unwrap_or(Rational::ZERO)),
            other => Expr::Neg(Box::new(other)),
        },
        _ => Expr::Sub(Box::new(a), Box::new(b)),
    }
}

fn mk_mul(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(x), Expr::Number(y)) => {
            if let Some(s) = x.times(*y) {
                return num_expr(s);
            }
            Expr::Mul(Box::new(a), Box::new(b))
        }
        (Expr::Number(x), _) if x.is_zero() => num_expr(Rational::ZERO),
        (_, Expr::Number(y)) if y.is_zero() => num_expr(Rational::ZERO),
        (Expr::Number(x), _) if x.numer() == x.denom() => b,
        (_, Expr::Number(y)) if y.numer() == y.denom() => a,
        _ => Expr::Mul(Box::new(a), Box::new(b)),
    }
}

fn mk_pow(base: Expr, n: i32) -> Expr {
    match n {
        0 => num_expr(Rational::ONE),
        1 => base,
        _ => Expr::Pow(Box::new(base), n),
    }
}

fn has_x(e: &Expr) -> bool {
    match e {
        Expr::X => true,
        Expr::Number(_) | Expr::Pi | Expr::E => false,
        Expr::Neg(a) | Expr::Abs(a) | Expr::Sqrt(a) | Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a)
        | Expr::Sec(a) | Expr::Csc(a) | Expr::Cot(a) | Expr::Asin(a) | Expr::Acos(a)
        | Expr::Atan(a) | Expr::Angle(a, _) => has_x(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
        | Expr::Exp(a, b) => has_x(a) || has_x(b),
        Expr::Pow(a, _) => has_x(a),
        Expr::Log { base, arg } => has_x(base) || has_x(arg),
    }
}

/// The derivative kept in the shape the rule makes: a product stays a
/// sum of two products, a power keeps its inner derivative visible.
/// Only number folding and `*1`/`+0` are tidied away.
fn diff(e: &Expr) -> Option<Expr> {
    match e {
        Expr::Number(_) => Some(num_expr(Rational::ZERO)),
        Expr::X => Some(num_expr(Rational::ONE)),
        Expr::Neg(a) => diff(a).map(|d| match d {
            Expr::Number(r) => num_expr(r.negated().unwrap_or(Rational::ZERO)),
            other => Expr::Neg(Box::new(other)),
        }),
        Expr::Add(a, b) => Some(mk_add(diff(a)?, diff(b)?)),
        Expr::Sub(a, b) => Some(mk_sub(diff(a)?, diff(b)?)),
        Expr::Mul(a, b) => {
            let (da, db) = (diff(a)?, diff(b)?);
            Some(mk_add(mk_mul(da, (**b).clone()), mk_mul((**a).clone(), db)))
        }
        Expr::Div(a, b) => {
            if !has_x(b) {
                return diff(a).map(|da| match b.as_ref() {
                    Expr::Number(r) if r.numer() == r.denom() => da,
                    _ => Expr::Div(Box::new(da), b.clone()),
                });
            }
            let da = diff(a)?;
            let db = diff(b)?;
            let top = mk_sub(mk_mul(da, (**b).clone()), mk_mul((**a).clone(), db));
            Some(Expr::Div(Box::new(top), Box::new(mk_pow((**b).clone(), 2))))
        }
        Expr::Pow(base, n) => {
            if *n == 0 {
                return Some(num_expr(Rational::ZERO));
            }
            let db = diff(base)?;
            if matches!(db, Expr::Number(r) if r.is_zero()) {
                return Some(num_expr(Rational::ZERO));
            }
            let outer = mk_mul(num_expr(Rational::from_int(*n as i128)), mk_pow((**base).clone(), n - 1));
            Some(mk_mul(outer, db))
        }
        Expr::Sqrt(a) => {
            let da = diff(a)?;
            Some(Expr::Div(
                Box::new(da),
                Box::new(mk_mul(num_expr(Rational::from_int(2)), Expr::Sqrt(a.clone()))),
            ))
        }
        _ => None,
    }
}

/// The function inside a `d/dx (...) = ...` claim, and its claimed side.
fn derivative_body(line: &str) -> Option<(String, String, String)> {
    let eq = split_eq(line)?;
    let left = line[..eq.0].trim();
    let right = line[eq.1..].trim().to_string();
    let rest = left.strip_prefix("d/dx")?.trim();
    let body = if let Some(inner) = rest.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        // The outer pair must span the whole rest.
        let mut depth = 0i32;
        let mut spans = true;
        for (i, c) in rest.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 && i + 1 != rest.len() {
                        spans = false;
                    }
                }
                _ => {}
            }
        }
        if spans { inner.trim().to_string() } else { rest.to_string() }
    } else {
        rest.to_string()
    };
    Some((left.to_string(), body, right))
}

// ---- locate: one proved single change, uniquely best ----

/// Ranking of a candidate fix, most preferred first by component:
/// scale 1, a non-zero value, a sign flip, a constant monomial, the
/// right side, and an unchanged power all win ties. A tie at the best
/// rank between two places refuses: the slip cannot be pointed at.
type Rank = (u8, u8, u8, u8, u8, u8);

struct Cand {
    side: Side,
    index: usize,
    kind: SlipKind,
    rank: Rank,
    start: usize,
    end: usize,
    fixed: String,
}

/// Find the slip in `line` against `previous`, or nothing when no
/// single change is uniquely proved by the checker.
pub fn locate(previous: &str, line: &str) -> Option<Located> {
    if previous.len() > MAX_BYTES || line.len() > MAX_BYTES {
        return None;
    }
    if is_derivative(line) || is_derivative(previous) {
        return locate_derivative(previous, line);
    }
    if proven(previous, line) {
        return None;
    }
    let peq = split_eq(previous)?;
    let eq = split_eq(line)?;
    let pl = poly_of(&parse(side_text(previous, peq, Side::Left)).ok()?)?;
    let pr = poly_of(&parse(side_text(previous, peq, Side::Right)).ok()?)?;
    let cl = poly_of(&parse(side_text(line, eq, Side::Left)).ok()?)?;
    let cr = poly_of(&parse(side_text(line, eq, Side::Right)).ok()?)?;
    let p = psub(&pl, &pr)?;
    let c = psub(&cl, &cr)?;
    if p.is_empty() || degree(&p).unwrap_or(0) > MAX_DEGREE {
        return None;
    }
    let left_kept = pl == cl;
    let right_kept = pr == cr;
    let one_kept = left_kept ^ right_kept;
    let mut cands: Vec<Cand> = Vec::new();
    for side in [Side::Left, Side::Right] {
        if one_kept && ((side == Side::Left && left_kept) || (side == Side::Right && right_kept)) {
            continue;
        }
        let same_prev = if side == Side::Left { &pl } else { &pr };
        let same_cur = if side == Side::Left { &cl } else { &cr };
        let other_prev = if side == Side::Left { &pr } else { &pl };
        let other_cur = if side == Side::Left { &cr } else { &cl };
        let text = side_text(line, eq, side);
        let pieces = terms_of(text);
        if pieces.is_empty() || pieces.len() > MAX_TERMS {
            continue;
        }
        let (ls, _) = side_span(line, eq, side);
        let base = ls + (line[ls..].len() - line[ls..].trim_start().len());
        let dir = side.dir();
        // Powers the previous side spreads out of a factor: a slip in
        // one of those terms is a spreading slip, not plain arithmetic.
        let prev_text = side_text(previous, peq, side);
        let mut spread_powers: Vec<usize> = Vec::new();
        for pt in terms_of(prev_text) {
            if let Some((e, pp)) = term_poly(prev_text, &pt) {
                if factored(&e) {
                    for d in 0..pp.len() {
                        if !coeff(&pp, d).is_zero() && !spread_powers.contains(&d) {
                            spread_powers.push(d);
                        }
                    }
                }
            }
        }
        let lost = degree(&p) == Some(2)
            && degree(&c).is_none_or(|d| d < 2)
            && pieces.len() == 1;
        for (i, piece) in pieces.iter().enumerate() {
            let Some((expr, pt)) = term_poly(text, piece) else { continue };
            let span = (base + piece.start, base + piece.end);
            if let Some((coef, e)) = monomial(&pt) {
                // One monomial term becomes one monomial: same power
                // or a corrected power. The value is forced by asking
                // every other power to share one whole scale with the
                // previous line.
                for f in 0..=3usize {
                    let Some((k, u)) = solve_monomial(&p, &c, dir, coef, e, f) else { continue };
                    if f == e && u == coef {
                        continue;
                    }
                    let mut pu: Poly = vec![Rational::ZERO; f + 1];
                    pu[f] = u;
                    let rebuilt = rebuild(line, eq, side, i, false, &signed_term(&pu, i));
                    if !proven(previous, &rebuilt) {
                        continue;
                    }
                    let kind = if f == e && u == coef.negated().unwrap_or(coef) {
                        SlipKind::Sign
                    } else if lost && f == 2 {
                        SlipKind::LostSolution
                    } else if f != e {
                        SlipKind::Exponent
                    } else if spread_powers.contains(&e) {
                        SlipKind::Distribution
                    } else {
                        SlipKind::Arithmetic
                    };
                    cands.push(Cand {
                        side,
                        index: i,
                        kind,
                        rank: (
                            u8::from(k != Rational::ONE),
                            u8::from(u.is_zero()),
                            u8::from(kind != SlipKind::Sign),
                            u8::from(e != 0),
                            u8::from(side == Side::Left),
                            u8::from(f != e),
                        ),
                        start: span.0,
                        end: span.1,
                        fixed: rebuilt,
                    });
                }
            }
            // A factored or whole-side term rewritten as the polynomial
            // the kept-side or same-move reading expects.
            if !is_single_monomial(&pt) || pieces.len() == 1 {
                let mut expects: Vec<(Poly, bool)> = Vec::new();
                if other_prev == other_cur {
                    expects.push((same_prev.clone(), false));
                }
                // The same-move reading only speaks when the piece as
                // written spreads a factor; a plain piece absorbing
                // the whole move would point anywhere.
                if factored(&expr) {
                    if let Some(delta) = psub(other_cur, other_prev) {
                        if let Some(e) = padd(same_prev, &delta) {
                            expects.push((e, true));
                        }
                    }
                }
                for (expect, by_delta) in expects {
                    let Some(rest) = psub(&expect, same_cur) else { continue };
                    let Some(pu) = padd(&pt, &rest) else { continue };
                    if pu == pt {
                        continue;
                    }
                    let rebuilt = rebuild(line, eq, side, i, false, &signed_term(&pu, i));
                    if !proven(previous, &rebuilt) {
                        continue;
                    }
                    let negated = {
                        let neg = pscale(&pt, Rational::from_int(-1)).unwrap_or_default();
                        pu == neg && !pt.is_empty()
                    };
                    let kind = if negated {
                        SlipKind::Sign
                    } else if lost {
                        SlipKind::LostSolution
                    } else if factored(&expr) {
                        SlipKind::Distribution
                    } else {
                        SlipKind::Arithmetic
                    };
                    cands.push(Cand {
                        side,
                        index: i,
                        kind,
                        rank: (
                            u8::from(by_delta),
                            u8::from(pu.is_empty()),
                            u8::from(kind != SlipKind::Sign),
                            1,
                            u8::from(side == Side::Left),
                            0,
                        ),
                        start: span.0,
                        end: span.1,
                        fixed: rebuilt,
                    });
                }
            }
        }
        // Restoring one dropped monomial, at the place its power sorts.
        let piece_powers: Option<Vec<Option<usize>>> = pieces
            .iter()
            .map(|piece| term_poly(text, piece).map(|(_, pp)| monomial(&pp).map(|(_, d)| d)))
            .collect();
        if let Some(powers) = piece_powers {
            // A power some written piece already carries is a change,
            // not a restoration; inserting there would only restate it.
            let mut present: Vec<usize> = Vec::new();
            for piece in &pieces {
                if let Some((_, pp)) = term_poly(text, piece) {
                    for d in 0..pp.len() {
                        if !coeff(&pp, d).is_zero() && !present.contains(&d) {
                            present.push(d);
                        }
                    }
                }
            }
            for f in 0..=3usize {
                if present.contains(&f) {
                    continue;
                }
                let Some((k, u)) = solve_insert(&p, &c, dir, f) else { continue };
                if u.is_zero() {
                    continue;
                }
                let index = powers.iter().position(|pw| pw.is_some_and(|d| d < f)).unwrap_or(pieces.len());
                let mut pu: Poly = vec![Rational::ZERO; f + 1];
                pu[f] = u;
                let repl = if index == 0 && !pieces.is_empty() {
                    format!("{}+", render_poly(&pu))
                } else {
                    signed_term(&pu, index)
                };
                let rebuilt = rebuild(line, eq, side, index, true, &repl);
                if !proven(previous, &rebuilt) {
                    continue;
                }
                let at = if index < pieces.len() {
                    base + pieces[index].start
                } else {
                    base + text.trim_end().len()
                };
                cands.push(Cand {
                    side,
                    index,
                    kind: if lost { SlipKind::LostSolution } else { SlipKind::DroppedTerm },
                    rank: (
                        u8::from(k != Rational::ONE),
                        0,
                        1,
                        u8::from(f != 0),
                        u8::from(side == Side::Left),
                        0,
                    ),
                    start: at,
                    end: at,
                    fixed: rebuilt,
                });
            }
        }
    }
    best_unique(cands)
}

/// Solve `C` with term `coef*x^e` on a `dir` side replaced by
/// `u*x^f` is a whole-number multiple `k` of `P`. Returns (k, u).
fn solve_monomial(
    p: &Poly,
    c: &Poly,
    dir: i32,
    coef: Rational,
    e: usize,
    f: usize,
) -> Option<(Rational, Rational)> {
    let top = degree(p).unwrap_or(0).max(degree(c).unwrap_or(0)).max(e).max(f);
    let mut k: Option<Rational> = None;
    for d in 0..=top {
        if d == e || d == f {
            continue;
        }
        let pd = coeff(p, d);
        let cd = coeff(c, d);
        if pd.is_zero() {
            if !cd.is_zero() {
                return None;
            }
        } else {
            let kd = cd.over(pd)?;
            match k {
                None => k = Some(kd),
                Some(prev) if prev != kd => return None,
                _ => {}
            }
        }
    }
    let k = match k {
        Some(k) => k,
        None => {
            // Nothing outside the two powers pins the scale.
            if f == e {
                Rational::ONE
            } else if !coeff(p, e).is_zero() {
                let num = coeff(c, e).minus(dir_le(coef, dir))?;
                num.over(coeff(p, e))?
            } else if coeff(c, e).minus(dir_le(coef, dir))?.is_zero() {
                Rational::ONE
            } else {
                return None;
            }
        }
    };
    if !whole_scale(k) {
        return None;
    }
    if f != e {
        // The old power must already agree at this scale.
        let want = k.times(coeff(p, e))?;
        let got = coeff(c, e).minus(dir_le(coef, dir))?;
        if want != got {
            return None;
        }
    }
    let u = if f == e {
        let diff = k.times(coeff(p, e))?.minus(coeff(c, e))?;
        coef.plus(dir_le(diff, dir))?
    } else {
        let diff = k.times(coeff(p, f))?.minus(coeff(c, f))?;
        dir_le(diff, dir)
    };
    Some((k, u))
}

/// Solve inserting `u*x^f` on a `dir` side so the new difference is a
/// whole-number multiple `k` of `P`.
fn solve_insert(p: &Poly, c: &Poly, dir: i32, f: usize) -> Option<(Rational, Rational)> {
    let top = degree(p).unwrap_or(0).max(degree(c).unwrap_or(0)).max(f);
    let mut k: Option<Rational> = None;
    for d in 0..=top {
        if d == f {
            continue;
        }
        let pd = coeff(p, d);
        let cd = coeff(c, d);
        if pd.is_zero() {
            if !cd.is_zero() {
                return None;
            }
        } else {
            let kd = cd.over(pd)?;
            match k {
                None => k = Some(kd),
                Some(prev) if prev != kd => return None,
                _ => {}
            }
        }
    }
    let k = k.unwrap_or(Rational::ONE);
    if !whole_scale(k) {
        return None;
    }
    let diff = k.times(coeff(p, f))?.minus(coeff(c, f))?;
    Some((k, dir_le(diff, dir)))
}

fn dir_le(v: Rational, dir: i32) -> Rational {
    if dir >= 0 {
        v
    } else {
        v.negated().unwrap_or(Rational::ZERO)
    }
}

/// The uniquely best-ranked candidate, by place. Same place twice
/// merges to the better rank, preferring a sign reading.
fn best_unique(mut cands: Vec<Cand>) -> Option<Located> {
    if cands.is_empty() {
        return None;
    }
    cands.sort_by_key(|c| (c.rank, c.side == Side::Left, c.index));
    let mut places: Vec<(Side, usize)> = Vec::new();
    for c in &cands {
        if !places.contains(&(c.side, c.index)) {
            places.push((c.side, c.index));
        }
    }
    // Keep only the best candidate per place.
    let mut kept: Vec<&Cand> = Vec::new();
    for place in &places {
        if let Some(c) = cands
            .iter()
            .filter(|c| (c.side, c.index) == *place)
            .min_by_key(|c| c.rank)
        {
            kept.push(c);
        }
    }
    let best_rank = kept.iter().map(|c| c.rank).min()?;
    let winners: Vec<&&Cand> = kept.iter().filter(|c| c.rank == best_rank).collect();
    if winners.len() == 1 {
        let w = winners[0];
        return Some(Located {
            side: w.side,
            term_index: w.index,
            kind: w.kind,
            start: w.start,
            end: w.end,
            fixed: w.fixed.clone(),
        });
    }
    None
}

/// A wrong derivative claim: the one monomial of the claimed side that
/// disagrees with the rule's answer, when that disagreement is single.
fn locate_derivative(previous: &str, line: &str) -> Option<Located> {
    if proven_deriv(previous, line) {
        return None;
    }
    let eq = split_eq(line)?;
    let (_, body, claimed) = derivative_body(line)?;
    let f = parse(&body).ok()?;
    let d = diff(&f)?;
    let want = poly_of(&d)?;
    let got_expr = parse(&claimed).ok()?;
    let got = poly_of(&got_expr)?;
    if want == got {
        return None;
    }
    let rhs = side_text(line, eq, Side::Right);
    let (rs, _) = side_span(line, eq, Side::Right);
    let base = rs + (line[rs..].len() - line[rs..].trim_start().len());
    let pieces = terms_of(rhs);
    if pieces.is_empty() || pieces.len() > MAX_TERMS {
        return None;
    }
    let top = degree(&want).unwrap_or(0).max(degree(&got).unwrap_or(0));
    let differ: Vec<usize> = (0..=top).filter(|&dd| coeff(&want, dd) != coeff(&got, dd)).collect();
    let mut cands: Vec<Cand> = Vec::new();
    if differ.len() == 1 {
        let dd = differ[0];
        if coeff(&got, dd).is_zero() {
            // A missing monomial of the true derivative.
            let mut pu: Poly = vec![Rational::ZERO; dd + 1];
            pu[dd] = coeff(&want, dd);
            let powers: Vec<Option<usize>> = pieces
                .iter()
                .map(|pc| term_poly(rhs, pc).and_then(|(_, pp)| monomial(&pp).map(|(_, d)| d)))
                .collect();
            if powers.iter().all(|p| p.is_some()) {
                let index = powers.iter().position(|pw| pw.is_some_and(|d| d < dd)).unwrap_or(pieces.len());
                let repl = if index == 0 && !pieces.is_empty() {
                    format!("{}+", render_poly(&pu))
                } else {
                    signed_term(&pu, index)
                };
                let rebuilt = rebuild(line, eq, Side::Right, index, true, &repl);
                if proven_deriv(previous, &rebuilt) {
                    let at = if index < pieces.len() {
                        base + pieces[index].start
                    } else {
                        base + rhs.trim_end().len()
                    };
                    cands.push(Cand {
                        side: Side::Right,
                        index,
                        kind: SlipKind::DerivativeRule,
                        rank: (0, 0, 1, u8::from(dd != 0), 0, 0),
                        start: at,
                        end: at,
                        fixed: rebuilt,
                    });
                }
            }
        } else {
            for (i, pc) in pieces.iter().enumerate() {
                let Some((_, pp)) = term_poly(rhs, pc) else { continue };
                if monomial(&pp) != Some((coeff(&got, dd), dd)) {
                    continue;
                }
                let mut pu: Poly = vec![Rational::ZERO; dd + 1];
                pu[dd] = coeff(&want, dd);
                let rebuilt = rebuild(line, eq, Side::Right, i, false, &signed_term(&pu, i));
                if proven_deriv(previous, &rebuilt) {
                    cands.push(Cand {
                        side: Side::Right,
                        index: i,
                        kind: SlipKind::DerivativeRule,
                        rank: (0, 0, 1, u8::from(dd != 0), 0, 0),
                        start: base + pc.start,
                        end: base + pc.end,
                        fixed: rebuilt,
                    });
                }
            }
        }
    } else if pieces.len() == 1 {
        let rebuilt = rebuild(line, eq, Side::Right, 0, false, &render_poly(&want));
        if proven_deriv(previous, &rebuilt) {
            cands.push(Cand {
                side: Side::Right,
                index: 0,
                kind: SlipKind::DerivativeRule,
                rank: (0, 0, 1, 1, 0, 0),
                start: base + pieces[0].start,
                end: base + pieces[0].end,
                fixed: rebuilt,
            });
        }
    } else if (0..=top).all(|d| coeff(&got, d).is_zero() || coeff(&got, d) == coeff(&want, d)) {
        // Every written monomial agrees; only monomials are missing.
        if let Some(missing) = psub(&want, &got) {
            if !missing.is_empty() {
                let index = pieces.len();
                let rebuilt = rebuild(line, eq, Side::Right, index, true, &signed_term(&missing, index));
                if proven_deriv(previous, &rebuilt) {
                    let at = base + rhs.trim_end().len();
                    cands.push(Cand {
                        side: Side::Right,
                        index,
                        kind: SlipKind::DerivativeRule,
                        rank: (0, 0, 1, 0, 0, 0),
                        start: at,
                        end: at,
                        fixed: rebuilt,
                    });
                }
            }
        }
    }
    best_unique(cands)
}

// ---- between: the proved steps a writer skipped ----

/// The steps between two consecutive proved lines, at most five, each
/// proved against the line before it and the last proving `line`.
/// Empty when nothing was skipped, when any link is unproved, or when
/// the work is past the Calculus 1 ceiling.
pub fn between(previous: &str, line: &str) -> Vec<String> {
    if previous.len() > MAX_BYTES || line.len() > MAX_BYTES || norm(previous) == norm(line) {
        return Vec::new();
    }
    if is_derivative(line) {
        return between_derivative(previous, line);
    }
    // A factored quadratic opening into its `or` solutions.
    if line.contains(" or ") && !previous.contains(" or ") {
        if let Some(stages) = quadratic_stages(previous) {
            return finish_chain(previous, stages, line);
        }
        return Vec::new();
    }
    if previous.contains(" or ") || line.contains(" or ") {
        return Vec::new();
    }
    if !proven(previous, line) {
        return Vec::new();
    }
    // A bare rewrite: spread, then collect.
    if split_eq(previous).is_none() && split_eq(line).is_none() {
        let Ok(pe) = parse(previous.trim()) else { return Vec::new() };
        let Some(pp) = poly_of(&pe) else { return Vec::new() };
        let mut stages = Vec::new();
        if let Some(spread) = expand_side(previous.trim()) {
            stages.push(spread);
        }
        stages.push(render_poly(&pp));
        return finish_chain(previous, stages, line);
    }
    let (Some(peq), Some(eq)) = (split_eq(previous), split_eq(line)) else {
        return Vec::new();
    };
    let (Ok(ple), Ok(pre), Ok(cle), Ok(cre)) = (
        parse(side_text(previous, peq, Side::Left)),
        parse(side_text(previous, peq, Side::Right)),
        parse(side_text(line, eq, Side::Left)),
        parse(side_text(line, eq, Side::Right)),
    ) else {
        return Vec::new();
    };
    let (Some(pl), Some(pr), Some(cl), Some(cr)) = (
        poly_of(&ple),
        poly_of(&pre),
        poly_of(&cle),
        poly_of(&cre),
    ) else {
        return Vec::new();
    };
    let p = match psub(&pl, &pr) {
        Some(p) => p,
        None => return Vec::new(),
    };
    match degree(&p) {
        Some(2) => match quadratic_stages(previous) {
            Some(stages) => finish_chain(previous, stages, line),
            None => Vec::new(),
        },
        Some(0) | Some(1) | None => {
            let got = finish_chain(previous, linear_stages(previous, &pl, &pr), line);
            if !got.is_empty() {
                return got;
            }
            finish_chain(previous, linear_fallback(&pl, &pr, &cl, &cr), line)
        }
        _ => Vec::new(),
    }
}

/// Keep only stages that differ from the ends, then prove the whole
/// chain; any failed link shows nothing.
fn finish_chain(previous: &str, stages: Vec<String>, line: &str) -> Vec<String> {
    let mut kept: Vec<String> = Vec::new();
    for s in stages {
        let s = s.trim().to_string();
        if s.is_empty() || norm(&s) == norm(previous) || norm(&s) == norm(line) {
            continue;
        }
        if kept.last().is_some_and(|last| norm(last) == norm(&s)) {
            continue;
        }
        kept.push(s);
        if kept.len() > MAX_BETWEEN {
            return Vec::new();
        }
    }
    if kept.is_empty() {
        return Vec::new();
    }
    let mut before = previous;
    for s in &kept {
        if !proven(before, s) {
            return Vec::new();
        }
        before = s;
    }
    if !proven(before, line) {
        return Vec::new();
    }
    kept
}

/// One side with each written piece spread into its monomials, like
/// terms not yet combined: `3(x-2)+4` becomes `3x - 6 + 4`.
fn expand_side(side: &str) -> Option<String> {
    let pieces = terms_of(side);
    if pieces.is_empty() || pieces.len() > MAX_TERMS {
        return None;
    }
    let mut out = String::new();
    for (i, pc) in pieces.iter().enumerate() {
        let (_, pp) = term_poly(side, pc)?;
        out.push_str(&signed_term(&pp, i));
    }
    Some(out)
}

fn eq_line(left: &str, right: &str) -> String {
    format!("{} = {}", left.trim(), right.trim())
}

fn gcd128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

/// Linear stages: clear constant denominators, spread, collect,
/// isolate the variable, divide. A one-move skip with no distinct
/// stage falls back to the unsimplified both-sides move.
fn linear_stages(previous: &str, pl: &Poly, pr: &Poly) -> Vec<String> {
    let mut stages: Vec<String> = Vec::new();
    let mut wl = pl.clone();
    let mut wr = pr.clone();
    // Clearing denominators: the least common denominator of the
    // written constants, when the line writes any fraction.
    if previous.contains('/') {
        let mut lcm: i128 = 1;
        for c in pl.iter().chain(pr.iter()) {
            let d = c.denom();
            lcm = lcm / gcd128(lcm, d) * d;
            if lcm > 360 {
                break;
            }
        }
        if lcm > 1 && lcm <= 360 {
            let k = Rational::from_int(lcm);
            if let (Some(a), Some(b)) = (pscale(&wl, k), pscale(&wr, k)) {
                stages.push(eq_line(&render_poly(&a), &render_poly(&b)));
                wl = a;
                wr = b;
            }
        }
    }
    let peq = split_eq(previous).unwrap_or((0, 0));
    let lt = side_text(previous, peq, Side::Left);
    let rt = side_text(previous, peq, Side::Right);
    if let (Some(el), Some(er)) = (expand_side(lt), expand_side(rt)) {
        // Spreading is shown against the cleared scale when clearing
        // already happened; the polys, not the text, carry the scale.
        stages.push(eq_line(&el, &er));
    }
    stages.push(eq_line(&render_poly(&wl), &render_poly(&wr)));
    // Isolate: variable terms left, constants right (at this scale),
    // then the divided form.
    let wp = psub(&wl, &wr).unwrap_or_default();
    let a = coeff(&wp, 1);
    let b = coeff(&wp, 0);
    if !a.is_zero() {
        let left: Poly = vec![Rational::ZERO, a];
        let right: Poly = vec![b.negated().unwrap_or(Rational::ZERO)];
        stages.push(eq_line(&render_poly(&left), &render_poly(&right)));
        if let Some(solved) = b.negated().and_then(|nb| nb.over(a)) {
            let solved_left: Poly = vec![Rational::ZERO, Rational::ONE];
            stages.push(eq_line(&render_poly(&solved_left), &render_poly(&vec![solved])));
        }
    }
    stages
}

/// The unsimplified both-sides move or division, for a skip of
/// exactly that one move: `x + 2 = 7` to `x = 5` passes through
/// `x + 2 - 2 = 7 - 2`, and `2x = 10` to `x = 5` through `(2x)/2 = 10/2`.
fn linear_fallback(pl: &Poly, pr: &Poly, cl: &Poly, cr: &Poly) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let collected_l = render_poly(pl);
    let collected_r = render_poly(pr);
    if let (Some(dl), Some(dr)) = (psub(cl, pl), psub(cr, pr)) {
        if dl == dr && (dl.is_empty() || degree(&dl) == Some(0)) {
            let d0 = coeff(&dl, 0);
            if !d0.is_zero() {
                let suffix = |text: &str| {
                    if d0.numer() < 0 {
                        format!("{text} - {}", rat_text(d0.negated().unwrap_or(Rational::ZERO)))
                    } else {
                        format!("{text} + {}", rat_text(d0))
                    }
                };
                out.push(eq_line(&suffix(&collected_l), &suffix(&collected_r)));
                return out;
            }
        }
    }
    // A whole-number scaling of both sides.
    let scale_of = |a: &Poly, b: &Poly| -> Option<Rational> {
        let top = degree(a).unwrap_or(0).max(degree(b).unwrap_or(0));
        let mut k: Option<Rational> = None;
        for d in 0..=top {
            let bd = coeff(b, d);
            let ad = coeff(a, d);
            if bd.is_zero() {
                if !ad.is_zero() {
                    return None;
                }
            } else {
                let kd = ad.over(bd)?;
                match k {
                    None => k = Some(kd),
                    Some(prev) if prev != kd => return None,
                    _ => {}
                }
            }
        }
        k
    };
    if let (Some(kl), Some(kr)) = (scale_of(cl, pl), scale_of(cr, pr)) {
        if kl == kr && kl != Rational::ONE && whole_scale(kl) {
            if kl.denom() == 1 && kl.numer() > 1 {
                let m = kl.numer();
                out.push(eq_line(
                    &format!("({collected_l})*{m}"),
                    &format!("({collected_r})*{m}"),
                ));
            } else if kl.numer() == 1 && kl.denom() > 1 {
                let m = kl.denom();
                out.push(eq_line(
                    &format!("({collected_l})/{m}"),
                    &format!("({collected_r})/{m}"),
                ));
            }
        }
    }
    out
}

/// Rational roots of a quadratic coefficient list, low first.
fn quad_roots(p: &Poly) -> Option<(Rational, Rational)> {
    let a = coeff(p, 2);
    let b = coeff(p, 1);
    let c = coeff(p, 0);
    if a.is_zero() {
        return None;
    }
    let disc = b.times(b)?.minus(a.times(c)?.times(Rational::from_int(4))?)?;
    let (dn, dd) = (disc.numer(), disc.denom());
    if dn < 0 {
        return None;
    }
    fn sqrt_int(v: i128) -> Option<i128> {
        if v < 0 {
            return None;
        }
        // Integer square root by Newton steps on i128; no floats.
        if v == 0 {
            return Some(0);
        }
        let mut r = v;
        let mut y = (r + 1) / 2;
        while y < r {
            r = y;
            y = (r + v / r) / 2;
        }
        if r.checked_mul(r) == Some(v) { Some(r) } else { None }
    }
    let sn = sqrt_int(dn)?;
    let sd = sqrt_int(dd)?;
    let root = |sign: i128| -> Option<Rational> {
        let disc_root = Rational::new(sn, sd)?;
        let term = if sign < 0 { disc_root.negated()? } else { disc_root };
        let n = b.negated()?.plus(term)?;
        n.over(a.times(Rational::from_int(2))?)
    };
    let (lo, hi) = (root(-1)?, root(1)?);
    if lo.numer().checked_mul(hi.denom())? <= hi.numer().checked_mul(lo.denom())? {
        Some((lo, hi))
    } else {
        Some((hi, lo))
    }
}

fn factor_text(root: Rational) -> String {
    if root.numer() < 0 {
        format!("(x + {})", rat_text(root.negated().unwrap_or(Rational::ZERO)))
    } else if root.is_zero() {
        "(x)".into()
    } else {
        format!("(x - {})", rat_text(root))
    }
}

/// Factored form, zero-product branches, and solved branches for a
/// quadratic previous line.
fn quadratic_stages(previous: &str) -> Option<Vec<String>> {
    let peq = split_eq(previous)?;
    let pl = poly_of(&parse(side_text(previous, peq, Side::Left)).ok()?)?;
    let pr = poly_of(&parse(side_text(previous, peq, Side::Right)).ok()?)?;
    let p = psub(&pl, &pr)?;
    if degree(&p) != Some(2) {
        return None;
    }
    let mut stages: Vec<String> = Vec::new();
    stages.push(eq_line(&render_poly(&pl), &render_poly(&pr)));
    let (r1, r2) = quad_roots(&p)?;
    let a = coeff(&p, 2);
    let lead = if a == Rational::ONE {
        String::new()
    } else {
        format!("{}*", num_text(&a))
    };
    // The factored difference equals zero exactly when the line does.
    let factored = format!("{lead}{}{} = 0", factor_text(r1), factor_text(r2));
    stages.push(factored);
    let branch = |r: Rational| {
        let bp: Poly = vec![r.negated().unwrap_or(Rational::ZERO), Rational::ONE];
        format!("{} = 0", render_poly(&bp))
    };
    if r1 == r2 {
        stages.push(branch(r1));
        stages.push(format!("x = {}", rat_text(r1)));
    } else {
        stages.push(format!("{} or {}", branch(r1), branch(r2)));
        stages.push(format!("x = {} or x = {}", rat_text(r1), rat_text(r2)));
    }
    Some(stages)
}

/// Between a function and its derivative claim, or between two
/// derivative claims: the rule applied in the open, then simplified.
fn between_derivative(previous: &str, line: &str) -> Vec<String> {
    if !proven_deriv(previous, line) {
        return Vec::new();
    }
    let Some((left, body, _)) = derivative_body(line) else { return Vec::new() };
    let Ok(f) = parse(&body) else { return Vec::new() };
    let Some(d) = diff(&f) else { return Vec::new() };
    let mut stages = vec![format!("{left} = {}", render_expr(&d))];
    if let Some(dp) = poly_of(&d) {
        stages.push(format!("{left} = {}", render_poly(&dp)));
    }
    // Derivative stages prove line by line: each is a claim the
    // checker judges on its own, against whatever stands before it.
    let mut kept: Vec<String> = Vec::new();
    for st in stages {
        let st = st.trim().to_string();
        if st.is_empty() || norm(&st) == norm(previous) || norm(&st) == norm(line) {
            continue;
        }
        if kept.last().is_some_and(|last| norm(last) == norm(&st)) {
            continue;
        }
        kept.push(st);
        if kept.len() > MAX_BETWEEN {
            return Vec::new();
        }
    }
    if kept.is_empty() {
        return Vec::new();
    }
    let mut before = previous;
    for st in &kept {
        if !proven_deriv(before, st) {
            return Vec::new();
        }
        before = st;
    }
    if !proven_deriv(before, line) {
        return Vec::new();
    }
    kept
}

#[cfg(test)]
mod tests {
    use super::*;

    fn chain_proven(previous: &str, stages: &[String], line: &str) -> bool {
        let mut before = previous;
        for s in stages {
            if !proven(before, s) {
                return false;
            }
            before = s;
        }
        proven(before, line)
    }

    #[test]
    fn sign_slip_is_located_without_the_correction() {
        let loc = locate("3x+6=15", "3x=15+6").expect("sign slip located");
        assert_eq!(loc.side, Side::Right);
        assert_eq!(loc.kind, SlipKind::Sign);
        let hint = located_hint(&loc);
        assert_eq!(hint, "Check the sign on the right side.");
        assert!(!hint.contains('6') && !hint.contains('3'), "no values leak: {hint}");
    }

    #[test]
    fn arithmetic_slip_kept_side_locates() {
        let loc = locate("2x+6=14", "2x+8=14").expect("arithmetic located");
        assert_eq!(loc.side, Side::Left);
        assert_eq!(loc.kind, SlipKind::Arithmetic);
    }

    #[test]
    fn dropped_term_is_located() {
        let loc = locate("2x+6=14", "2x=14").expect("dropped located");
        assert_eq!(loc.side, Side::Left);
        assert_eq!(loc.kind, SlipKind::DroppedTerm);
    }

    #[test]
    fn distribution_slip_is_named() {
        let loc = locate("3(x-2)+4=13", "3x-2+4=13").expect("distribution located");
        assert_eq!(loc.side, Side::Left);
        assert_eq!(loc.kind, SlipKind::Distribution);
    }

    #[test]
    fn ambiguous_slip_refuses() {
        // Either constant on the right repairs the step at scale 1,
        // so no single place can be pointed at.
        assert!(locate("x=3+4", "x=5+4").is_none());
    }

    #[test]
    fn lost_solution_is_named() {
        let loc = locate("x^2=4", "x=2").expect("lost solution located");
        assert_eq!(loc.side, Side::Left);
        assert_eq!(loc.kind, SlipKind::LostSolution);
    }

    #[test]
    fn wrong_derivative_rule_is_located() {
        let loc = locate("y = x(x+1)", "d/dx (x(x + 1)) = 2x").expect("derivative located");
        assert_eq!(loc.side, Side::Right);
        assert_eq!(loc.kind, SlipKind::DerivativeRule);
    }

    #[test]
    fn a_correction_is_proved_and_says_what_changed() {
        let of = |before: &str, line: &str| {
            let c = correction(before, line).unwrap_or_else(|| panic!("{before} -> {line}"));
            assert_eq!(check_step(before, &c.line), Step::Right, "{before} -> {}", c.line);
            // Outside the two stretches nothing moved.
            assert_eq!(line[..c.wrong.start], c.line[..c.right.start]);
            assert_eq!(line[c.wrong.end..], c.line[c.right.end..]);
            (line[c.wrong.clone()].to_string(), c.line[c.right.clone()].to_string(), c.sure)
        };
        assert_eq!(of("2x + 6 = 14", "2x = 9"), ("9".into(), "8".into(), true));
        let (wrong, right, _) = of("x^2 + 3x + 2 = 0", "x^2 + 2 = 0");
        assert_eq!((wrong.trim(), right.replace(' ', "").as_str()), ("", "+3x"));
        let c = correction("2x+6=14", "2x=8");
        assert_eq!(c, None, "a right step has nothing to correct");
    }

    #[test]
    fn right_step_locates_nothing() {
        assert!(locate("2x+6=14", "2x=8").is_none());
    }

    #[test]
    fn between_shows_the_spec_example() {
        let got = between("3(x-2)+4=13", "x=5");
        assert_eq!(
            got.iter().map(|s| s.replace(' ', "")).collect::<Vec<_>>(),
            ["3x-6+4=13", "3x-2=13", "3x=15"]
        );
        assert!(chain_proven("3(x-2)+4=13", &got, "x=5"));
    }

    #[test]
    fn between_covers_a_plain_divide_skip() {
        let got = between("2x=10", "x=5");
        assert!(!got.is_empty(), "the skipped division is shown");
        assert!(chain_proven("2x=10", &got, "x=5"));
    }

    #[test]
    fn between_covers_factoring() {
        let got = between("x^2+5x+6=0", "x=-3 or x=-2");
        assert!(!got.is_empty());
        assert!(got.iter().any(|s| s.contains("(x + 3)")), "factored: {got:?}");
        assert!(chain_proven("x^2+5x+6=0", &got, "x=-3 or x=-2"));
    }

    #[test]
    fn between_covers_simple_fractions() {
        let got = between("(x)/2+1=4", "x=6");
        assert!(!got.is_empty(), "fraction skip shown: {got:?}");
        assert!(chain_proven("(x)/2+1=4", &got, "x=6"));
    }

    #[test]
    fn between_covers_product_and_chain_derivatives() {
        let got = between("y = x(x+1)", "d/dx (x(x + 1)) = (x + 1) + x");
        assert!(!got.is_empty(), "product rule opened: {got:?}");
        assert!(chain_proven("y = x(x+1)", &got, "d/dx (x(x + 1)) = (x + 1) + x"));
        let got = between("y = (x+2)^3", "d/dx ((x+2)^3) = 3(x+2)^2");
        assert!(!got.is_empty(), "chain rule opened: {got:?}");
        assert!(chain_proven("y = (x+2)^3", &got, "d/dx ((x+2)^3) = 3(x+2)^2"));
        let got = between("y = x^3", "d/dx (x^3) = 3x^2");
        assert!(got.is_empty(), "a single power step skips nothing: {got:?}");
    }

    #[test]
    fn between_refuses_unproved_pairs() {
        assert!(between("2x+6=14", "x=5").is_empty(), "wrong next line");
        assert!(between("2x+6=14", "2x+6=14").is_empty(), "no skip");
    }
}
