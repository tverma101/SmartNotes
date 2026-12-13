//! Where a wrong step slips, and what lies between two right steps.
//!
//! Pure functions over checker text. Nothing here can change a verdict:
//! every candidate is only ever offered after the existing checker proves
//! the repaired line, or proves every shown line in sequence, and any
//! doubt (several single changes, an unparseable line, work past the
//! budget) refuses rather than guesses. Calculus 1 is the ceiling.

use crate::math::{
    check_step, derivative_claim, integral_claim, is_constant_claim, is_derivative, is_integral_claim,
    is_limit, is_series_claim, is_trig_claim, limit_claim, names_var, parse, series_claim, trig_claim, AngleUnit,
    DerivativeCheck, DerivativeEvidence, Expr, IntegralCheck, IntegralEvidence, LimitValue, Polynomial,
    Rational, SeriesCheck, SeriesEvidence, Step, substitute_var, TrigCheck, TrigEvidence,
};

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
    Factoring,
    Exponent,
    LostSolution,
    DerivativeRule,
    ChainRule,
    ProductRule,
    QuotientRule,
    ConstantOfIntegration,
    AntiderivativeRule,
    Evaluation,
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
    if previous.len() > MAX_BYTES || line.len() > MAX_BYTES {
        return None;
    }
    if let Some(letter) = own_letter(line).or_else(|| crate::math::sole_letter(&[previous, line])) {
        let x = |s: &str| substitute_var(s, letter, "x");
        let c = correction(&x(previous), &x(line))?;
        let line = substitute_var(&c.line, 'x', &letter.to_string());
        return (line.len() == c.line.len() && (proven(previous, &line) || proven("", &line))).then_some(Correction { line, ..c });
    }
    if let Some(slip) = locate(previous, line) {
        if slip.kind == SlipKind::LostSolution {
            return lost_root(previous, line);
        }
        let other = other_side(previous, line, slip.side);
        if slip.kind == SlipKind::DroppedTerm {
            if let Some(c) = gathered(previous, line) {
                return Some(c);
            }
        }
        // A term miscopied from the line above is put back. But a side
        // that was rewritten is not mended by writing the old one again:
        // the rewriting, or the other side, is put right instead.
        if restates(previous, &slip.fixed) {
            let lone = split_eq(line).is_some_and(|eq| terms_of(side_text(line, eq, slip.side)).len() == 1);
            match slip.kind {
                SlipKind::Factoring => return other,
                SlipKind::DroppedTerm if other.is_some() => return other,
                SlipKind::Sign if lone && other.is_some() => return other,
                _ => {}
            }
        }
        // A sign could as well be wrong on the other side.
        let sure = !(slip.kind == SlipKind::Sign && other.is_some_and(|c| only_sign(line, &c)));
        // A term that goes takes the space before it along.
        let kept = line.char_indices().zip(slip.fixed.chars()).find(|((_, a), b)| a != b).map_or(line.len().min(slip.fixed.len()), |((i, _), _)| i);
        let start = slip.start.min(kept);
        let right = start..slip.fixed.len().checked_sub(line.len() - slip.end)?;
        return Some(Correction { line: slip.fixed, wrong: start..slip.end, right, sure });
    }
    if let Some(fix) = named_derivative(previous, line) {
        return Some(fix);
    }
    if let Some(fix) = exact_fix(previous, line) {
        return Some(fix.correction());
    }
    let repairs = crate::hint::repairs(previous, line)?;
    let r = repairs.best?;
    let fixed = r.apply(line)?;
    // Never offer a line whose answer opens with a stray `+`.
    if answer_opens_with_plus(&fixed) {
        return None;
    }
    let byte = |n: usize| line.char_indices().nth(n).map_or(line.len(), |(i, _)| i);
    let (start, end) = (byte(r.start), byte(r.end));
    // A lone proved small repair points at the slip for certain, except
    // on a plain polynomial step, where `locate` has already weighed
    // every single change and refused: there its refusal stands.
    let sure = repairs.unique && !poly_eq_step(previous, line);
    Some(Correction { line: fixed, wrong: start..end, right: start..start + r.to.len(), sure })
}

/// The proved correction of wrong line `l` of a whole page. `before` is the
/// last checked line above it. Where that line alone does not settle it, the
/// question an `= ...` goes on from, or any earlier line, may; whatever is
/// offered, the page with that one line changed has to check.
pub fn page_correction(lines: &[&str], l: usize, before: &str) -> Option<Correction> {
    let line = *lines.get(l)?;
    let holds = |c: &Correction| {
        let mut page = lines[..=l].to_vec();
        page[l] = &c.line;
        use crate::check::LineState;
        // Said plainly right: not context, not a guess, not right only in places.
        !matches!(
            crate::check::check(&page).lines.get(l),
            None | Some(
                LineState::Premise
                    | LineState::Wrong { .. }
                    | LineState::Carried { .. }
                    | LineState::Unsupported(_)
                    | LineState::TrigDomainOnly { .. }
            )
        )
    };
    if let Some(c) = correction(before, line).filter(holds) {
        return Some(c);
    }
    let goes_on = line.trim_start().starts_with('=');
    let signs = equals_at(line);
    if goes_on || signs.len() > 1 {
        let asked = if goes_on { lines[..l].iter().rev().find(|t| !t.trim_start().starts_with('='))? } else { line };
        let head = asked[..equals_at(asked).first().copied().unwrap_or(asked.len())].trim();
        for (i, at) in signs.iter().enumerate() {
            let (from, to) = (at + 1, signs.get(i + 1).copied().unwrap_or(line.len()));
            let claim = format!("{head} ={}", &line[from..to]);
            let lead = claim.len() - (to - from);
            let Some(c) = correction("", &claim).filter(|c| c.line.starts_with(&claim[..lead])) else { continue };
            let back = |r: &std::ops::Range<usize>| r.start - lead + from..r.end - lead + from;
            let found = Correction {
                line: format!("{}{}{}", &line[..from], &c.line[lead..], &line[to..]),
                wrong: back(&c.wrong),
                right: back(&c.right),
                sure: c.sure,
            };
            if holds(&found) {
                return Some(found);
            }
        }
    }
    lines[..l].iter().rev().take(MAX_TERMS).filter(|t| **t != before).find_map(|t| correction(t, line).filter(holds))
}

/// The equals signs of a line outside any bracket, as byte offsets.
fn equals_at(line: &str) -> Vec<usize> {
    let mut depth = 0i32;
    let mut found = Vec::new();
    for (i, c) in line.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 && !line[..i].ends_with(['<', '>', '!']) => found.push(i),
            _ => {}
        }
    }
    found
}

/// The letter a derivative line is about when it is not `x`. The rules are
/// written in `x`, so such a line is worked in `x` and named back.
fn own_letter(line: &str) -> Option<char> {
    let letter = line.trim_start().strip_prefix("d/d")?.chars().next().filter(|c| c.is_ascii_lowercase() && *c != 'x')?;
    (!names_var(line, 'x') && names_var(line, letter)).then_some(letter)
}

/// `5x = 4` under `3x + 1 = 2x + 5`, where the numbers were gathered rightly
/// and the letters were not, or the other way round: the one that went wrong.
fn gathered(previous: &str, line: &str) -> Option<Correction> {
    let (peq, eq) = (split_eq(previous)?, split_eq(line)?);
    let poly = |s: &str, eq, side| parse(side_text(s, eq, side)).ok().and_then(|e| poly_of(&e));
    let p = psub(&poly(previous, peq, Side::Left)?, &poly(previous, peq, Side::Right)?)?;
    let (l, r) = (poly(line, eq, Side::Left)?, poly(line, eq, Side::Right)?);
    if degree(&p) != Some(1) || monomial(&l)?.1 != 1 || degree(&r).is_some_and(|d| d > 0) {
        return None;
    }
    let (many, number) = (coeff(&p, 1), coeff(&p, 0).negated()?);
    let (wrote_many, wrote) = (coeff(&l, 1), coeff(&r, 0));
    let turned = |a: Rational, b: Rational| a == b || b.negated() == Some(a);
    let (many_right, number_right) = (turned(wrote_many, many), turned(wrote, number) && !number.is_zero());
    if many_right == number_right {
        return None;
    }
    let (side, with) = if number_right {
        let a = if wrote == number { many } else { many.negated()? };
        (Side::Left, render_poly(&vec![Rational::ZERO, a]))
    } else {
        (Side::Right, rat_text(if wrote_many == many { number } else { number.negated()? }))
    };
    let (a, b) = side_span(line, eq, side);
    let text = &line[a..b];
    let start = a + (text.len() - text.trim_start().len());
    let end = a + text.trim_end().len();
    let fixed = format!("{}{with}{}", &line[..start], &line[end..]);
    proven(previous, &fixed).then(|| Correction { line: fixed, wrong: start..end, right: start..start + with.len(), sure: true })
}

/// Whether `fixed` only says the line above again. Spreading a factor the
/// line above still holds is a step of its own, not a repeat.
fn restates(previous: &str, fixed: &str) -> bool {
    let sides = |s: &str| {
        let eq = split_eq(s)?;
        let side = |side| parse(side_text(s, eq, side)).ok().and_then(|e| Some((factored(&e), poly_of(&e)?)));
        Some([side(Side::Left)?, side(Side::Right)?])
    };
    match (sides(previous), sides(fixed)) {
        (Some([a, b]), Some([c, d])) => (a == c && b == d) || (a == d && b == c),
        _ => norm(previous) == norm(fixed),
    }
}

/// Whether a correction changes nothing but a leading minus.
fn only_sign(line: &str, c: &Correction) -> bool {
    let bare = |s: &str| norm(s).trim_start_matches(['-', '\u{2212}']).to_string();
    bare(&line[c.wrong.clone()]) == bare(&c.line[c.right.clone()])
}

/// The line with the side across from `slipped` put right: the number that
/// side must be, or the left side's true factors when it equals nought. Never
/// sure, because the change could have been made on either side.
fn other_side(previous: &str, line: &str, slipped: Side) -> Option<Correction> {
    let (peq, eq) = (split_eq(previous)?, split_eq(line)?);
    let poly = |s: &str, eq, side| parse(side_text(s, eq, side)).ok().and_then(|e| poly_of(&e));
    let p = psub(&poly(previous, peq, Side::Left)?, &poly(previous, peq, Side::Right)?)?;
    let top = degree(&p).filter(|&d| d > 0)?;
    let kept = poly(line, eq, slipped)?;
    let across = if slipped == Side::Left { Side::Right } else { Side::Left };
    let offer = |side: Side, with: String| {
        let (a, b) = side_span(line, eq, side);
        let text = &line[a..b];
        let start = a + (text.len() - text.trim_start().len());
        let end = a + text.trim_end().len();
        let fixed = format!("{}{with}{}", &line[..start], &line[end..]);
        (start < end && fixed != line && !restates(previous, &fixed) && proven(previous, &fixed))
            .then(|| Correction { line: fixed, wrong: start..end, right: start..start + with.len(), sure: false })
    };
    // Everything but the number has to match the line above already.
    if degree(&poly(line, eq, across)?).is_none_or(|d| d == 0) && degree(&kept) == Some(top) {
        let k = coeff(&kept, top).over(coeff(&p, top))?;
        let rest = psub(&kept, &pscale(&p, k)?)?;
        if degree(&rest).is_none_or(|d| d == 0) {
            if let Some(c) = offer(across, rat_text(coeff(&rest, 0))) {
                return Some(c);
            }
        }
    }
    let written = parse(side_text(line, eq, slipped)).ok()?;
    if factored(&written) && poly(line, eq, across)?.is_empty() {
        let (r1, r2) = quad_roots(&p)?;
        let a = coeff(&p, 2);
        let lead = if a == Rational::ONE { String::new() } else { num_text(&a) };
        let both = if r1 == r2 { format!("{}^2", factor_text(r1)) } else { format!("{}{}", factor_text(r1), factor_text(r2)) };
        return offer(slipped, format!("{lead}{both}"));
    }
    None
}

/// `x = 3` where the line above has two roots: the one left out, added.
fn lost_root(previous: &str, line: &str) -> Option<Correction> {
    let peq = split_eq(previous)?;
    let eq = split_eq(line)?;
    let poly = |side| parse(side_text(previous, peq, side)).ok().and_then(|e| poly_of(&e));
    let (r1, r2) = quad_roots(&psub(&poly(Side::Left)?, &poly(Side::Right)?)?)?;
    let var = side_text(line, eq, Side::Left);
    if var.len() != 1 || !var.starts_with(|c: char| c.is_ascii_alphabetic()) {
        return None;
    }
    let end = line.trim_end().len();
    [r1, r2].into_iter().find_map(|r| {
        let add = format!(" or {var} = {}", rat_text(r));
        let fixed = format!("{}{add}", &line[..end]);
        proven(previous, &fixed).then(|| Correction { line: fixed, wrong: end..end, right: end..end + add.len(), sure: true })
    })
}

/// The letter `f(t) = ...` takes.
fn argument(line: &str) -> Option<char> {
    let mut name = line.split_once('=')?.0.trim().strip_suffix(')')?.split_once('(')?.1.trim().chars();
    name.next().filter(|c| c.is_ascii_lowercase() && name.next().is_none())
}

/// `f'(x) = ...` or `dy/dx = ...` under the function it comes from: the
/// rule is worked on the written body, and only its answer is carried back.
fn named_derivative(previous: &str, line: &str) -> Option<Correction> {
    if let Some(letter) = argument(previous).filter(|c| *c != 'x') {
        if !names_var(previous, 'x') && !names_var(line, 'x') {
            let x = |s: &str| substitute_var(s, letter, "x").replace(&format!("/d{letter}"), "/dx");
            let c = named_derivative(&x(previous), &x(line))?;
            let fixed = substitute_var(&c.line, 'x', &letter.to_string()).replace("/dx", &format!("/d{letter}"));
            return Some(Correction { line: fixed, ..c });
        }
    }
    let (name, body) = previous.split_once('=')?;
    let (claim, _) = line.split_once('=')?;
    let (name, claim) = (norm(name), norm(claim));
    let var = match name.strip_suffix(')').and_then(|n| n.split_once('(')) {
        Some((f, var)) => {
            let prime = format!("{f}'({var})");
            let quotient = format!("d{f}/d{var}");
            (claim == prime || claim == quotient).then(|| var.to_string())?
        }
        None => match (name.as_str(), claim.as_str()) {
            ("y", "y'" | "dy/dx") | ("y'", "y''") | ("dy/dx", "d^2y/dx^2") => "x".to_string(),
            _ => return None,
        },
    };
    let answer = line.find('=')? + 1;
    let alone = format!("d/d{var} ({}) =", body.trim());
    let c = correction("", &format!("{alone}{}", &line[answer..]))?;
    let back = |r: &std::ops::Range<usize>| Some(r.start.checked_sub(alone.len())? + answer..r.end.checked_sub(alone.len())? + answer);
    // Proved as the rule on the written body, which is all it says.
    let fixed = format!("{}{}", &line[..answer], c.line.strip_prefix(&alone)?);
    Some(Correction { line: fixed, wrong: back(&c.wrong)?, right: back(&c.right)?, sure: c.sure })
}

/// Whether the first character of the answer side is `+`.
fn answer_opens_with_plus(line: &str) -> bool {
    claim_eq(line).is_some_and(|at| line[at + 1..].trim_start().starts_with('+'))
}

/// A plain polynomial equation step: both lines split at `=` with
/// polynomial sides on all four.
fn poly_eq_step(previous: &str, line: &str) -> bool {
    let both = |s: &str| {
        let eq = split_eq(s)?;
        [Side::Left, Side::Right]
            .iter()
            .all(|&side| parse(side_text(s, eq, side)).ok().and_then(|e| poly_of(&e)).is_some())
            .then_some(())
    };
    both(previous).is_some() && both(line).is_some()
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
        SlipKind::Factoring => {
            format!("Multiply out the {side} side and compare it with the line above.")
        }
        SlipKind::Exponent => format!("Check the exponent on the {side} side."),
        SlipKind::LostSolution => {
            format!("Check whether a solution went missing on the {side} side.")
        }
        SlipKind::DerivativeRule => {
            format!("Check which derivative rule fits on the {side} side.")
        }
        SlipKind::ChainRule => format!("Check the chain rule on the {side} side."),
        SlipKind::ProductRule => format!("Check the product rule on the {side} side."),
        SlipKind::QuotientRule => format!("Check the quotient rule on the {side} side."),
        SlipKind::ConstantOfIntegration => {
            format!("Check the constant of integration on the {side} side.")
        }
        SlipKind::AntiderivativeRule => {
            format!("Check which antiderivative rule fits on the {side} side.")
        }
        SlipKind::Evaluation => format!("Check the evaluation on the {side} side."),
    }
}

// ---- polynomials as plain coefficient lists (index is the power) ----

pub(crate) type Poly = Vec<Rational>;

pub(crate) fn coeff(p: &Poly, d: usize) -> Rational {
    p.get(d).copied().unwrap_or(Rational::ZERO)
}

pub(crate) fn degree(p: &Poly) -> Option<usize> {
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

pub(crate) fn psub(a: &Poly, b: &Poly) -> Option<Poly> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for d in 0..n {
        out.push(coeff(a, d).minus(coeff(b, d))?);
    }
    Some(trim(out))
}

pub(crate) fn pscale(a: &Poly, k: Rational) -> Option<Poly> {
    let mut out = Vec::with_capacity(a.len());
    for &c in a {
        out.push(c.times(k)?);
    }
    Some(trim(out))
}

pub(crate) fn poly_of(e: &Expr) -> Option<Poly> {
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

pub(crate) fn rat_text(r: Rational) -> String {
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
pub(crate) fn render_poly(p: &Poly) -> String {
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

pub(crate) fn num_text(r: &Rational) -> String {
    if r.denom() == 1 {
        r.numer().to_string()
    } else {
        format!("({}/{})", r.numer(), r.denom())
    }
}

/// An expression as checker text, with just enough parentheses for the
/// parser to read it back as the same tree.
pub(crate) fn render_expr(e: &Expr) -> String {
    expr_at(e, 0)
}

fn expr_at(e: &Expr, min_prec: u8) -> String {
    match e {
        Expr::Number(r) => {
            if (r.numer() < 0 && min_prec > 1) || (r.denom() != 1 && min_prec > 3) {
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
                Expr::Number(r) if r.numer() >= 0 => num_text(r),
                Expr::X | Expr::Pow(..) | Expr::Sqrt(_) => expr_at(b, 0),
                _ => format!("({})", expr_at(b, 0)),
            };
            let s = format!("{num}/{den}");
            if min_prec > 2 { format!("({s})") } else { s }
        }
        Expr::Pow(base, n) => {
            let b = match base.as_ref() {
                Expr::X => expr_at(base, 0),
                Expr::Number(r) if r.numer() >= 0 => num_text(r),
                Expr::Sqrt(_) | Expr::Sin(_) | Expr::Cos(_) | Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_) | Expr::Cot(_) => expr_at(base, 0),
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
        Expr::Log { base, arg } if **base == Expr::E => format!("ln({})", expr_at(arg, 0)),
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
        let digits = out.ends_with(|c: char| c.is_ascii_digit()) && body.starts_with(|c: char| c.is_ascii_digit());
        if i == 0 || (i == 1 && matches!(factors[0], Expr::Number(_)) && !digits) {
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
pub(crate) fn split_eq(s: &str) -> Option<(usize, usize)> {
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
        // A term put right to nought goes, rather than staying as `+ 0`.
        let repl = if index > 0 && matches!(norm(repl).as_str(), "+0" | "-0") { "" } else { repl };
        let mut s = String::with_capacity(text.len() + repl.len());
        s.push_str(&text[..p.start]);
        if repl.is_empty() {
            s.truncate(s.trim_end().len());
        }
        s.push_str(if s.ends_with(' ') { repl.trim_start() } else { repl });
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

pub(crate) fn side_text(line: &str, eq: (usize, usize), side: Side) -> &str {
    let (a, b) = side_span(line, eq, side);
    line[a..b].trim()
}

pub(crate) fn proven(previous: &str, line: &str) -> bool {
    check_step(previous, line) == Step::Right
}

/// A derivative claim is judged on its own line, whatever stands
/// before it; `check_step(line, line)` is that judgement.
fn proven_deriv(before: &str, line: &str) -> bool {
    proven(before, line) || (is_derivative(line) && check_step(line, line) == Step::Right)
}

pub(crate) fn norm(s: &str) -> String {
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
pub(crate) fn diff(e: &Expr) -> Option<Expr> {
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
        Expr::Sin(a) => diff(a).map(|d| mk_mul(Expr::Cos(a.clone()), d)),
        Expr::Cos(a) => diff(a).map(|d| mk_mul(Expr::Neg(Box::new(Expr::Sin(a.clone()))), d)),
        Expr::Tan(a) => diff(a).map(|d| mk_mul(mk_pow(Expr::Sec(a.clone()), 2), d)),
        Expr::Sec(a) => {
            diff(a).map(|d| mk_mul(mk_mul(Expr::Sec(a.clone()), Expr::Tan(a.clone())), d))
        }
        Expr::Csc(a) => diff(a).map(|d| {
            mk_mul(Expr::Neg(Box::new(mk_mul(Expr::Csc(a.clone()), Expr::Cot(a.clone())))), d)
        }),
        Expr::Cot(a) => {
            diff(a).map(|d| mk_mul(Expr::Neg(Box::new(mk_pow(Expr::Csc(a.clone()), 2))), d))
        }
        Expr::Exp(a, b) => {
            if matches!(a.as_ref(), Expr::E) {
                diff(b).map(|d| mk_mul(Expr::Exp(a.clone(), b.clone()), d))
            } else if !has_x(a) {
                let db = diff(b)?;
                let log = Expr::Log { base: Box::new(Expr::E), arg: a.clone() };
                Some(mk_mul(mk_mul(Expr::Exp(a.clone(), b.clone()), log), db))
            } else {
                None
            }
        }
        Expr::Log { base, arg } => {
            let da = diff(arg)?;
            match base.as_ref() {
                Expr::E => Some(Expr::Div(Box::new(da), arg.clone())),
                _ if !has_x(base) => {
                    let log = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
                    Some(Expr::Div(Box::new(da), Box::new(mk_mul((**arg).clone(), log))))
                }
                _ => None,
            }
        }
        Expr::Asin(a) => diff(a).map(|d| {
            let inside = mk_sub(num_expr(Rational::ONE), mk_pow((**a).clone(), 2));
            Expr::Div(Box::new(d), Box::new(Expr::Sqrt(Box::new(inside))))
        }),
        Expr::Acos(a) => diff(a).map(|d| {
            let inside = mk_sub(num_expr(Rational::ONE), mk_pow((**a).clone(), 2));
            Expr::Neg(Box::new(Expr::Div(Box::new(d), Box::new(Expr::Sqrt(Box::new(inside))))))
        }),
        Expr::Atan(a) => diff(a).map(|d| {
            Expr::Div(Box::new(d), Box::new(mk_add(num_expr(Rational::ONE), mk_pow((**a).clone(), 2))))
        }),
        Expr::Pi | Expr::E => Some(num_expr(Rational::ZERO)),
        _ => None,
    }
}

/// Additive terms of an expression, signs folded into each term.
fn sum_terms(e: &Expr) -> Vec<Expr> {
    let s = simp(e);
    let mut out = Vec::new();
    fn walk(e: Expr, neg: bool, out: &mut Vec<Expr>) {
        match e {
            Expr::Add(a, b) => {
                walk(*a, neg, out);
                walk(*b, neg, out);
            }
            Expr::Sub(a, b) => {
                walk(*a, neg, out);
                walk(*b, !neg, out);
            }
            Expr::Neg(a) => walk(*a, !neg, out),
            other => out.push(if neg { Expr::Neg(Box::new(other)) } else { other }),
        }
    }
    walk(s, false, &mut out);
    out
}

/// Which derivative rule the claimed side provably slips on: the
/// outer derivative without its inner factor, a product term or
/// every factor differentiated, or a quotient with the denominator
/// rule dropped. Anything else is the plain derivative rule.
fn derivative_kind(body: &Expr, claimed: &Expr, want: &Expr) -> SlipKind {
    let body_s = simp(body);
    if let Some(outer) = chain_outer(&body_s) {
        if equiv_expr(claimed, &outer) {
            if let Some(inner) = chain_inner(&body_s) {
                if diff(inner).is_some_and(|d| !equiv_expr(&d, &Expr::Number(Rational::ONE))) {
                    return SlipKind::ChainRule;
                }
            }
        }
    }
    let mut flat: Vec<&Expr> = Vec::new();
    flatten_mul(&body_s, &mut flat);
    let xs: Vec<Expr> = flat.iter().filter(|f| has_x(f)).map(|f| (*f).clone()).collect();
    if xs.len() >= 2 {
        let consts: Vec<Expr> = flat.iter().filter(|f| !has_x(f)).map(|f| (*f).clone()).collect();
        let prod = |parts: &[Expr]| {
            parts.iter().cloned().reduce(|a, b| Expr::Mul(Box::new(a), Box::new(b)))
        };
        let mut cands: Vec<Expr> = Vec::new();
        if xs.iter().all(|f| diff(f).is_some()) {
            let mut all: Vec<Expr> = consts.clone();
            all.extend(xs.iter().map(|f| diff(f).expect("checked")));
            if let Some(p) = prod(&all) {
                cands.push(p);
            }
        }
        for i in 0..xs.len() {
            if let Some(d) = diff(&xs[i]) {
                let mut parts: Vec<Expr> = consts.clone();
                for (j, f) in xs.iter().enumerate() {
                    parts.push(if j == i { d.clone() } else { f.clone() });
                }
                if let Some(p) = prod(&parts) {
                    cands.push(p);
                }
            }
        }
        for t in sum_terms(want) {
            cands.push(t);
        }
        if cands.iter().any(|c| equiv_expr(claimed, c)) {
            return SlipKind::ProductRule;
        }
    }
    if let Expr::Div(a, b) = &body_s {
        if has_x(a) && has_x(b) {
            if let (Some(da), Some(db)) = (diff(a), diff(b)) {
                let numer = Expr::Sub(
                    Box::new(mk_mul(da.clone(), (**b).clone())),
                    Box::new(mk_mul((**a).clone(), db.clone())),
                );
                let cands = [
                    Expr::Div(Box::new(da), b.clone()),
                    Expr::Div(Box::new(numer.clone()), b.clone()),
                    numer,
                ];
                if cands.iter().any(|c| equiv_expr(claimed, c)) {
                    return SlipKind::QuotientRule;
                }
            }
        }
    }
    SlipKind::DerivativeRule
}

/// A trailing `+ C` or `- C` on a claimed primitive, as written.
fn family_suffix(claimed: &str) -> Option<&'static str> {
    let t = claimed.trim();
    let head = t.strip_suffix('C')?.trim_end();
    if head.ends_with('+') {
        Some(" + C")
    } else if head.ends_with('-') {
        Some(" - C")
    } else {
        None
    }
}

fn strip_family_text(claimed: &str) -> &str {
    let t = claimed.trim();
    if family_suffix(t).is_none() {
        return t;
    }
    let head = t.strip_suffix('C').unwrap_or(t).trim_end();
    head.strip_suffix('+')
        .or_else(|| head.strip_suffix('-'))
        .unwrap_or(head)
        .trim_end()
}

fn with_family(prim: String, claimed: &str) -> String {
    match family_suffix(claimed) {
        Some(s) => format!("{prim}{s}"),
        None => prim,
    }
}

/// Which antiderivative rule the claimed side provably slips on:
/// the integrand differentiated instead, the power raised without
/// dividing, or a primitive differing only by a constant.
fn antiderivative_kind(integrand: &Expr, claimed: &str) -> SlipKind {
    let Ok(ce) = parse(strip_family_text(claimed)) else {
        return SlipKind::AntiderivativeRule;
    };
    let f = simp(integrand);
    if let Some(d) = diff(&f) {
        if equiv_expr(&ce, &d) {
            return SlipKind::AntiderivativeRule;
        }
    }
    if let (Some(cp), Some(ip)) = (poly_of(&ce), poly_of(&f)) {
        if let (Some((cc, dd)), Some((kc, kd))) = (monomial(&cp), monomial(&ip)) {
            if kc == cc && kd + 1 == dd {
                return SlipKind::AntiderivativeRule;
            }
        }
        let mut prim: Poly = Vec::new();
        let mut built = true;
        for d in 0..ip.len() {
            let c = coeff(&ip, d);
            if c.is_zero() {
                continue;
            }
            match over_int(c, i128::try_from(d).unwrap_or(0) + 1) {
                Some(v) => {
                    while prim.len() <= d + 1 {
                        prim.push(Rational::ZERO);
                    }
                    prim[d + 1] = v;
                }
                None => built = false,
            }
        }
        if built {
            if let Some(delta) = psub(&cp, &prim) {
                if monomial(&delta).is_some_and(|(_, d)| d == 0) {
                    return SlipKind::ConstantOfIntegration;
                }
            }
        }
    }
    SlipKind::AntiderivativeRule
}

fn limit_text(v: LimitValue) -> String {
    match v {
        LimitValue::Finite(r) => rat_text(r),
        LimitValue::Constant(c) => c.text(),
        LimitValue::Symbolic(s) => s.as_str().to_string(),
        LimitValue::PositiveInfinity => "inf".to_string(),
        LimitValue::NegativeInfinity => "-inf".to_string(),
        LimitValue::DoesNotExist => "DNE".to_string(),
    }
}

/// An exact algebraic value in checker spelling: roots as `sqrt(..)`,
/// an implied product written out.
fn surd_display(s: &str) -> String {
    let mut t = s.to_string();
    for (a, b) in [("√2", "sqrt(2)"), ("√3", "sqrt(3)"), ("√5", "sqrt(5)"), ("√6", "sqrt(6)")] {
        t = t.replace(a, b);
    }
    let mut out = String::new();
    let mut prev: Option<char> = None;
    let mut rest = t.as_str();
    while !rest.is_empty() {
        if rest.starts_with("sqrt(") && prev.is_some_and(|p| p.is_ascii_digit()) {
            out.push('*');
        }
        let c = rest.chars().next().expect("a char");
        out.push(c);
        prev = Some(c);
        rest = &rest[c.len_utf8()..];
    }
    out
}

/// Candidate right sides carrying the checker's own exact value for
/// an evaluated claim: a limit, a definite integral, a sum, a trig
/// value, or a constant claim.
fn evaluated_rhs(line: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    if is_limit(line) {
        if let Ok(c) = limit_claim(line) {
            if !c.holds() {
                out.push(limit_text(c.actual));
            }
        }
    }
    if is_integral_claim(line) {
        if let Ok(IntegralCheck::Wrong { evidence }) = integral_claim(line) {
            match evidence {
                IntegralEvidence::Value { actual, .. } | IntegralEvidence::Area { actual, .. } => out.push(rat_text(actual)),
                IntegralEvidence::ValueConst { actual, .. } => out.push(actual),
                _ => {}
            }
        }
    }
    if is_series_claim(line) {
        if let Ok(SeriesCheck::Wrong { evidence }) = series_claim(line) {
            match evidence {
                SeriesEvidence::FiniteSum { actual, .. } | SeriesEvidence::Value { actual, .. } => {
                    out.push(rat_text(actual));
                }
                SeriesEvidence::Sequence { actual, .. } => out.push(limit_text(actual)),
                _ => {}
            }
        }
    }
    if is_trig_claim(line) {
        if let Ok(TrigCheck::Wrong { evidence: TrigEvidence::Value { actual, .. } }) = trig_claim(line) {
            out.push(surd_display(&actual.display()));
        }
    }
    if is_constant_claim(line) {
        if let Some(eq) = claim_eq(line) {
            let sides = (parse(line[..eq].trim()), parse(line[eq + 1..].trim()));
            if let (Ok(l), Ok(r)) = sides {
                if let (Some(lv), Some(rv)) = (l.constant(), r.constant()) {
                    if lv != rv {
                        out.push(rat_text(lv));
                    }
                }
            }
        }
    }
    out
}

/// Whether a candidate right side is written cleanly: no stray
/// leading `+`, no unit coefficients or powers, no uneven spacing.
fn clean_rhs(s: &str) -> bool {
    if s.trim() != s
        || s.is_empty()
        || s.starts_with('+')
        || s.contains("++")
        || s.contains("  ")
        || s.contains("()")
        || s.contains("sqrt(1)")
        || s.contains("sqrt(0)")
        || s.contains("*(1)")
    {
        return false;
    }
    let cs: Vec<char> = s.chars().collect();
    for i in 0..cs.len() {
        if cs[i] == '^' {
            let mut j = i + 1;
            if j < cs.len() && cs[j] == '(' {
                j += 1;
            }
            let neg = j < cs.len() && cs[j] == '-';
            if neg {
                j += 1;
            }
            let start = j;
            while j < cs.len() && cs[j].is_ascii_digit() {
                j += 1;
            }
            if j > start && !neg {
                let run: String = cs[start..j].iter().collect();
                if run == "0" || run == "1" {
                    return false;
                }
            }
        }
        if cs[i] == '1' && i + 1 < cs.len() && cs[i + 1] == 'x' && !(i > 0 && cs[i - 1].is_ascii_digit()) {
            return false;
        }
    }
    true
}

/// The byte of the claim `=` in a line: the last top-level equals
/// sign that is not part of a comparison, outside any braces.
fn claim_eq(line: &str) -> Option<usize> {
    let v: Vec<(usize, char)> = line.char_indices().collect();
    let mut depth = 0i32;
    let mut found = None;
    for (idx, &(i, c)) in v.iter().enumerate() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => {
                let prev = (idx > 0).then(|| v[idx - 1].1);
                let next = v.get(idx + 1).map(|&(_, c)| c);
                if !matches!(prev, Some('<' | '>' | '!' | '=')) && next != Some('=') {
                    found = Some(i);
                }
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    found
}

fn alone_wrong(line: &str) -> bool {
    matches!(check_step("", line), Step::Wrong { .. })
        || (is_derivative(line) && matches!(check_step(line, line), Step::Wrong { .. }))
}

fn proves_claim(previous: &str, candidate: &str) -> bool {
    proven(previous, candidate)
        || proven("", candidate)
        || (is_derivative(candidate) && matches!(check_step(candidate, candidate), Step::Right))
}

/// The integrand text of an indefinite integral claim's left side.
fn indefinite_integrand(lhs: &str) -> Option<String> {
    let t = lhs.trim();
    let rest = t.strip_prefix("int").or_else(|| t.strip_prefix('∫'))?;
    let r = rest.trim_start();
    if r.starts_with('_') {
        return None;
    }
    if r.starts_with(|c: char| c.is_ascii_digit()) {
        let head = r.split_whitespace().next().unwrap_or("");
        if head.contains('^') {
            return None;
        }
    }
    let body = r.strip_suffix("dx")?.trim();
    (!body.is_empty()).then(|| body.to_string())
}

/// A proved correction built from the exact answer: the corrected
/// line, the wrong span in the student's line, the written span in
/// the corrected line, and which rule the slip provably is.
struct ExactFix {
    corrected: String,
    wrong: std::ops::Range<usize>,
    right: std::ops::Range<usize>,
    kind: SlipKind,
    term_index: usize,
    sure: bool,
}

impl ExactFix {
    fn correction(&self) -> Correction {
        Correction {
            line: self.corrected.clone(),
            wrong: self.wrong.clone(),
            right: self.right.clone(),
            sure: self.sure,
        }
    }
    fn located(&self) -> Located {
        Located {
            side: Side::Right,
            term_index: self.term_index,
            kind: self.kind,
            start: self.wrong.start,
            end: self.wrong.end,
            fixed: self.corrected.clone(),
        }
    }
}

fn splice_rhs(line: &str, rhs_start: usize, rhs_end: usize, new_rhs: &str) -> String {
    format!("{}{}{}", &line[..rhs_start], new_rhs.trim(), &line[rhs_end..])
}

/// Narrow a proved whole-answer correction to the one claimed term
/// whose replacement by written terms of the true answer proves the
/// line, when exactly one term can. Returns the wrong span in the
/// student's line, the written span in the corrected line, and the
/// term index.
fn term_splice(
    previous: &str,
    line: &str,
    corrected: &str,
    claimed: &str,
    cand: &str,
    rhs: (usize, usize),
) -> Option<(std::ops::Range<usize>, std::ops::Range<usize>, usize)> {
    let (rhs_start, rhs_end) = rhs;
    let ct = terms_of(claimed);
    let nt = terms_of(cand);
    if ct.is_empty() || nt.is_empty() || ct.len() > 8 || nt.len() > 8 {
        return None;
    }
    let mut hits: Vec<(usize, std::ops::Range<usize>, std::ops::Range<usize>, String)> = Vec::new();
    let mut tried: std::collections::HashSet<String> = std::collections::HashSet::new();
    for i in 0..ct.len() {
        for j in 0..=nt.len() {
            for k in j..=nt.len() {
                let raw = if k > j { &cand[nt[j].start..nt[k - 1].end] } else { "" };
                let mut repl = raw.to_string();
                if i == 0 {
                    if let Some(rest) = repl.strip_prefix('+') {
                        repl = rest.trim_start().to_string();
                    }
                } else if !repl.is_empty() && !repl.starts_with('+') && !repl.starts_with('-') {
                    repl = format!("+ {repl}");
                }
                let new_rhs = format!("{}{}{}", &claimed[..ct[i].start], repl, &claimed[ct[i].end..]);
                let new_line = splice_rhs(line, rhs_start, rhs_end, &new_rhs);
                if new_line == line || !tried.insert(new_line.clone()) {
                    continue;
                }
                if !proves_claim(previous, &new_line) {
                    continue;
                }
                let right = if k > j {
                    (rhs_start + nt[j].start)..(rhs_start + nt[k - 1].end)
                } else {
                    let at = if j < nt.len() { rhs_start + nt[j].start } else { rhs_start + cand.len() };
                    at..at
                };
                hits.push((i, rhs_start + ct[i].start..rhs_start + ct[i].end, right, new_line));
            }
        }
    }
    let mut terms: Vec<usize> = hits.iter().map(|h| h.0).collect();
    terms.sort_unstable();
    terms.dedup();
    if terms.len() != 1 {
        return None;
    }
    let i = terms[0];
    let chosen = hits
        .iter()
        .filter(|h| h.0 == i)
        .min_by_key(|h| (h.3 != corrected, h.2.len()))
        .expect("a hit");
    Some((chosen.1.clone(), chosen.2.clone(), i))
}

/// The wrong span for a proved exact correction: a lone small repair
/// of the same line first, then the one replaceable term, then the
/// whole answer, which is certainly wrong on a claim judged alone.
fn choose_span(
    previous: &str,
    line: &str,
    corrected: &str,
    claimed: &str,
    cand: &str,
    rhs: (usize, usize),
    kind: SlipKind,
) -> (std::ops::Range<usize>, std::ops::Range<usize>, bool, usize) {
    let (rhs_start, rhs_end) = rhs;
    let byte = |n: usize| line.char_indices().nth(n).map_or(line.len(), |(i, _)| i);
    for prev in [previous, ""] {
        if let Some(reps) = crate::hint::repairs(prev, line) {
            if reps.unique {
                if let Some(r) = reps.best {
                    if r.apply(line).as_deref() == Some(corrected) {
                        let (s, e) = (byte(r.start), byte(r.end));
                        let off = s.saturating_sub(rhs_start);
                        let ti = terms_of(claimed)
                            .iter()
                            .position(|t| t.start <= off && off < t.end)
                            .unwrap_or(0);
                        return (s..e, s..s + r.to.len(), true, ti);
                    }
                }
            }
        }
        if prev.is_empty() {
            break;
        }
    }
    if let Some((wrong, right, ti)) =
        term_splice(previous, line, corrected, claimed, cand, rhs)
    {
        return (wrong, right, true, ti);
    }
    let sure = kind == SlipKind::Evaluation || terms_of(claimed).len() == 1;
    ((rhs_start..rhs_end), rhs_start..(rhs_start + cand.len()), sure, 0)
}

/// A correction built from the exact derivative, antiderivative or
/// evaluated value of a claim judged on its own. The question side
/// is kept character for character; the candidate is offered only
/// once the checker proves the whole corrected line.
fn exact_fix(previous: &str, line: &str) -> Option<ExactFix> {
    if !alone_wrong(line) {
        return None;
    }
    let eq = claim_eq(line)?;
    let after = &line[eq + 1..];
    let rhs_start = eq + 1 + (after.len() - after.trim_start().len());
    let rhs_end = eq + 1 + after.trim_end().len();
    if rhs_start >= rhs_end || line[..eq].trim().is_empty() {
        return None;
    }
    let claimed = &line[rhs_start..rhs_end];
    let lhs = line[..eq].trim();
    let mut options: Vec<(String, SlipKind)> = Vec::new();
    if is_derivative(line) {
        if let Some((_, body_text, _)) = derivative_body(line) {
            if let Ok(body) = parse(&body_text) {
                if let Some(want) = diff(&body) {
                    let kind = parse(claimed)
                        .map(|c| derivative_kind(&body, &c, &want))
                        .unwrap_or(SlipKind::DerivativeRule);
                    options.extend(render_nice_variants(&want).into_iter().map(|t| (t, kind)));
                    if let Ok(DerivativeCheck::Wrong {
                        evidence: DerivativeEvidence::Symbolic { expected, .. },
                    }) = derivative_claim(line)
                    {
                        options.push((expected, kind));
                    }
                }
            }
        }
    }
    if options.is_empty() && is_integral_claim(line) {
        if let Some(text) = indefinite_integrand(lhs) {
            if let Ok(integrand) = parse(&text) {
                let kind = antiderivative_kind(&integrand, claimed);
                options.extend(
                    antiderivative_texts(&integrand)
                        .into_iter()
                        .map(|t| (with_family(t, claimed), kind)),
                );
            }
        }
    }
    if options.is_empty() {
        options.extend(evaluated_rhs(line).into_iter().map(|t| (t, SlipKind::Evaluation)));
    }
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    for (cand, kind) in options {
        if cand == claimed || !clean_rhs(&cand) || !seen.insert(cand.clone()) {
            continue;
        }
        let corrected = splice_rhs(line, rhs_start, rhs_end, &cand);
        if corrected == line || !proves_claim(previous, &corrected) {
            continue;
        }
        let (wrong, right, sure, term_index) =
            choose_span(previous, line, &corrected, claimed, &cand, (rhs_start, rhs_end), kind);
        return Some(ExactFix { corrected, wrong, right, kind, term_index, sure });
    }
    None
}

/// Whether a derivative claim is in the plain polynomial lane, where
/// `locate_derivative` has already weighed every monomial change.
fn derivative_poly_applicable(line: &str) -> bool {
    let Some((_, body, claimed)) = derivative_body(line) else { return false };
    let (Ok(f), Ok(g)) = (parse(&body), parse(&claimed)) else { return false };
    diff(&f).is_some_and(|d| poly_of(&d).is_some()) && poly_of(&g).is_some()
}

/// `(a, b)` when the expression is `a*x + b` as a polynomial.
fn affine(e: &Expr) -> Option<(Rational, Rational)> {
    let p = poly_of(&simp(e))?;
    if degree(&p).is_some_and(|d| d > 1) {
        return None;
    }
    Some((coeff(&p, 1), coeff(&p, 0)))
}

fn over_int(r: Rational, d: i128) -> Option<Rational> {
    r.over(Rational::from_int(d))
}

/// A primitive of the integrand, built rule by rule; `None` where no
/// plain rule reaches. The checker still has the last word.
fn antideriv_expr(e: &Expr) -> Option<Expr> {
    let e = simp(e);
    if !has_x(&e) {
        if let Some(c) = e.constant() {
            return Some(mk_mul(num_expr(c), Expr::X));
        }
    }
    let x = Expr::X;
    match &e {
        Expr::Number(c) => Some(mk_mul(num_expr(*c), x)),
        Expr::X => Some(Expr::Div(Box::new(mk_pow(x.clone(), 2)), Box::new(num_expr(Rational::from_int(2))))),
        Expr::Pi => Some(mk_mul(Expr::Pi, x)),
        Expr::E => Some(mk_mul(Expr::E, x)),
        Expr::Neg(a) => antideriv_expr(a).map(|f| Expr::Neg(Box::new(f))),
        Expr::Add(a, b) => Some(mk_add(antideriv_expr(a)?, antideriv_expr(b)?)),
        Expr::Sub(a, b) => Some(mk_sub(antideriv_expr(a)?, antideriv_expr(b)?)),
        Expr::Mul(..) => {
            let mut flat: Vec<&Expr> = Vec::new();
            flatten_mul(&e, &mut flat);
            let mut coeff = Rational::ONE;
            let mut pulled = false;
            let mut rest: Vec<Expr> = Vec::new();
            for f in flat {
                if has_x(f) {
                    rest.push(f.clone());
                } else {
                    coeff = coeff.times(f.constant()?)?;
                    pulled = true;
                }
            }
            if !pulled {
                return None;
            }
            if rest.is_empty() {
                return Some(mk_mul(num_expr(coeff), x));
            }
            let joined = rest.into_iter().reduce(|a, b| Expr::Mul(Box::new(a), Box::new(b)))?;
            let inner = antideriv_expr(&joined)?;
            if coeff == Rational::ONE {
                Some(inner)
            } else {
                Some(simp_product(vec![num_expr(coeff), inner]))
            }
        }
        Expr::Div(a, b) => {
            if !has_x(b) {
                let c = b.constant()?;
                let f = antideriv_expr(a)?;
                return if c == Rational::ONE {
                    Some(f)
                } else {
                    Some(Expr::Div(Box::new(f), Box::new(num_expr(c))))
                };
            }
            if let (Some(num_p), Some((dc, dk))) = (poly_of(a), poly_of(b).and_then(|p| monomial(&p))) {
                let _ = dc;
                let mut acc: Option<Expr> = None;
                for d in 0..num_p.len() {
                    let c = coeff(&num_p, d);
                    if c.is_zero() {
                        continue;
                    }
                    let power = i32::try_from(d).ok()? - i32::try_from(dk).ok()?;
                    let term = if power == -1 {
                        mk_mul(num_expr(c), Expr::Log { base: Box::new(Expr::E), arg: Box::new(x.clone()) })
                    } else {
                        let cc = over_int(c, i128::from(power) + 1)?;
                        mk_mul(num_expr(cc), mk_pow(x.clone(), power + 1))
                    };
                    acc = Some(match acc {
                        None => term,
                        Some(prev) => mk_add(prev, term),
                    });
                }
                return acc.or(Some(num_expr(Rational::ZERO)));
            }
            if let Expr::Number(c) = **a {
                let (slope, _) = affine(b)?;
                if slope.is_zero() {
                    return None;
                }
                let cc = c.over(slope)?;
                return Some(mk_mul(num_expr(cc), Expr::Log { base: Box::new(Expr::E), arg: b.clone() }));
            }
            None
        }
        Expr::Pow(base, n) => {
            let (slope, _) = affine(base)?;
            if slope.is_zero() {
                return None;
            }
            if *n == -1 {
                let log = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
                return if slope == Rational::ONE {
                    Some(log)
                } else {
                    Some(Expr::Div(Box::new(log), Box::new(num_expr(slope))))
                };
            }
            let exp = n.checked_add(1)?;
            let denom = slope.times(Rational::from_int(i128::from(exp)))?;
            let power = mk_pow((**base).clone(), exp);
            if denom == Rational::ONE {
                Some(power)
            } else {
                Some(Expr::Div(Box::new(power), Box::new(num_expr(denom))))
            }
        }
        Expr::Sqrt(u) => {
            let (slope, _) = affine(u)?;
            if slope.is_zero() {
                return None;
            }
            let denom = slope.times(Rational::from_int(3))?;
            let cc = Rational::from_int(2).over(denom)?;
            Some(simp_product(vec![num_expr(cc), mk_pow(e.clone(), 3)]))
        }
        Expr::Sin(u) => {
            let (slope, _) = affine(u)?;
            let cos = Expr::Cos(u.clone());
            if slope == Rational::ONE {
                Some(Expr::Neg(Box::new(cos)))
            } else if slope.is_zero() {
                None
            } else {
                Some(Expr::Div(Box::new(Expr::Neg(Box::new(cos))), Box::new(num_expr(slope))))
            }
        }
        Expr::Cos(u) => {
            let (slope, _) = affine(u)?;
            if slope.is_zero() {
                None
            } else if slope == Rational::ONE {
                Some(Expr::Sin(u.clone()))
            } else {
                Some(Expr::Div(Box::new(Expr::Sin(u.clone())), Box::new(num_expr(slope))))
            }
        }
        Expr::Tan(u) => {
            let (slope, _) = affine(u)?;
            if slope.is_zero() {
                return None;
            }
            let log = Expr::Log { base: Box::new(Expr::E), arg: Box::new(Expr::Cos(u.clone())) };
            let neg = Expr::Neg(Box::new(log));
            if slope == Rational::ONE {
                Some(neg)
            } else {
                Some(Expr::Div(Box::new(neg), Box::new(num_expr(slope))))
            }
        }
        Expr::Exp(a, b) => {
            let (slope, _) = affine(b)?;
            if slope.is_zero() {
                return None;
            }
            if matches!(a.as_ref(), Expr::E) {
                let whole = e.clone();
                return if slope == Rational::ONE {
                    Some(whole)
                } else {
                    Some(Expr::Div(Box::new(whole), Box::new(num_expr(slope))))
                };
            }
            if has_x(a) {
                return None;
            }
            let log = Expr::Log { base: Box::new(Expr::E), arg: a.clone() };
            let denom = mk_mul((**a).clone(), log);
            let denom = if slope == Rational::ONE {
                denom
            } else {
                mk_mul(denom, num_expr(slope))
            };
            Some(Expr::Div(Box::new(e.clone()), Box::new(denom)))
        }
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) && matches!(arg.as_ref(), Expr::X) => {
            let log = Expr::Log { base: Box::new(Expr::E), arg: Box::new(x.clone()) };
            Some(mk_sub(mk_mul(x, log), Expr::X))
        }
        _ => None,
    }
}

/// Written primitives of the integrand: the integrated polynomial, or
/// the ruled primitive written plainly.
fn antiderivative_texts(integrand: &Expr) -> Vec<String> {
    let e = simp(integrand);
    if let Some(p) = poly_of(&e) {
        let mut out: Poly = Vec::new();
        for d in 0..p.len() {
            let c = coeff(&p, d);
            if c.is_zero() {
                continue;
            }
            let Some(v) = over_int(c, i128::try_from(d).unwrap_or(0) + 1) else { return Vec::new() };
            while out.len() <= d + 1 {
                out.push(Rational::ZERO);
            }
            out[d + 1] = v;
        }
        return vec![render_poly_nice(&out)];
    }
    match antideriv_expr(&e) {
        Some(f) => render_nice_variants(&f),
        None => Vec::new(),
    }
}

/// A polynomial written the way a person writes it: descending
/// powers, no unit coefficients, fractions over their variable part.
fn render_poly_nice(p: &Poly) -> String {
    if p.is_empty() {
        return "0".to_string();
    }
    let mut out = String::new();
    for d in (0..=degree(p).unwrap_or(0)).rev() {
        let c = coeff(p, d);
        if c.is_zero() {
            continue;
        }
        let abs = if c.numer() < 0 { c.negated().unwrap_or(Rational::ZERO) } else { c };
        let var = if d == 0 {
            String::new()
        } else if d == 1 {
            "x".to_string()
        } else {
            format!("x^{d}")
        };
        let body = if d == 0 {
            rat_text(abs)
        } else if abs == Rational::ONE {
            var
        } else if abs.denom() == 1 {
            format!("{}{var}", abs.numer())
        } else if abs.numer() == 1 {
            format!("{var}/{}", abs.denom())
        } else {
            format!("{}{var}/{}", abs.numer(), abs.denom())
        };
        if out.is_empty() {
            if c.numer() < 0 {
                out.push('-');
            }
            out.push_str(&body);
        } else if c.numer() < 0 {
            out.push_str(" - ");
            out.push_str(&body);
        } else {
            out.push_str(" + ");
            out.push_str(&body);
        }
    }
    if out.is_empty() { "0".to_string() } else { out }
}

/// A rational function in lowest plain terms: a common power of `x`
/// and a common integer content cancelled, no constant denominator.
fn render_rat(num: &Poly, den: &Poly) -> String {
    if num.is_empty() {
        return "0".to_string();
    }
    let trim_low = |p: &[Rational], k: usize| -> Poly {
        p.iter().skip(k).copied().collect()
    };
    let low = |p: &Poly| (0..p.len()).find(|&d| !coeff(p, d).is_zero()).unwrap_or(0);
    let k = low(num).min(low(den));
    if k > 0 {
        return render_rat(&trim_low(num, k), &trim_low(den, k));
    }
    if degree(den).is_none_or(|d| d == 0) {
        let c = coeff(den, 0);
        if c == Rational::ONE {
            return render_poly_nice(num);
        }
        if c == Rational::from_int(-1) {
            return render_poly_nice(&pscale(num, Rational::from_int(-1)).unwrap_or_else(|| num.clone()));
        }
        let scaled: Option<Poly> = num.iter().map(|v| v.over(c)).collect();
        return scaled.map(|p| render_poly_nice(&p)).unwrap_or_else(|| {
            format!("({})/({})", render_poly_nice(num), render_poly_nice(den))
        });
    }
    let (mut n, mut d) = (num.clone(), den.clone());
    let dtop = coeff(&d, degree(&d).unwrap_or(0));
    if dtop.numer() < 0 {
        if let (Some(nn), Some(dd)) = (pscale(&n, Rational::from_int(-1)), pscale(&d, Rational::from_int(-1))) {
            n = nn;
            d = dd;
        }
    }
    let mut lcm: i128 = 1;
    for v in n.iter().chain(d.iter()) {
        let g = gcd_i128(lcm, v.denom().abs());
        lcm = match lcm.checked_mul(v.denom().abs() / g.max(1)) {
            Some(v) => v,
            None => return format!("({})/({})", render_poly_nice(&n), render_poly_nice(&d)),
        };
        if lcm > 1_000_000 {
            return format!("({})/({})", render_poly_nice(&n), render_poly_nice(&d));
        }
    }
    let scale = |p: &Poly| -> Option<Poly> {
        p.iter().map(|v| v.times(Rational::from_int(lcm))).collect()
    };
    let (Some(mut n), Some(mut d)) = (scale(&n), scale(&d)) else {
        return format!("({})/({})", render_poly_nice(num), render_poly_nice(den));
    };
    let mut content: i128 = 0;
    for v in n.iter().chain(d.iter()) {
        content = gcd_i128(content, v.numer().abs());
    }
    if content > 1 {
        let div = |p: &Poly| -> Option<Poly> {
            p.iter().map(|v| v.over(Rational::from_int(content))).collect()
        };
        if let (Some(nn), Some(dd)) = (div(&n), div(&d)) {
            n = nn;
            d = dd;
        }
    }
    let (ns, ds) = (render_poly_nice(&n), render_poly_nice(&d));
    let nterms = n.iter().filter(|v| !v.is_zero()).count();
    let dterms = d.iter().filter(|v| !v.is_zero()).count();
    if dterms == 1 {
        if nterms > 1 {
            format!("({ns})/{ds}")
        } else {
            format!("{ns}/{ds}")
        }
    } else {
        format!("({ns})/({ds})")
    }
}

fn gcd_i128(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// The plainest written form of an exact expression: a polynomial
/// expands, a rational function reduces, anything else keeps its
/// factors with the coefficient first.
pub(crate) fn render_nice(e: &Expr) -> Option<String> {
    let s = simp(e);
    if let Some(p) = poly_of(&s) {
        return Some(render_poly_nice(&p));
    }
    if let Expr::Div(a, b) = &s {
        if let (Some(n), Some(d)) = (poly_of(a), poly_of(b)) {
            return Some(render_rat(&n, &d));
        }
    }
    Some(render_expr(&s))
}

fn render_nice_variants(e: &Expr) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    if let Some(s) = render_nice(e) {
        out.push(s);
    }
    let plain = render_expr(&simp(e));
    if !out.contains(&plain) {
        out.push(plain);
    }
    out
}

/// The same touched expression, said exactly: equal as polynomials,
/// or letter for letter once both are simplified and written plainly.
fn equiv_expr(a: &Expr, b: &Expr) -> bool {
    let (x, y) = (simp(a), simp(b));
    if let (Some(pa), Some(pb)) = (poly_of(&x), poly_of(&y)) {
        return pa == pb;
    }
    render_nice(&x).is_some_and(|r| Some(r) == render_nice(&y))
}

fn flatten_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Mul(a, b) => {
            flatten_mul(a, out);
            flatten_mul(b, out);
        }
        other => out.push(other),
    }
}

/// The outer derivative of a composed function, without the inner
/// factor the chain rule must still multiply by.
fn chain_outer(body: &Expr) -> Option<Expr> {
    let (one, two) = (num_expr(Rational::ONE), num_expr(Rational::from_int(2)));
    match body {
        Expr::Sin(u) => Some(Expr::Cos(u.clone())),
        Expr::Cos(u) => Some(Expr::Neg(Box::new(Expr::Sin(u.clone())))),
        Expr::Tan(u) => Some(Expr::Pow(Box::new(Expr::Sec(u.clone())), 2)),
        Expr::Sec(u) => Some(Expr::Mul(Box::new(Expr::Sec(u.clone())), Box::new(Expr::Tan(u.clone())))),
        Expr::Csc(u) => {
            Some(Expr::Neg(Box::new(Expr::Mul(Box::new(Expr::Csc(u.clone())), Box::new(Expr::Cot(u.clone()))))))
        }
        Expr::Cot(u) => Some(Expr::Neg(Box::new(Expr::Pow(Box::new(Expr::Csc(u.clone())), 2)))),
        Expr::Exp(a, b) if matches!(a.as_ref(), Expr::E) => Some(Expr::Exp(a.clone(), b.clone())),
        Expr::Exp(a, b) if !has_x(a) => {
            let log = Expr::Log { base: Box::new(Expr::E), arg: a.clone() };
            Some(Expr::Mul(Box::new(Expr::Exp(a.clone(), b.clone())), Box::new(log)))
        }
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            Some(Expr::Div(Box::new(one), arg.clone()))
        }
        Expr::Log { base, arg } if !has_x(base) => {
            let log = Expr::Log { base: Box::new(Expr::E), arg: base.clone() };
            Some(Expr::Div(Box::new(one), Box::new(mk_mul((**arg).clone(), log))))
        }
        Expr::Sqrt(u) => Some(Expr::Div(
            Box::new(one),
            Box::new(mk_mul(two, Expr::Sqrt(u.clone()))),
        )),
        Expr::Pow(base, n) if !matches!(base.as_ref(), Expr::X) && *n != 0 => {
            Some(mk_mul(num_expr(Rational::from_int(i128::from(*n))), mk_pow((**base).clone(), n - 1)))
        }
        _ => None,
    }
}

fn chain_inner(body: &Expr) -> Option<&Expr> {
    match body {
        Expr::Sin(u) | Expr::Cos(u) | Expr::Tan(u) | Expr::Sec(u) | Expr::Csc(u) | Expr::Cot(u)
        | Expr::Sqrt(u) => Some(u),
        Expr::Exp(_, b) => Some(b),
        Expr::Log { arg, .. } => Some(arg),
        Expr::Pow(base, _) => Some(base),
        _ => None,
    }
}

/// Fold numbers, carry coefficients first, combine like terms, and
/// drop units: same value in plainer dress, for rendering only.
pub(crate) fn simp(e: &Expr) -> Expr {
    match e {
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => e.clone(),
        Expr::Neg(a) => match simp(a) {
            Expr::Number(r) => num_expr(r.negated().unwrap_or(Rational::ZERO)),
            Expr::Neg(inner) => *inner,
            other => Expr::Neg(Box::new(other)),
        },
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let neg_b = matches!(e, Expr::Sub(..));
            let mut terms: Vec<(bool, Expr)> = Vec::new();
            fn collect(expr: Expr, neg: bool, terms: &mut Vec<(bool, Expr)>) {
                match expr {
                    Expr::Add(a, b) => {
                        collect(*a, neg, terms);
                        collect(*b, neg, terms);
                    }
                    Expr::Sub(a, b) => {
                        collect(*a, neg, terms);
                        collect(*b, !neg, terms);
                    }
                    Expr::Neg(a) => collect(*a, !neg, terms),
                    other => terms.push((neg, other)),
                }
            }
            collect(simp(a), false, &mut terms);
            collect(simp(b), neg_b, &mut terms);
            let mut combined: Vec<(Expr, Rational)> = Vec::new();
            let mut overflow = false;
            for (neg, t) in terms {
                let (coeff, key) = strip_coeff(&t);
                let add = if neg { coeff.negated().unwrap_or(Rational::ZERO) } else { coeff };
                match combined.iter_mut().find(|(k, _)| *k == key) {
                    Some((_, total)) => match total.plus(add) {
                        Some(v) => *total = v,
                        None => overflow = true,
                    },
                    None => combined.push((key, add)),
                }
            }
            if overflow {
                return e.clone();
            }
            let made: Vec<Expr> = combined
                .into_iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|(key, c)| {
                    if c == Rational::ONE {
                        key
                    } else if matches!(key, Expr::Number(_)) {
                        num_expr(c)
                    } else {
                        simp_product(vec![num_expr(c), key])
                    }
                })
                .collect();
            match made.split_first() {
                None => num_expr(Rational::ZERO),
                Some((first, rest)) => {
                    let mut acc = first.clone();
                    for t in rest {
                        let (neg, body) = match t {
                            Expr::Neg(inner) => (true, (**inner).clone()),
                            Expr::Number(r) if r.numer() < 0 => {
                                (true, num_expr(r.negated().unwrap_or(Rational::ZERO)))
                            }
                            Expr::Mul(a, b) if matches!(a.as_ref(), Expr::Number(r) if r.numer() < 0) => {
                                let r = match a.as_ref() {
                                    Expr::Number(r) => *r,
                                    _ => Rational::ONE,
                                };
                                (true, simp_product(vec![num_expr(r.negated().unwrap_or(Rational::ZERO)), (**b).clone()]))
                            }
                            other => (false, other.clone()),
                        };
                        acc = if neg {
                            Expr::Sub(Box::new(acc), Box::new(body))
                        } else {
                            Expr::Add(Box::new(acc), Box::new(body))
                        };
                    }
                    acc
                }
            }
        }
        Expr::Mul(a, b) => simp_product(vec![simp(a), simp(b)]),
        Expr::Div(a, b) => {
            let (x, y) = (simp(a), simp(b));
            match (&x, &y) {
                (Expr::Number(p), Expr::Number(q)) => match p.over(*q) {
                    Some(v) => num_expr(v),
                    None => Expr::Div(Box::new(x), Box::new(y)),
                },
                (Expr::Number(p), _) if p.is_zero() => num_expr(Rational::ZERO),
                _ if matches!(&y, Expr::Number(r) if *r == Rational::ONE) => x,
                _ => Expr::Div(Box::new(x), Box::new(y)),
            }
        }
        Expr::Pow(base, n) => {
            let b = simp(base);
            if *n == 0 {
                num_expr(Rational::ONE)
            } else if *n == 1 {
                b
            } else if let Expr::Number(r) = b {
                match r.pow(*n) {
                    Some(v) => num_expr(v),
                    None => Expr::Pow(Box::new(Expr::Number(r)), *n),
                }
            } else if let Expr::Pow(inner, m) = b {
                match m.checked_mul(*n) {
                    Some(k) if k != 0 => simp(&Expr::Pow(inner, k)),
                    _ => Expr::Pow(Box::new(Expr::Pow(inner, m)), *n),
                }
            } else {
                Expr::Pow(Box::new(b), *n)
            }
        }
        Expr::Sqrt(a) => {
            let inner = simp(a);
            match &inner {
                Expr::Number(r) => match exact_sqrt_rat(*r) {
                    Some(v) => num_expr(v),
                    None => Expr::Sqrt(Box::new(inner)),
                },
                _ => Expr::Sqrt(Box::new(inner)),
            }
        }
        Expr::Exp(a, b) => Expr::Exp(Box::new(simp(a)), Box::new(simp(b))),
        Expr::Log { base, arg } => {
            Expr::Log { base: Box::new(simp(base)), arg: Box::new(simp(arg)) }
        }
        Expr::Sin(a) => Expr::Sin(Box::new(simp(a))),
        Expr::Cos(a) => Expr::Cos(Box::new(simp(a))),
        Expr::Tan(a) => Expr::Tan(Box::new(simp(a))),
        Expr::Sec(a) => Expr::Sec(Box::new(simp(a))),
        Expr::Csc(a) => Expr::Csc(Box::new(simp(a))),
        Expr::Cot(a) => Expr::Cot(Box::new(simp(a))),
        Expr::Asin(a) => Expr::Asin(Box::new(simp(a))),
        Expr::Acos(a) => Expr::Acos(Box::new(simp(a))),
        Expr::Atan(a) => Expr::Atan(Box::new(simp(a))),
        Expr::Angle(a, unit) => Expr::Angle(Box::new(simp(a)), *unit),
        Expr::Abs(a) => Expr::Abs(Box::new(simp(a))),
    }
}

/// The exact square root of a rational, when both parts are squares.
fn exact_sqrt_rat(r: Rational) -> Option<Rational> {
    fn isqrt(n: i128) -> Option<i128> {
        if n < 0 {
            return None;
        }
        let mut x = n;
        let mut y = (n + 1) / 2;
        while y < x {
            x = y;
            y = (x + n / x.max(1)) / 2;
        }
        (x.checked_mul(x) == Some(n)).then_some(x)
    }
    Rational::new(isqrt(r.numer())?, isqrt(r.denom())?)
}

/// A product of already-simplified factors with its numeric coefficient
/// carried first, like powers combined, and a lone `-1` written as a
/// negation. Unchanged in value.
fn simp_product(factors: Vec<Expr>) -> Expr {
    let mut flat: Vec<Expr> = Vec::new();
    fn push(e: Expr, flat: &mut Vec<Expr>) {
        match e {
            Expr::Mul(a, b) => {
                push(*a, flat);
                push(*b, flat);
            }
            other => flat.push(other),
        }
    }
    for f in factors {
        push(f, &mut flat);
    }
    let mut coeff = Rational::ONE;
    let mut rest: Vec<Expr> = Vec::new();
    for f in flat {
        match f {
            Expr::Number(r) => match coeff.times(r) {
                Some(v) => coeff = v,
                None => rest.push(num_expr(r)),
            },
            other => rest.push(other),
        }
    }
    if coeff.is_zero() {
        return num_expr(Rational::ZERO);
    }
    let mut powers: Vec<(Expr, i32)> = Vec::new();
    for f in rest {
        let (base, n) = match f {
            Expr::Pow(b, n) => (*b, n),
            other => (other, 1),
        };
        match powers.iter_mut().find(|(b, _)| *b == base) {
            Some((_, e)) => *e += n,
            None => powers.push((base, n)),
        }
    }
    let body: Vec<Expr> = powers
        .into_iter()
        .filter(|(_, n)| *n != 0)
        .map(|(b, n)| if n == 1 { b } else { Expr::Pow(Box::new(b), n) })
        .collect();
    let join = |parts: Vec<Expr>| parts.into_iter().reduce(|a, b| Expr::Mul(Box::new(a), Box::new(b)));
    match (body.is_empty(), coeff == Rational::ONE, coeff == Rational::from_int(-1)) {
        (true, _, _) => num_expr(coeff),
        (false, true, _) => join(body).expect("a part"),
        (false, _, true) => Expr::Neg(Box::new(join(body).expect("a part"))),
        (false, _, _) => {
            let mut parts = vec![num_expr(coeff)];
            parts.extend(body);
            join(parts).expect("a part")
        }
    }
}

/// Split a simplified term into its numeric coefficient and the rest.
fn strip_coeff(e: &Expr) -> (Rational, Expr) {
    match e {
        Expr::Number(r) => (*r, num_expr(Rational::ONE)),
        Expr::Neg(a) => {
            let (c, k) = strip_coeff(a);
            (c.negated().unwrap_or(Rational::ZERO), k)
        }
        Expr::Mul(..) => {
            let mut flat: Vec<&Expr> = Vec::new();
            fn push<'a>(e: &'a Expr, flat: &mut Vec<&'a Expr>) {
                match e {
                    Expr::Mul(a, b) => {
                        push(a, flat);
                        push(b, flat);
                    }
                    other => flat.push(other),
                }
            }
            push(e, &mut flat);
            let mut coeff = Rational::ONE;
            let mut rest: Vec<Expr> = Vec::new();
            for f in flat {
                match f {
                    Expr::Number(r) => {
                        if let Some(v) = coeff.times(*r) {
                            coeff = v;
                        } else {
                            rest.push(f.clone());
                        }
                    }
                    other => rest.push(other.clone()),
                }
            }
            let key = rest
                .into_iter()
                .reduce(|a, b| Expr::Mul(Box::new(a), Box::new(b)))
                .unwrap_or_else(|| num_expr(Rational::ONE));
            (coeff, key)
        }
        other => (Rational::ONE, other.clone()),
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
/// The located slip of an exact-fix claim, but only when the claim
/// stands on its own: no previous line, or the app's derivative
/// convention of passing the line itself. Against a real previous
/// line the tap opens at the answer instead, as before.
fn exact_located(previous: &str, line: &str) -> Option<Located> {
    let p = previous.trim();
    if !p.is_empty() && p != line.trim() {
        return None;
    }
    let loc = exact_fix(previous, line).map(|f| f.located())?;
    // The self-passed derivative claim opens with a hint only for a
    // named rule slip (chain, product, quotient). A generic rule or
    // value slip opens at the checker witness, as before.
    if p == line.trim() && !matches!(loc.kind, SlipKind::ChainRule | SlipKind::ProductRule | SlipKind::QuotientRule) {
        return None;
    }
    Some(loc)
}

pub fn locate(previous: &str, line: &str) -> Option<Located> {
    if previous.len() > MAX_BYTES || line.len() > MAX_BYTES {
        return None;
    }
    if is_derivative(line) || is_derivative(previous) {
        if let Some(r) = locate_derivative(previous, line) {
            return Some(r);
        }
        if derivative_poly_applicable(line) {
            return None;
        }
        return exact_located(previous, line);
    }
    if proven(previous, line) {
        return None;
    }
    if let Some(r) = locate_poly(previous, line) {
        return Some(r);
    }
    if let Some(r) = locate_general(previous, line) {
        return Some(r);
    }
    exact_located(previous, line)
}

/// A rational function as two polynomials, for steps whose sides
/// are not plain polynomials.
#[derive(Clone, PartialEq)]
struct RatFn {
    num: Poly,
    den: Poly,
}

fn trim_poly(mut p: Poly) -> Poly {
    while p.last().is_some_and(|v| v.is_zero()) {
        p.pop();
    }
    p
}

fn pmul(a: &Poly, b: &Poly) -> Option<Poly> {
    if a.len() + b.len() > 20 {
        return None;
    }
    let mut out = vec![Rational::ZERO; a.len() + b.len()];
    for i in 0..a.len() {
        for j in 0..b.len() {
            if coeff(a, i).is_zero() || coeff(b, j).is_zero() {
                continue;
            }
            out[i + j] = out[i + j].plus(coeff(a, i).times(coeff(b, j))?)?;
        }
    }
    Some(trim_poly(out))
}

fn pow_poly(p: &Poly, k: u32) -> Option<Poly> {
    if k > 12 {
        return None;
    }
    let mut acc: Poly = vec![Rational::ONE];
    for _ in 0..k {
        acc = pmul(&acc, p)?;
    }
    Some(acc)
}

fn rfn(num: Poly, den: Poly) -> Option<RatFn> {
    let (num, den) = (trim_poly(num), trim_poly(den));
    if den.is_empty() || num.len() > 12 || den.len() > 12 {
        return None;
    }
    Some(RatFn { num, den })
}

fn rat_of(e: &Expr) -> Option<RatFn> {
    match e {
        Expr::Number(r) => rfn(vec![*r], vec![Rational::ONE]),
        Expr::X => rfn(vec![Rational::ZERO, Rational::ONE], vec![Rational::ONE]),
        Expr::Neg(a) => rat_of(a).and_then(|r| rfn(pscale(&r.num, Rational::from_int(-1))?, r.den)),
        Expr::Add(a, b) => {
            let (x, y) = (rat_of(a)?, rat_of(b)?);
            rfn(
                padd(&pmul(&x.num, &y.den)?, &pmul(&y.num, &x.den)?)?,
                pmul(&x.den, &y.den)?,
            )
        }
        Expr::Sub(a, b) => {
            let (x, y) = (rat_of(a)?, rat_of(b)?);
            rfn(
                psub(&pmul(&x.num, &y.den)?, &pmul(&y.num, &x.den)?)?,
                pmul(&x.den, &y.den)?,
            )
        }
        Expr::Mul(a, b) => {
            let (x, y) = (rat_of(a)?, rat_of(b)?);
            rfn(pmul(&x.num, &y.num)?, pmul(&x.den, &y.den)?)
        }
        Expr::Div(a, b) => {
            let (x, y) = (rat_of(a)?, rat_of(b)?);
            rfn(pmul(&x.num, &y.den)?, pmul(&x.den, &y.num)?)
        }
        Expr::Pow(base, n) => {
            let r = rat_of(base)?;
            let k = n.unsigned_abs();
            if *n >= 0 {
                rfn(pow_poly(&r.num, k)?, pow_poly(&r.den, k)?)
            } else {
                rfn(pow_poly(&r.den, k)?, pow_poly(&r.num, k)?)
            }
        }
        _ => None,
    }
}

fn rat_add(a: &RatFn, b: &RatFn) -> Option<RatFn> {
    rfn(padd(&pmul(&a.num, &b.den)?, &pmul(&b.num, &a.den)?)?, pmul(&a.den, &b.den)?)
}

fn rat_sub(a: &RatFn, b: &RatFn) -> Option<RatFn> {
    rfn(psub(&pmul(&a.num, &b.den)?, &pmul(&b.num, &a.den)?)?, pmul(&a.den, &b.den)?)
}

fn rat_eq(a: &RatFn, b: &RatFn) -> bool {
    matches!((pmul(&a.num, &b.den), pmul(&b.num, &a.den)), (Some(x), Some(y)) if x == y)
}

/// The one top-level relation of a line and its span: `=`, a
/// comparison, or `≠`, outside any braces. An arrow is none of these.
fn split_rel(s: &str) -> Option<((usize, usize), &'static str)> {
    if s.contains(" or ") {
        return None;
    }
    let v: Vec<(usize, char)> = s.char_indices().collect();
    let mut depth = 0i32;
    let mut found: Option<((usize, usize), &'static str)> = None;
    for (idx, &(i, c)) in v.iter().enumerate() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '<' | '>' if depth == 0 => {
                let prev = (idx > 0).then(|| v[idx - 1].1);
                if !(c == '>' && prev == Some('-')) {
                    let two = v.get(idx + 1).map(|&(_, n)| n) == Some('=');
                    let rel: &'static str = match (c, two) {
                        ('<', true) => "<=",
                        ('<', false) => "<",
                        (_, true) => ">=",
                        _ => ">",
                    };
                    let span = if two { (i, i + 2) } else { (i, i + 1) };
                    if found.is_some() {
                        return None;
                    }
                    found = Some((span, rel));
                }
            }
            '=' if depth == 0 => {
                let prev = (idx > 0).then(|| v[idx - 1].1);
                let next = v.get(idx + 1).map(|&(_, n)| n);
                if !matches!(prev, Some('<' | '>' | '!' | '=')) && next != Some('=') {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(((i, i + 1), "="));
                }
            }
            '≠' if depth == 0 => {
                if found.is_some() {
                    return None;
                }
                found = Some(((i, i + c.len_utf8()), "≠"));
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    found
}

/// The slip in a rational-function or inequality step: the same
/// single-change weighing as `locate_poly`, on the numerators of
/// the side differences, with the checker proving each candidate.
fn locate_general(previous: &str, line: &str) -> Option<Located> {
    let (peq, prel) = split_rel(previous)?;
    let (eq, rel) = split_rel(line)?;
    if prel != rel {
        return None;
    }
    let side_rat = |s: &str, span: (usize, usize), side: Side| -> Option<RatFn> {
        rat_of(&parse(side_text(s, span, side)).ok()?)
    };
    let pl = side_rat(previous, peq, Side::Left)?;
    let pr = side_rat(previous, peq, Side::Right)?;
    let cl = side_rat(line, eq, Side::Left)?;
    let cr = side_rat(line, eq, Side::Right)?;
    let p = rat_sub(&pl, &pr)?.num;
    let c = rat_sub(&cl, &cr)?.num;
    let left_kept = rat_eq(&pl, &cl);
    let right_kept = rat_eq(&pr, &cr);
    let one_kept = left_kept ^ right_kept;
    let lost = rel == "=" && degree(&p) == Some(2) && degree(&c).is_none_or(|d| d < 2);
    let mut cands: Vec<Cand> = Vec::new();
    for side in [Side::Left, Side::Right] {
        if one_kept && ((side == Side::Left) == left_kept) {
            continue;
        }
        let text = side_text(line, eq, side);
        let pieces = terms_of(text);
        if pieces.is_empty() || pieces.len() > MAX_TERMS {
            continue;
        }
        let span0 = side_span(line, eq, side).0;
        let base = span0 + (line[span0..].len() - line[span0..].trim_start().len());
        let same_prev = if side == Side::Left { &pl } else { &pr };
        let same_cur = if side == Side::Left { &cl } else { &cr };
        let other_prev = if side == Side::Left { &pr } else { &pl };
        let other_cur = if side == Side::Left { &cr } else { &cl };
        for (i, piece) in pieces.iter().enumerate() {
            let start = base + piece.start;
            let end = base + piece.end;
            let Ok(p_expr) = parse(text[piece.start..piece.end].trim()) else { continue };
            let Some(pt) = rat_of(&p_expr) else { continue };
            if trim_poly(pt.den.clone()) == vec![Rational::ONE] && !p.is_empty() {
                if let Some((coef, e)) = monomial(&pt.num) {
                    for f in 0..=3usize {
                        let Some((_, u)) = solve_monomial(&p, &c, side.dir(), coef, e, f) else {
                            continue;
                        };
                        if f == e && u == coef {
                            continue;
                        }
                        let mut pu: Poly = vec![Rational::ZERO; f + 1];
                        pu[f] = u;
                        let fixed = rebuild(line, eq, side, i, false, &signed_term(&pu, i));
                        if !proven(previous, &fixed) {
                            continue;
                        }
                        let kind = if lost && pieces.len() == 1 {
                            SlipKind::LostSolution
                        } else if f == e && u == coef.negated().unwrap_or(Rational::ZERO) {
                            SlipKind::Sign
                        } else if f != e {
                            SlipKind::Exponent
                        } else {
                            SlipKind::Arithmetic
                        };
                        cands.push(Cand {
                            side,
                            index: i,
                            kind,
                            rank: (
                                u8::from(f != e),
                                u8::from(pu.is_empty()),
                                u8::from(kind != SlipKind::Sign),
                                u8::from(f != 0),
                                u8::from(side == Side::Left),
                                u8::from(f != e),
                            ),
                            start,
                            end,
                            fixed,
                        });
                    }
                }
            }
            let mut expects: Vec<(RatFn, bool)> = Vec::new();
            if rat_eq(other_prev, other_cur) {
                expects.push((same_prev.clone(), false));
            }
            if factored(&p_expr) {
                if let (Some(delta), Some(whole)) =
                    (rat_sub(other_cur, other_prev), rat_add(same_prev, &rat_sub(other_cur, other_prev)?))
                {
                    let _ = delta;
                    expects.push((whole, true));
                }
            }
            for (expect, by_delta) in expects {
                let (Some(_), Some(pu)) = (rat_sub(&expect, same_cur), rat_sub(&expect, same_cur).and_then(|r| rat_add(&pt, &r))) else {
                    continue;
                };
                if rat_eq(&pu, &pt) {
                    continue;
                }
                let body = render_rat(&pu.num, &pu.den);
                let repl = if i == 0 {
                    body.clone()
                } else if let Some(rest) = body.strip_prefix('-') {
                    format!(" - {rest}")
                } else {
                    format!(" + {body}")
                };
                let fixed = rebuild(line, eq, side, i, false, &repl);
                if !proven(previous, &fixed) {
                    continue;
                }
                let negated = rat_add(&pt, &pu).is_some_and(|r| r.num.is_empty());
                let kind = if negated { SlipKind::Sign } else { SlipKind::Arithmetic };
                cands.push(Cand {
                    side,
                    index: i,
                    kind,
                    rank: (u8::from(by_delta), u8::from(pu.num.is_empty()), u8::from(kind != SlipKind::Sign), 1, u8::from(side == Side::Left), 0),
                    start,
                    end,
                    fixed,
                });
            }
        }
    }
    best_unique(cands)
}

fn locate_poly(previous: &str, line: &str) -> Option<Located> {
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
                        SlipKind::Factoring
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
pub(crate) fn expand_side(side: &str) -> Option<String> {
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

pub(crate) fn gcd128(mut a: i128, mut b: i128) -> i128 {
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
pub(crate) fn quad_roots(p: &Poly) -> Option<(Rational, Rational)> {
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

    /// A proved-wrong claim with no previous line still gets its exact
    /// correction: built from the true derivative, antiderivative or
    /// value, kept off the question side, re-proved, and typeset.
    fn exact_of(line: &str, want: &str) -> Correction {
        let c = correction("", line).unwrap_or_else(|| panic!("{line}"));
        assert_eq!(c.line, want, "{line}");
        assert!(c.sure, "{line} -> {want}");
        let q = line.find('=').unwrap();
        assert_eq!(&c.line[..q], &line[..q], "the question moved: {line}");
        assert!(!c.line[q + 1..].trim_start().starts_with('+'), "leading plus: {want}");
        assert_eq!(check_step("", &c.line), Step::Right, "{line} -> {want}");
        assert!(
            crate::mathtext::layout(&c.line, &crate::draw::Text::default()).is_some(),
            "does not typeset: {want}"
        );
        c
    }

    #[test]
    fn exact_derivative_corrections() {
        let c = exact_of("d/dx (e^(2x)) = e^(2x)", "d/dx (e^(2x)) = 2e^(2x)");
        assert_eq!(&"d/dx (e^(2x)) = e^(2x)"[c.wrong.clone()], "e^(2x)");
        exact_of("d/dx (sin(2x)) = cos(2x)", "d/dx (sin(2x)) = 2cos(2x)");
        exact_of(
            "d/dx (x^2 sin(x)) = 2x cos(x)",
            "d/dx (x^2 sin(x)) = 2x*sin(x) + x^2*cos(x)",
        );
        exact_of("d/dx ((x+1)/x) = 1/x", "d/dx ((x+1)/x) = -1/x^2");
    }

    #[test]
    fn exact_integral_corrections() {
        let c = exact_of("int x dx = x^2 + C", "int x dx = x^2/2 + C");
        assert_eq!(&c.line[c.right.clone()], "x^2/2");
        exact_of("int x^2 dx = 2x + C", "int x^2 dx = x^3/3 + C");
        // Only the denominator is wrong here, so only it is pointed at.
        let c = exact_of("int x^2 dx = x^3/2 + C", "int x^2 dx = x^3/3 + C");
        assert_eq!(&"int x^2 dx = x^3/2 + C"[c.wrong.clone()], "2");
    }

    #[test]
    fn evaluated_corrections_come_from_the_checker() {
        for (line, want) in [
            ("int_0^1 x^2 dx = 5/7", "int_0^1 x^2 dx = 1/3"),
            ("lim_{x->2} x^2 = 11", "lim_{x->2} x^2 = 4"),
            ("sum_{n=1}^10 n = 3", "sum_{n=1}^10 n = 55"),
            ("sin(pi/6) = sqrt(3)/2", "sin(pi/6) = 1/2"),
            ("lim_{x->0} sin(x)/x = 0", "lim_{x->0} sin(x)/x = 1"),
        ] {
            exact_of(line, want);
        }
    }

    #[test]
    fn rule_slips_are_named_without_giving_the_answer() {
        for (line, kind, word) in [
            ("d/dx (e^(2x)) = e^(2x)", SlipKind::ChainRule, "chain rule"),
            ("d/dx (x^2 sin(x)) = 2x cos(x)", SlipKind::ProductRule, "product rule"),
            ("d/dx ((x+1)/x) = 1/x", SlipKind::QuotientRule, "quotient rule"),
            ("int x^2 dx = 2x + C", SlipKind::AntiderivativeRule, "antiderivative rule"),
        ] {
            let loc = locate("", line).unwrap_or_else(|| panic!("{line}"));
            assert_eq!(loc.kind, kind, "{line}");
            let hint = located_hint(&loc);
            assert!(hint.contains(word), "{line}: {hint}");
            assert!(!hint.chars().any(|ch| ch.is_ascii_digit()), "answer values leak: {hint}");
        }
    }

    #[test]
    fn listed_steps_get_tight_sure_spans() {
        let of = |previous: &str, line: &str, wrong: &str, right: &str| {
            let c = correction(previous, line).unwrap_or_else(|| panic!("{previous} -> {line}"));
            assert!(c.sure, "{previous} -> {line}: {c:?}");
            assert_eq!(&line[c.wrong.clone()], wrong, "{previous} -> {line}");
            assert_eq!(&c.line[c.right.clone()], right, "{previous} -> {line}");
            assert_eq!(check_step(previous, &c.line), Step::Right, "{previous} -> {line}");
        };
        of("sqrt(x+1)=3", "x+1=6", "6", "9");
        of("x/(x+1)=2", "x=2x+1", "+1", " + 2");
        of("2x>6", "x>4", "4", "3");
        of("y=(2x+4)/2", "y=(2x+5)/2", "5", "4");
        of("y=(x+1)^2", "y=x^2+2x+2", "2", "1");
    }

    #[test]
    fn a_tie_stays_unsure() {
        // Two different single changes repair this step equally well, so
        // neither may be pointed at for certain.
        assert_ne!(correction("2x=3+4", "2x=5+4").map(|c| c.sure), Some(true));
    }

    #[test]
    fn a_correction_says_something_the_line_above_did_not() {
        for (above, line, want) in [
            ("x^2=9", "x=3", "x=3 or x = -3"),
            ("x^2-5x+6=0", "(x-2)(x+3)=0", "(x - 2)(x - 3)=0"),
            ("x^2+6x=7", "(x+3)^2=7", "(x+3)^2=16"),
            ("2x+6=14", "2x=14", "2x=8"),
            ("3x+1=2x+5", "5x=4", "x=4"),
            ("2(x+3)=10", "2x+3=10", "2x + 6=10"),
            ("-x=4", "x=4", "x=-4"),
        ] {
            let c = correction(above, line).unwrap_or_else(|| panic!("{above} -> {line}"));
            assert_eq!(c.line, want);
            assert_eq!(check_step(above, &c.line), Step::Right, "{above} -> {want}");
        }
        // A sign could have been lost on either side.
        assert!(!correction("5-2x=1", "2x=-4").unwrap().sure);
    }

    #[test]
    fn a_whole_page_settles_what_one_line_cannot() {
        for (page, want) in [
            (&["int_0^1 x^2 dx", "= [x^3/2]_0^1"][..], "= [x^3/3]_0^1"),
            (&["int_0^1 x^2 dx", "= [x^3/3]_0^1", "= 1/2"], "= 1/3"),
            (&["lim_{x->2} (x^2-4)/(x-2)", "= lim_{x->2} (x+2)", "= 5"], "= 4"),
            (&["d/dx x^2", "= 2"], "= 2x"),
            (&["f(x) = x^2 + 3x", "2+2=4", "f'(x) = 2x"], "f'(x) = 2x + 3"),
            (&["f(x) = x^3", "f'(x) = 3x^2", "f''(x) = 6"], "f''(x) = 6x"),
            (&["h(t) = t^2 + 1", "h'(t) = 2t + 1"], "h'(t) = 2t"),
            (&["f(x) = sin(3x)", "f'(x) = cos(3x)"], "f'(x) = 3cos(3x)"),
        ] {
            let l = page.len() - 1;
            let c = page_correction(page, l, page[l - 1]).unwrap_or_else(|| panic!("{page:?}"));
            assert_eq!(c.line, want, "{page:?}");
            assert_eq!(page[l][..c.wrong.start], c.line[..c.right.start], "{page:?}");
            assert_eq!(page[l][c.wrong.end..], c.line[c.right.end..], "{page:?}");
        }
    }
}
