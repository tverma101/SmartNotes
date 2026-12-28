//! Equations with one square root in them, one move to a line:
//! `sqrt(x + 1) = x - 1`, `(x - 3)/(2sqrt(x)) + sqrt(x) = 0`.
//!
//! The root is cleared from below, got alone, and squared. What squaring
//! lets in is tried in the equation as it was written and thrown out again.

use super::limit::render_poly_of;
use super::{Step, MAY_ADD};
use crate::insight::{gcd128, norm, rat_text, side_text, split_eq, Side};
use crate::math::{check_step, one_root, parse, Expr, Polynomial, Rational, Step as Verdict, StepError};

/// `plain + times * sqrt(u)`.
#[derive(Clone)]
struct Part {
    plain: Polynomial,
    times: Polynomial,
}

impl Part {
    fn text(&self, under: &str) -> String {
        let root = format!("sqrt({under})");
        if self.times.is_zero() {
            return render_poly_of(&self.plain);
        }
        let times = match self.times.is_constant().then(|| rat_text(self.times.coeff(0))) {
            Some(one) if one == "1" => root,
            Some(one) if one == "-1" => format!("-{root}"),
            Some(number) if number.contains('/') => format!("({number}){root}"),
            Some(number) => format!("{number}{root}"),
            None if terms(&self.times) == 1 => format!("{} {root}", render_poly_of(&self.times)),
            None => format!("({}){root}", render_poly_of(&self.times)),
        };
        if self.plain.is_zero() {
            return times;
        }
        let lead = self.plain.coeff(self.plain.degree().unwrap_or(0)).numer();
        match times.strip_prefix('-') {
            None if lead < 0 && terms(&self.plain) == 1 => {
                format!("{times} - {}", render_poly_of(&self.plain).trim_start_matches('-'))
            }
            Some(times) => format!("{} - {times}", render_poly_of(&self.plain)),
            None => format!("{} + {times}", render_poly_of(&self.plain)),
        }
    }
}

fn pieces(line: &str) -> Vec<String> {
    line.split(" or ").map(str::to_string).collect()
}

/// What the line's square root is over, as it is written there.
fn inside(line: &str) -> Option<String> {
    let from = line.find("sqrt(")? + 5;
    let mut depth = 1;
    let to = line[from..].char_indices().find(|(_, c)| {
        depth += i32::from(*c == '(') - i32::from(*c == ')');
        depth == 0
    })?;
    Some(line[from..from + to.0].to_string())
}

/// Whether the line is already `x = ` a number.
fn answered(line: &str) -> bool {
    line.strip_prefix("x = ").is_some_and(|value| !value.contains('x'))
}

fn terms(p: &Polynomial) -> usize {
    (0..=p.degree().unwrap_or(0)).filter(|d| !p.coeff(*d).is_zero()).count()
}

/// The steps of an equation in `x`.
pub(super) fn plan(line: &str) -> Option<Vec<Step>> {
    if !line.contains("sqrt") {
        return None;
    }
    let eq = split_eq(line)?;
    let side = |side| parse(side_text(line, eq, side)).ok();
    let (left, right) = (side(Side::Left)?, side(Side::Right)?);
    let (_, _, _, u) = one_root(&Expr::Sub(Box::new(left.clone()), Box::new(right.clone())))?;
    u.degree().filter(|d| *d > 0)?;
    let under = inside(line).unwrap_or_else(|| render_poly_of(&u));
    let read = |e: &Expr| one_root(e).map(|(a, b, d, _)| (a, b, d));
    let (l, r) = (read(&left)?, read(&right)?);

    let mut steps = Vec::new();
    let mut written = line.to_string();
    // What stands below the line, over both sides.
    let shared = l.2.gcd_poly(&r.2).ok()?;
    let below = l.2.mul(&r.2.div_exact(&shared).ok()?).ok()?;
    let over = |p: &(Polynomial, Polynomial, Polynomial), by: &Polynomial| -> Option<Part> {
        let up = by.div_exact(&p.2).ok()?;
        Some(Part { plain: p.0.mul(&up).ok()?, times: p.1.mul(&up).ok()? })
    };
    let (mut l, mut r) = (over(&l, &below)?, over(&r, &below)?);
    if below.is_constant() {
        let up = Rational::ONE.over(below.coeff(0))?;
        for part in [&mut l, &mut r] {
            *part = Part { plain: scaled(&part.plain, up)?, times: scaled(&part.times, up)? };
        }
    } else {
        // `(p + q s)/(k u)`, times `k s`, is `q + (p/u) s`.
        let mut k = below.div_exact(&u).ok()?;
        for part in [&mut l, &mut r] {
            *part = Part { plain: part.times.clone(), times: part.plain.div_exact(&u).ok()? };
        }
        let size = content(&[&l.plain, &l.times, &r.plain, &r.times, &k])?;
        let size = if k.coeff(k.degree()?).numer() < 0 { size.negated()? } else { size };
        k = scaled(&k, size)?;
        for part in [&mut l, &mut r] {
            *part = Part { plain: scaled(&part.plain, size)?, times: scaled(&part.times, size)? };
        }
        let by = Part { plain: Polynomial::constant(Rational::ZERO), times: k }.text(&under);
        written = format!("{} = {}", l.text(&under), r.text(&under));
        steps.push(Step::new(written.clone(), format!("Multiply both sides by {by}.")));
    }

    let plain = l.plain.sub(&r.plain).ok()?;
    let times = l.times.sub(&r.times).ok()?;
    if times.is_zero() {
        let cleared = steps.len().checked_sub(1);
        steps.extend(super::algebra::plain(&written)?);
        let (kept, out) = sorted(line, &pieces(&steps.last()?.line))?;
        if kept.is_empty() {
            return None;
        }
        if !out.is_empty() {
            let by = &mut steps.get_mut(cleared?)?.why;
            *by = format!("{}{MAY_ADD}", by.trim_end_matches('.'));
            steps.push(Step::new(kept.join(" or "), format!("The equation as it was has no value at {}.", out.join(" or "))));
        }
        return Some(steps);
    }
    if plain.is_zero() {
        let mut parts = Vec::new();
        for factor in [&times, &u] {
            if factor.degree().unwrap_or(0) > 0 {
                parts.push(format!("{} = 0", render_poly_of(factor)));
            }
        }
        if norm(&written) != norm(&format!("{} = 0", l.text(&under))) && !r.plain.is_zero() {
            return None;
        }
        let mut answers: Vec<String> = Vec::new();
        for part in &parts {
            let found = if answered(part) { part.clone() } else { super::algebra::plain(part)?.pop()?.line };
            for answer in found.split(" or ") {
                if !answers.iter().any(|seen| norm(seen) == norm(answer)) {
                    answers.push(answer.to_string());
                }
            }
        }
        // Only the answers the line has a value at: the rest are left out
        // before anything is written that the checker would refuse.
        let (kept, out) = sorted(line, &answers)?;
        if kept.is_empty() {
            return None;
        }
        let why = if parts.len() > 1 { "One of the factors must be zero, and a root is zero when its inside is." } else { "A root is zero when its inside is." };
        let why = if out.is_empty() { why.to_string() } else { format!("{why} The equation has no value at {}.", out.join(" or ")) };
        steps.push(Step::new(kept.join(" or "), why));
        return Some(steps);
    }

    // `times * s = -plain`, with the root alone when that leaves no fraction.
    let minus = |p: &Polynomial| scaled(p, Rational::from_int(-1));
    let (mut q, mut p) = (times, minus(&plain)?);
    if q.coeff(q.degree()?).numer() < 0 {
        (q, p) = (minus(&q)?, minus(&p)?);
    }
    let size = content(&[&q, &p])?;
    (q, p) = (scaled(&q, size)?, scaled(&p, size)?);
    if q.is_constant() {
        let alone = scaled(&p, Rational::ONE.over(q.coeff(0))?)?;
        if alone.is_constant() || (0..=alone.degree()?).all(|d| alone.coeff(d).denom() == 1) {
            (q, p) = (Polynomial::constant(Rational::ONE), alone);
        }
    }
    let zero = Polynomial::constant(Rational::ZERO);
    let root = Part { plain: zero.clone(), times: q.clone() }.text(&under);
    let other = render_poly_of(&p);
    let (alone, turned) = (format!("{root} = {other}"), format!("{other} = {root}"));
    if ![norm(&alone), norm(&turned)].contains(&norm(&written)) {
        steps.push(Step::new(alone, "Get the square root alone."));
    }
    // A root is never below zero.
    if p.is_constant() && q.is_constant() && p.coeff(0).numer() < 0 {
        return None;
    }
    let square = |p: &Polynomial| if p.is_constant() || terms(p) == 1 { p.mul(p).ok().map(|p| render_poly_of(&p)) } else { Some(format!("({})^2", render_poly_of(p))) };
    let squared = format!("{} = {}", render_poly_of(&q.mul(&q).ok()?.mul(&u).ok()?), square(&p)?);
    let why = if p.is_constant() && q.is_constant() { "Square both sides.".to_string() } else { format!("Square both sides{MAY_ADD}") };
    steps.push(Step::new(squared.clone(), why));
    if !answered(&squared) {
        steps.extend(super::algebra::plain(&squared)?);
    }
    let (kept, out) = sorted(line, &pieces(&steps.last()?.line))?;
    if kept.is_empty() {
        return None;
    }
    if out.is_empty() {
        if !(p.is_constant() && q.is_constant()) {
            let last = steps.last_mut()?;
            last.why.push_str(if kept.len() == 1 { " It fits the equation." } else { " Each one fits the equation." });
        }
    } else {
        steps.push(Step::new(kept.join(" or "), format!("Put each one in the equation before squaring: {} does not fit.", out.join(" or "))));
    }
    Some(steps)
}

fn scaled(p: &Polynomial, by: Rational) -> Option<Polynomial> {
    p.mul(&Polynomial::constant(by)).ok()
}

/// What to multiply by to leave whole numbers with nothing in common.
fn content(parts: &[&Polynomial]) -> Option<Rational> {
    let all: Vec<Rational> = parts.iter().flat_map(|p| (0..=p.degree().unwrap_or(0)).map(|d| p.coeff(d))).filter(|c| !c.is_zero()).collect();
    let down = all.iter().try_fold(1i128, |m, c| (m / gcd128(m, c.denom())).checked_mul(c.denom()))?;
    let up = all.iter().try_fold(0i128, |g, c| Some(gcd128(g, c.numer().checked_mul(down / c.denom())?)))?;
    Rational::new(down, up)
}

/// The answers that fit `line` and the ones that do not, or None when the
/// checker cannot tell about one.
fn sorted(line: &str, answers: &[String]) -> Option<(Vec<String>, Vec<String>)> {
    let (mut kept, mut out) = (Vec::new(), Vec::new());
    for answer in answers {
        match check_step(line, answer) {
            Verdict::Right | Verdict::Unsupported(StepError::IncompleteSolutions) => kept.push(answer.clone()),
            Verdict::Wrong { .. } => out.push(answer.clone()),
            _ => return None,
        }
    }
    Some((kept, out))
}
