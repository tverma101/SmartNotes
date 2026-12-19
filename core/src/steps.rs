//! How many proved steps a question still has to go: the plan behind the
//! quiet dot cue.
//!
//! A plan is a short canonical chain from the last proved line to the answer,
//! for the shapes the checker already solves exactly: linear equations and
//! factorable quadratics. Every step of the chain is run through
//! [`crate::math::check_step`] before it is offered, so a cue is shown only
//! when the checker proves the whole plan. No plan means no cue, never a
//! guess, and this module never decides that a question is solved.

use crate::math::{check_step, parse, Polynomial, Rational, Step};

/// The number of steps left from the last proved line, or None when there is
/// no plan the checker proves end to end.
///
/// `lines` are one question's lines in order, already filtered by the caller
/// to the proved ones. Only the last line is planned from; earlier lines are
/// context the checker itself used.
pub fn steps_left(lines: &[&str]) -> Option<usize> {
    // Every line must follow from the one before it: a cue over a chain with
    // a wrong line in it would point the wrong way.
    for pair in lines.windows(2) {
        if !matches!(check_step(pair[0], pair[1]), Step::Right) {
            return None;
        }
    }
    let start = lines.last()?.trim();
    let plan = plan_from(start)?;
    let mut previous = start.to_string();
    for next in &plan {
        if !matches!(check_step(&previous, next), Step::Right) {
            return None;
        }
        previous = next.clone();
    }
    Some(plan.len())
}

/// A canonical chain of lines from `line` to its answer, with repeated or
/// already-written steps removed. Empty means the line is the answer.
fn plan_from(line: &str) -> Option<Vec<String>> {
    let (left, right) = split_equation(line)?;
    let p = difference(&left, &right)?;
    let plan = match p.len() {
        2 => linear_plan(p[1], p[0]),
        3 => quadratic_plan(p[2], p[1], p[0], line),
        _ => None,
    }?;
    let mut tidy: Vec<String> = Vec::new();
    for step in plan {
        if step.trim() != line && tidy.last().is_none_or(|last| last.trim() != step.trim()) {
            tidy.push(step);
        }
    }
    if tidy.is_empty() {
        None
    } else {
        Some(tidy)
    }
}

/// Splits `left = right` at its one top-level equals. A disjunction
/// (`x = 2 or x = 3`) has more than one, and is already an answer.
fn split_equation(line: &str) -> Option<(String, String)> {
    let mut depth = 0i32;
    let mut at = None;
    for (i, c) in line.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 => {
                if at.is_some() {
                    return None;
                }
                at = Some(i);
            }
            _ => {}
        }
    }
    let at = at?;
    let (left, right) = (&line[..at], &line[at + 1..]);
    if left.trim().is_empty() || right.trim().is_empty() {
        return None;
    }
    Some((left.trim().to_string(), right.trim().to_string()))
}

/// `left - right` as coefficients from the constant term up: the equation
/// rewritten as `p(x) = 0`.
fn difference(left: &str, right: &str) -> Option<Vec<Rational>> {
    let l = Polynomial::from_expr(&parse(left).ok()?).ok()?;
    let r = Polynomial::from_expr(&parse(right).ok()?).ok()?;
    let degree = l.degree().max(r.degree());
    let mut coeffs = vec![Rational::ZERO; degree.map_or(0, |d| d + 1)];
    for (k, c) in coeffs.iter_mut().enumerate() {
        *c = l.coeff(k).minus(r.coeff(k))?;
    }
    while coeffs.last().is_some_and(|c| c.is_zero()) {
        coeffs.pop();
    }
    Some(coeffs)
}

fn linear_plan(b: Rational, c: Rational) -> Option<Vec<String>> {
    let root = c.negated()?.over(b)?;
    let mut plan = Vec::new();
    if !c.is_zero() {
        plan.push(format!("{} = {}", x_term(b), number(c.negated()?)));
    }
    plan.push(format!("x = {}", number(root)));
    Some(plan)
}

fn quadratic_plan(a: Rational, b: Rational, c: Rational, line: &str) -> Option<Vec<String>> {
    let d = b.times(b)?.minus(a.times(c)?.times(Rational::from_int(4))?)?;
    if d.numer() < 0 {
        return None;
    }
    let s = sqrt(d)?;
    let two_a = a.times(Rational::from_int(2))?;
    let r1 = b.negated()?.plus(s)?.over(two_a)?;
    let r2 = b.negated()?.minus(s)?.over(two_a)?;
    let (lo, hi) = if less_than(r1, r2) { (r1, r2) } else { (r2, r1) };
    let standard = format!("{} = 0", poly_text(&[c, b, a]));
    let factors = if lo == hi {
        format!("{} = 0", factored(a, lo, None))
    } else {
        format!("{} = 0", factored(a, lo, Some(hi)))
    };
    let answer = if lo == hi {
        format!("x = {}", number(lo))
    } else {
        format!("x = {} or x = {}", number(lo), number(hi))
    };
    // Going back to the expanded form is not a step forward from one already
    // factored, so it is offered only when the line is not the factored form.
    let mut plan = Vec::new();
    if line != factors {
        plan.push(standard);
    }
    plan.push(factors);
    plan.push(answer);
    Some(plan)
}

/// `c + bx + ax^2`, written the way a person would.
fn poly_text(coeffs: &[Rational]) -> String {
    let mut s = String::new();
    for (power, c) in coeffs.iter().enumerate().rev() {
        if c.is_zero() {
            continue;
        }
        if s.is_empty() {
            s.push_str(&signed_term(*c, power, true));
        } else {
            s.push_str(&signed_term(*c, power, false));
        }
    }
    if s.is_empty() {
        s.push('0');
    }
    s
}

/// One term with its sign, as the first term or after another.
fn signed_term(c: Rational, power: usize, first: bool) -> String {
    let negative = c.numer() < 0;
    let unsigned = if negative { c.negated().unwrap_or(Rational::ZERO) } else { c };
    let body = term(unsigned, power);
    match (first, negative) {
        (true, true) => format!("-{body}"),
        (true, false) => body,
        (false, true) => format!(" - {body}"),
        (false, false) => format!(" + {body}"),
    }
}

/// A coefficient times `x^power`, without a sign, for a term already known
/// to be positive.
fn term(c: Rational, power: usize) -> String {
    if power == 0 {
        return number(c);
    }
    let v = if power == 1 { "x".to_string() } else { format!("x^{power}") };
    if c == Rational::ONE {
        return v;
    }
    if c.denom() == 1 {
        return format!("{}{v}", c.numer());
    }
    format!("{}{v}", parenthesized(c))
}

/// `bx` on the left of a step, keeping its sign.
fn x_term(b: Rational) -> String {
    if b.numer() < 0 {
        format!("-{}", term(b.negated().unwrap_or(Rational::ZERO), 1))
    } else {
        term(b, 1)
    }
}

/// One factor for the root `r`: `x`, `(x - r)` or `(x + r)`.
fn factor(r: Rational) -> String {
    match r.numer() {
        0 => "x".to_string(),
        n if n > 0 => format!("(x - {})", number(r)),
        _ => format!("(x + {})", number(r.negated().unwrap_or(Rational::ZERO))),
    }
}

/// `a(x - r)(x - s)`, or `a(x - r)^2` when `s` is None.
fn factored(a: Rational, r: Rational, s: Option<Rational>) -> String {
    let lead = if a == Rational::ONE {
        String::new()
    } else if a == Rational::from_int(-1) {
        "-".to_string()
    } else {
        parenthesized(a)
    };
    match s {
        Some(s) => format!("{lead}{}{}", factor(r), factor(s)),
        None => format!("{lead}{}^2", factor(r)),
    }
}

fn number(v: Rational) -> String {
    if v.denom() == 1 {
        format!("{}", v.numer())
    } else {
        format!("{}/{}", v.numer(), v.denom())
    }
}

fn parenthesized(v: Rational) -> String {
    format!("({})", number(v))
}

fn less_than(a: Rational, b: Rational) -> bool {
    a.numer()
        .checked_mul(b.denom())
        .zip(b.numer().checked_mul(a.denom()))
        .is_some_and(|(l, r)| l < r)
}

/// An exact square root of a non-negative rational, or None.
fn sqrt(v: Rational) -> Option<Rational> {
    if v.numer() < 0 {
        return None;
    }
    let n = integer_sqrt(v.numer())?;
    let d = integer_sqrt(v.denom())?;
    if n.checked_mul(n)? == v.numer() && d.checked_mul(d)? == v.denom() {
        Rational::new(n, d)
    } else {
        None
    }
}

fn integer_sqrt(n: i128) -> Option<i128> {
    if n < 0 {
        return None;
    }
    let mut r = (n as f64).sqrt() as i128;
    while r.checked_mul(r).is_some_and(|s| s > n) {
        r -= 1;
    }
    while (r + 1).checked_mul(r + 1).is_some_and(|s| s <= n) {
        r += 1;
    }
    Some(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_linear_equation_plans_isolate_then_divide() {
        assert_eq!(steps_left(&["2x + 6 = 14"]), Some(2));
        assert_eq!(steps_left(&["2x = 8"]), Some(1));
        assert_eq!(steps_left(&["x = 4"]), None, "the answer is written");
        assert_eq!(steps_left(&["x/2 + 1 = 3"]), Some(2));
    }

    #[test]
    fn a_different_method_replans_from_where_it_landed() {
        assert_eq!(steps_left(&["2x + 6 = 14", "x + 3 = 7"]), Some(1));
        assert_eq!(steps_left(&["2x + 6 = 14", "2x = 8"]), Some(1));
    }

    #[test]
    fn a_factorable_quadratic_plans_factoring_then_its_roots() {
        assert_eq!(steps_left(&["x^2 - 5x + 6 = 0"]), Some(2));
        assert_eq!(steps_left(&["(x - 2)(x - 3) = 0"]), Some(1));
        assert_eq!(steps_left(&["x = 2 or x = 3"]), None);
    }

    #[test]
    fn no_proved_plan_means_no_cue() {
        assert_eq!(steps_left(&["x^2 - 2 = 0"]), None, "the roots are not rational");
        assert_eq!(steps_left(&["x + 1"]), None, "not an equation");
        assert_eq!(steps_left(&[]), None);
        assert_eq!(steps_left(&["2x + 6 = 14", "x + 3 = 8"]), None, "a wrong line has no plan");
    }

    #[test]
    fn every_planned_step_is_proved() {
        for line in ["2x + 6 = 14", "x^2 - 5x + 6 = 0", "3x - 6 = 0", "(x-1)^2 = 0", "x^2 + x = 2"] {
            let plan = plan_from(line).unwrap_or_else(|| panic!("{line} should have a plan"));
            assert!(!plan.is_empty(), "{line} plans nothing");
            let mut previous = line.to_string();
            for next in &plan {
                assert!(matches!(check_step(&previous, next), Step::Right), "{previous} -> {next}");
                previous = next.clone();
            }
            assert!(plan_from(&previous).is_none(), "{line} ends on its answer, not more work");
        }
    }
}
