//! How many proved steps a question still has to go: the plan behind the
//! quiet dot cue.
//!
//! A plan is a short canonical chain from the last proved line to the answer,
//! for the shapes the checker already solves exactly: linear equations,
//! factorable quadratics, and the simplification of calculus claims. Every
//! step of the chain is run through [`crate::math::check_step`] before it is
//! offered, so a cue is shown only when the checker proves the whole plan. No
//! plan means no cue, never a guess, and this module never decides that a
//! question is solved.

use crate::math::{check_step, parse, Polynomial, Rational, Step};

/// The number of steps left from the last proved line, or None when there is
/// no plan the checker proves end to end.
///
/// `lines` are one question's lines in order, already filtered by the caller
/// to the proved ones. Only the last line is planned from; earlier lines are
/// context the checker itself used.
pub fn steps_left(lines: &[&str]) -> Option<usize> {
    // The checker reads any one written unknown as `x`; plan in that name,
    // so a question solved for `y` or `t` gets the same cue.
    let written: Vec<String> = match crate::math::one_unknown(lines) {
        Some(unknown) => lines.iter().map(|line| crate::math::rewrite(line, unknown)).collect(),
        None => lines.iter().map(|line| line.to_string()).collect(),
    };
    let lines: Vec<&str> = written.iter().map(String::as_str).collect();
    let start = lines.last()?.trim();
    let plan = plan_from(start).or_else(|| calculus_plan(start))?;
    let mut previous = start.to_string();
    for next in &plan {
        if !matches!(check_step(&previous, next), Step::Right) {
            return None;
        }
        previous = next.clone();
    }
    Some(plan.len())
}

/// The proved final answer from a line (e.g. `2x = 8` -> `x = 4`), verified
/// end-to-end by `check_step`. Returns `None` if no exact plan exists or the
/// line is already the final answer.
pub fn proved_answer(line: &str) -> Option<String> {
    let start = line.trim();
    let (rewritten, unknown) = match crate::math::one_unknown(&[start]) {
        Some(u) => (crate::math::rewrite(start, u), Some(u)),
        None => (start.to_string(), None),
    };
    let is_alg = plan_from(&rewritten).is_some();
    let plan = plan_from(&rewritten).or_else(|| calculus_plan(&rewritten))?;
    let mut previous = rewritten;
    for next in &plan {
        if !matches!(check_step(&previous, next), Step::Right) {
            return None;
        }
        previous = next.clone();
    }
    let last = plan.last()?.clone();
    Some(match (is_alg, unknown) {
        (true, Some(u)) => last.replace('x', &u.written().to_string()),
        _ => last,
    })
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
        if !same(&step, line) && tidy.last().is_none_or(|last| !same(last, &step)) {
            tidy.push(step);
        }
    }
    if tidy.is_empty() {
        None
    } else {
        Some(tidy)
    }
}

/// A chain of proved equal rewrites of a calculus line: its canonical right
/// side and, for an antiderivative, the family constant. Empty or None means
/// there is no proved simplification left.
fn calculus_plan(line: &str) -> Option<Vec<String>> {
    if !crate::math::is_derivative(line) && !crate::math::is_integral_claim(line) {
        return None;
    }
    let mut plan = Vec::new();
    let mut current = line.to_string();
    while let Some(next) = crate::math::next_calculus_form(&current) {
        if same(&next, &current) {
            break;
        }
        plan.push(next.clone());
        current = next;
        if plan.len() == 4 {
            break;
        }
    }
    (!plan.is_empty()).then_some(plan)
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
    if !same(line, &factors) {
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

/// Whether two written lines are the same step. The reader writes `2x=8`
/// where a person writes `2x = 8`, so spacing alone never makes a step new.
fn same(a: &str, b: &str) -> bool {
    let squash = |s: &str| -> String { s.chars().filter(|c| !c.is_whitespace()).collect() };
    squash(a) == squash(b)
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
    // Compare squares in u128: a root near the i128 limit squares past it.
    let square = |r: i128| (r as u128).checked_mul(r as u128);
    if square(n)? == v.numer() as u128 && square(d)? == v.denom() as u128 {
        Rational::new(n, d)
    } else {
        None
    }
}

/// The floor square root of a non-negative i128, by bisection so no square
/// can overflow.
fn integer_sqrt(n: i128) -> Option<i128> {
    if n < 0 {
        return None;
    }
    let n = n as u128;
    let (mut lo, mut hi) = (0u128, 1u128 << 64);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if mid.checked_mul(mid).is_some_and(|s| s <= n) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    Some(lo as i128)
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

    /// A plan is exact lines, not just a count.
    #[test]
    fn a_calculus_plan_names_its_lines() {
        assert_eq!(
            calculus_plan("d/dx (sin(2x)) = cos(2x)*2"),
            Some(vec!["d/dx (sin(2x)) = 2cos(2x)".to_string()])
        );
        assert_eq!(
            calculus_plan("int (x) dx = x^2/2"),
            Some(vec!["int (x) dx = x^2/2 + C".to_string()])
        );
    }

    /// The reader writes no spaces, and a broken right side is no claim.
    #[test]
    fn reader_spelling_and_malformed_sides_are_handled() {
        assert_eq!(steps_left(&["d/dx(sin(2x))=cos(2x)*2"]), Some(1));
        assert_eq!(steps_left(&["d/dx(sin(2x))=2cos(2x)"]), None);
        assert_eq!(steps_left(&["d/dx (sin(2x)) = 2cos(2x"]), None, "not a claim");
    }

    /// A written constant, positive or negative, is already an answer, and
    /// the student's own family letter is kept.
    #[test]
    fn a_written_constant_is_already_an_answer() {
        assert_eq!(steps_left(&["int x dx = x^2/2 + 5"]), None);
        assert_eq!(steps_left(&["int x dx = x^2/2 - 5"]), None);
        assert_eq!(steps_left(&["int x dx = x^2/2 + c"]), None);
        assert_eq!(steps_left(&["int x dx = x^2/2 + C"]), None);
    }

    /// A calculus line plans the equal rewrites the checker still proves.
    #[test]
    fn a_calculus_line_plans_its_simplification() {
        assert_eq!(steps_left(&["d/dx (sin(2x)) = cos(2x)*2"]), Some(1));
        assert_eq!(steps_left(&["d/dx (sin(2x)) = 2cos(2x)"]), None, "already simplest");
        assert_eq!(steps_left(&["int x dx = x^2/2"]), Some(1), "the family constant is left");
        assert_eq!(steps_left(&["int x dx = x^2/2 + C"]), None);
        assert_eq!(steps_left(&["int_0^1 x^2 dx = 1/3"]), None, "a definite value is answered");
        assert_eq!(steps_left(&["d/dx (e^(2x)) = e^(2x)"]), None, "a wrong line plans nothing");
    }

    #[test]
    fn no_proved_plan_means_no_cue() {
        assert_eq!(steps_left(&["x^2 - 2 = 0"]), None, "the roots are not rational");
        assert_eq!(steps_left(&["x + 1"]), None, "not an equation");
        assert_eq!(steps_left(&[]), None);
    }

    /// The reader writes no spaces around `=`, so the same step must count
    /// the same either way.
    #[test]
    fn reader_spacing_is_recognized_as_the_same_step() {
        assert_eq!(steps_left(&["x=4"]), None, "the answer is written");
        assert_eq!(steps_left(&["2x+6=14", "2x=8", "x=4"]), None, "solved");
        assert_eq!(steps_left(&["2x=8"]), Some(1));
        assert_eq!(steps_left(&["x^2-5x+6=0"]), Some(2));
        assert_eq!(steps_left(&["(x-2)(x-3)=0"]), Some(1));
        assert_eq!(steps_left(&["(x-1)^2=0"]), Some(1));
    }

    /// A question solved for another letter is planned in that letter. A
    /// reserved name (`y`, `e`, `i`, `C`, `P`) keeps its checker meaning and
    /// is not renamed.
    #[test]
    fn a_question_in_another_variable_gets_its_cue() {
        assert_eq!(steps_left(&["2t + 6 = 14"]), Some(2));
        assert_eq!(steps_left(&["2n = 8"]), Some(1));
        assert_eq!(steps_left(&["2y + 6 = 14"]), None, "y is reserved");
    }

    /// Two premise lines of one system are not a wrong step between them.
    #[test]
    fn a_system_premise_pair_is_not_a_wrong_step() {
        assert_eq!(steps_left(&["x + y = 3", "x - y = 1", "2x = 4"]), Some(1));
    }

    /// A perfect square whose root squares past i128 is still exact.
    #[test]
    fn a_perfect_square_at_the_i128_limit_survives() {
        let r = 13043817825332782212i128; // floor(sqrt(i128::MAX))
        let n = r.checked_mul(r).unwrap();
        assert_eq!(integer_sqrt(n), Some(r));
        assert_eq!(sqrt(Rational::from_int(n)), Some(Rational::from_int(r)));
    }

    #[test]
    fn every_planned_step_is_proved() {
        for line in [
            "2x + 6 = 14",
            "x^2 - 5x + 6 = 0",
            "3x - 6 = 0",
            "(x-1)^2 = 0",
            "x^2 + x = 2",
            "d/dx (sin(2x)) = cos(2x)*2",
            "int x dx = x^2/2",
        ] {
            let plan = plan_from(line)
                .or_else(|| calculus_plan(line))
                .unwrap_or_else(|| panic!("{line} should have a plan"));
            assert!(!plan.is_empty(), "{line} plans nothing");
            let mut previous = line.to_string();
            for next in &plan {
                assert!(matches!(check_step(&previous, next), Step::Right), "{previous} -> {next}");
                previous = next.clone();
            }
            assert!(
                plan_from(&previous).or_else(|| calculus_plan(&previous)).is_none(),
                "{line} ends on its answer, not more work"
            );
        }
    }
}
