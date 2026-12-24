//! Exact numeric derivation lines: arithmetic, fractions, terminating
//! decimals, percentages, ratios and explicitly rounded claims.
//!
//! A numeric line is a chain of values separated by `=`, or by one `≈` whose
//! decimal side states its precision. Every `=` is exact. A ratio compares as
//! an exact fraction. Unsupported forms are refused, never approximated.

use crate::math::{parse, Counterexample, Rational, Step, StepError};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Claim {
    Exact(Rational),
    Rounded { exact: Rational },
    Ratio(Rational),
    Disproved { left: Rational, right: Rational },
}

/// Whether a line is a numeric relation for the checker. It needs a top-level
/// `=` or `≈`, no variable, and no inequality or comparison ladder.
pub fn is_relation(input: &str) -> bool {
    let s = input.trim();
    if s.is_empty()
        || s.contains('x')
        || s.contains("!=")
        || s.chars().any(|c| matches!(c, '<' | '>' | '≠' | '≤' | '≥'))
    {
        return false;
    }
    let Some((sides, ops)) = split_relations(s) else { return false };
    if ops.is_empty() || sides.iter().any(|side| side.trim().is_empty()) {
        return false;
    }
    // Bare integer tautologies stay with the equation solver. A numeric claim
    // has to look like arithmetic, a decimal, a percentage, a ratio or a
    // power; special functions and radicals keep their domain-aware solver.
    if !sides.iter().any(|side| arithmetic(side)) {
        return false;
    }
    sides.iter().all(|side| {
        let parts = top_colons(side);
        match parts.len() {
            1 => plain(parts[0]),
            2 => plain(parts[0]) && plain(parts[1]),
            _ => false,
        }
    })
}

/// Whether a line sets two different whole numbers equal, such as `0 = -9`.
pub(crate) fn is_contradiction(input: &str) -> bool {
    input.split_once('=').is_some_and(|(left, right)| {
        is_whole(left) && is_whole(right) && matches!((value(left), value(right)), (Ok(l), Ok(r)) if l != r)
    })
}

fn arithmetic(input: &str) -> bool {
    input.chars().any(|c| matches!(c, '/' | '÷' | '.' | '%' | ':' | '^' | '*' | '×' | '·' | '+' | '-' | '−' | '–' | '(' | ')'))
}

fn plain(input: &str) -> bool {
    parse(input).is_ok_and(|expr| !expr.has_special())
}

/// Compares two numeric claims. The caller guarantees both lines are numeric.
pub fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    let a = claim(previous)?;
    let b = claim(current)?;
    match (a, b) {
        (Claim::Disproved { left, right }, _) | (_, Claim::Disproved { left, right }) => Ok(wrong(left, right)),
        (Claim::Exact(a), Claim::Exact(b)) => same(a, b),
        (Claim::Exact(a), Claim::Rounded { exact }) => same(a, exact),
        (Claim::Rounded { exact: a }, Claim::Rounded { exact: b }) => same(a, b),
        (Claim::Rounded { .. }, Claim::Exact(_)) => Err(StepError::ApproximateContext),
        (Claim::Ratio(a), Claim::Ratio(b)) => same(a, b),
        _ => Err(StepError::NumericForm),
    }
}

fn same(a: Rational, b: Rational) -> Result<Step, StepError> {
    if a == b {
        Ok(Step::Right)
    } else {
        Ok(wrong(a, b))
    }
}

fn wrong(left: Rational, right: Rational) -> Step {
    Step::Wrong { counterexample: Counterexample::numbers(left, right) }
}

fn claim(input: &str) -> Result<Claim, StepError> {
    let s = input.trim();
    let (sides, ops) = split_relations(s).ok_or(StepError::NoEquals)?;
    if sides.len() < 2 || ops.is_empty() {
        return Err(StepError::NoEquals);
    }
    let colons: Vec<usize> = sides.iter().map(|side| top_colons(side).len()).collect();
    if colons.iter().any(|count| *count > 1) {
        if colons.contains(&1) {
            return Err(StepError::NumericForm);
        }
        return ratio_claim(&sides, &ops);
    }
    let mut values = Vec::with_capacity(sides.len());
    for side in &sides {
        values.push(value(side)?);
    }
    if ops.contains(&'≈') {
        return rounded_claim(&sides, &ops, &values);
    }
    let first = values[0];
    for value in values.iter().skip(1) {
        if *value != first {
            return Ok(Claim::Disproved { left: first, right: *value });
        }
    }
    Ok(Claim::Exact(first))
}

/// A ratio line is a chain of `a:b = c:d` claims. Ratios are compared as exact
/// fractions, never by sampling.
fn ratio_claim(sides: &[&str], ops: &[char]) -> Result<Claim, StepError> {
    if ops.iter().any(|op| *op != '=') {
        return Err(StepError::NumericForm);
    }
    let mut values = Vec::with_capacity(sides.len());
    for side in sides {
        let parts = top_colons(side);
        if parts.len() != 2 {
            return Err(StepError::NumericForm);
        }
        let a = value(parts[0])?;
        let b = value(parts[1])?;
        values.push(a.over(b).ok_or(StepError::Undefined)?);
    }
    let first = values[0];
    for value in values.iter().skip(1) {
        if *value != first {
            return Ok(Claim::Disproved { left: first, right: *value });
        }
    }
    Ok(Claim::Ratio(first))
}

fn rounded_claim(sides: &[&str], ops: &[char], values: &[Rational]) -> Result<Claim, StepError> {
    let mut at = None;
    for (i, op) in ops.iter().enumerate() {
        if *op == '≈' {
            if at.is_some() {
                return Err(StepError::UnclearPrecision);
            }
            at = Some(i);
        }
    }
    let Some(at) = at else { return Err(StepError::UnclearPrecision) };
    for (i, op) in ops.iter().enumerate() {
        if i != at && (*op != '=' || values[i] != values[i + 1]) {
            return Ok(Claim::Disproved { left: values[i], right: values[i + 1] });
        }
    }
    let left = sides[at].trim();
    let right = sides[at + 1].trim();
    // A decimal approximation states its precision by its written places. The
    // rule is nearest, with a tie going away from zero; it is documented in
    // docs/checking.md.
    let (exact, shown, places) = if let Some((shown, places)) = decimal(right) {
        (values[at], shown, places)
    } else if is_whole(right) {
        // To a whole number, or else to tens or a rough guess, which no
        // written place tells apart.
        let exact = values[at];
        return (rounded(exact, 0)? == values[at + 1]).then_some(Claim::Rounded { exact }).ok_or(StepError::UnclearPrecision);
    } else if let Some((shown, places)) = decimal(left) {
        (values[at + 1], shown, places)
    } else {
        return Err(StepError::UnclearPrecision);
    };
    if rounded(exact, places)? != shown {
        return Ok(Claim::Disproved { left: exact, right: shown });
    }
    Ok(Claim::Rounded { exact })
}

/// The exact value of one numeric expression, including `%` as a postfix.
fn value(input: &str) -> Result<Rational, StepError> {
    let expr = parse(input).map_err(StepError::Parse)?;
    if expr.has_special() {
        return Err(StepError::NumericForm);
    }
    if expr.has_hidden_domain() {
        return Err(StepError::Undefined);
    }
    expr.constant().ok_or(StepError::Undefined)
}

/// A plain decimal literal and its number of written decimal places. `None`
/// when the side is an expression, fraction, percentage or ratio, because then
/// its precision is not explicit.
fn decimal(input: &str) -> Option<(Rational, u32)> {
    let s = input.trim();
    let (sign, rest) = if let Some(rest) = s.strip_prefix('-').or_else(|| s.strip_prefix('−')).or_else(|| s.strip_prefix('–')) {
        (-1i128, rest)
    } else {
        (1i128, s.strip_prefix('+').unwrap_or(s))
    };
    let (whole, fraction) = rest.split_once('.').unwrap_or((rest, ""));
    if whole.is_empty() && fraction.is_empty() {
        return None;
    }
    if !whole.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    if fraction.is_empty() || !fraction.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let places = u32::try_from(fraction.len()).ok()?;
    let scale = 10i128.checked_pow(places)?;
    let mut digits = if whole.is_empty() { 0 } else { whole.parse::<i128>().ok()? };
    digits = digits.checked_mul(scale)?;
    digits = digits.checked_add(fraction.parse::<i128>().ok()?)?;
    Rational::new(sign.checked_mul(digits)?, scale).map(|value| (value, places))
}

/// Whether a side is one whole number, with or without a sign.
pub(crate) fn is_whole(input: &str) -> bool {
    let digits = input.trim().trim_start_matches(['+', '-', '−', '–']);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// Rounds an exact value to `places` decimal places, nearest with ties away
/// from zero. Bounded so the intermediate arithmetic cannot overflow.
fn rounded(value: Rational, places: u32) -> Result<Rational, StepError> {
    if places > 9 {
        return Err(StepError::UnclearPrecision);
    }
    let scale = 10i128.checked_pow(places).ok_or(StepError::Overflow)?;
    let scaled = value.numer().checked_mul(scale).ok_or(StepError::Overflow)?;
    let denominator = value.denom();
    let mut whole = scaled / denominator;
    let remainder = scaled % denominator;
    if remainder.unsigned_abs() * 2 >= denominator.unsigned_abs() {
        whole = whole.checked_add(value.numer().signum()).ok_or(StepError::Overflow)?;
    }
    Rational::new(whole, scale).ok_or(StepError::Overflow)
}

/// Splits a line at top-level relation operators. `None` when there is no
/// relation at all.
fn split_relations(input: &str) -> Option<(Vec<&str>, Vec<char>)> {
    let mut sides = Vec::new();
    let mut ops = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (at, c) in input.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '=' | '≈' if depth == 0 => {
                sides.push(&input[start..at]);
                ops.push(c);
                start = at + c.len_utf8();
            }
            _ => {}
        }
    }
    if ops.is_empty() {
        return None;
    }
    sides.push(&input[start..]);
    Some((sides, ops))
}

/// Top-level colon-separated parts of a ratio side.
fn top_colons(input: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (at, c) in input.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ':' if depth == 0 => {
                parts.push(input[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    parts.push(input[start..].trim());
    parts
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i128, d: i128) -> Rational {
        Rational::new(n, d).unwrap()
    }

    #[test]
    fn percentages_and_decimals_are_exact() {
        assert_eq!(value("50%"), Ok(q(1, 2)));
        assert_eq!(value("12.5%"), Ok(q(1, 8)));
        assert_eq!(value("0.125"), Ok(q(1, 8)));
        assert_eq!(value("2 + 3 × 4"), Ok(q(14, 1)));
        assert_eq!(value("(2 + 3) × 4"), Ok(q(20, 1)));
        assert_eq!(value("-2^2"), Ok(q(-4, 1)));
        assert_eq!(value("1/3 + 1/6"), Ok(q(1, 2)));
        assert_eq!(value("4/6"), Ok(q(2, 3)));
    }

    #[test]
    fn a_decimal_side_states_its_precision() {
        assert_eq!(decimal("0.333"), Some((q(333, 1000), 3)));
        assert_eq!(decimal("-0.13"), Some((q(-13, 100), 2)));
        assert_eq!(decimal("2.0"), Some((q(2, 1), 1)));
        assert_eq!(decimal("1/3"), None);
        assert_eq!(decimal("50%"), None);
        assert_eq!(decimal("3:4"), None);
    }

    #[test]
    fn rounding_is_exact_and_ties_go_away_from_zero() {
        assert_eq!(rounded(q(1, 3), 3), Ok(q(333, 1000)));
        assert_eq!(rounded(q(1, 8), 2), Ok(q(13, 100)));
        assert_eq!(rounded(q(-1, 8), 2), Ok(q(-13, 100)));
        assert_eq!(rounded(q(2, 1), 2), Ok(q(2, 1)));
        assert_eq!(rounded(q(1, 3), 10), Err(StepError::UnclearPrecision));
    }

    #[test]
    fn malformed_and_mixed_numeric_forms_are_refused() {
        assert!(is_relation("1/2 = 0.5"));
        assert!(is_relation("50% = 1/2"));
        assert!(is_relation("2:3 = 4:6"));
        assert!(!is_relation("12 × 4 ="));
        assert!(!is_relation("x = 4"));
        assert!(!is_relation("1 < 2"));
        assert_eq!(claim("1/3 ≈ 1/3"), Err(StepError::UnclearPrecision));
        assert_eq!(claim("3:4 = 0.75"), Err(StepError::NumericForm));
        assert_eq!(claim("1:0 = 2:3"), Err(StepError::Undefined));
        assert_eq!(claim("1/3 ≈ 0.333 ≈ 0.33"), Err(StepError::UnclearPrecision));
    }
}
