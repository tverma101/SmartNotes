//! Exact percent claims: `a% of b = c`, percent change, and an increase or
//! decrease by a percent.
//!
//! A percent claim names no variable, so it is a self-contained claim.

use super::*;

/// Whether a line is one of the exact percent forms this lane owns.
pub fn is_percent_claim(input: &str) -> bool {
    let s = input.trim();
    s.contains('%')
        && (find_ci(s, " of ").is_some_and(|at| s[..at].trim().ends_with('%'))
            || starts_ci(s, "percent change from ")
            || starts_ci(s, "percentage change from ")
            || starts_ci(s, "increase ")
            || starts_ci(s, "decrease "))
}

/// Check one percent claim exactly. A bare `a% of b` has no claimed value,
/// so it is not a claim and stays grey.
pub fn percent_claim(input: &str) -> Result<Step, StepError> {
    let (left, right) = split_exact_equality(input.trim()).ok_or(StepError::NumericForm)?;
    if let Some(at) = find_ci(left, " of ") {
        let rate = left[..at]
            .trim()
            .strip_suffix('%')
            .ok_or(StepError::NumericForm)?;
        let rate = number(rate)?;
        let base = number(left[at + 4..].trim())?;
        let actual = rate
            .over(Rational::from_int(100))
            .ok_or(StepError::Undefined)?
            .times(base)
            .ok_or(StepError::Overflow)?;
        return compare(actual, number(right)?);
    }
    if let Some((base, rate, up)) = change(left) {
        if base.numer() < 0 {
            return Err(StepError::Undefined);
        }
        let part = base
            .times(rate)
            .ok_or(StepError::Overflow)?
            .over(Rational::from_int(100))
            .ok_or(StepError::Undefined)?;
        let actual = if up {
            base.plus(part).ok_or(StepError::Overflow)?
        } else {
            base.minus(part).ok_or(StepError::Overflow)?
        };
        return compare(actual, number(right)?);
    }
    let rest = strip_prefix_ci(left, "percent change from ")
        .or_else(|| strip_prefix_ci(left, "percentage change from "))
        .ok_or(StepError::NumericForm)?;
    let (from, to) = split_ci(rest, " to ").ok_or(StepError::NumericForm)?;
    let from = number(from)?;
    let to = number(to)?;
    if from.numer() <= 0 {
        return Err(StepError::Undefined);
    }
    let claimed = right
        .trim()
        .strip_suffix('%')
        .ok_or(StepError::NumericForm)?;
    let actual = to
        .minus(from)
        .ok_or(StepError::Overflow)?
        .over(from)
        .ok_or(StepError::Undefined)?
        .times(Rational::from_int(100))
        .ok_or(StepError::Overflow)?;
    compare(actual, number(claimed)?)
}

/// `increase 80 by 25%` or `decrease 80 by 25%`: the base, the rate and
/// whether it goes up.
fn change(left: &str) -> Option<(Rational, Rational, bool)> {
    let (up, rest) = match (
        strip_prefix_ci(left, "increase "),
        strip_prefix_ci(left, "decrease "),
    ) {
        (Some(rest), _) => (true, rest),
        (_, Some(rest)) => (false, rest),
        _ => return None,
    };
    let (base, rate) = split_ci(rest, " by ")?;
    let rate = rate.trim().strip_suffix('%')?;
    Some((number(base).ok()?, number(rate).ok()?, up))
}

fn starts_ci(s: &str, prefix: &str) -> bool {
    s.len() >= prefix.len() && s.as_bytes()[..prefix.len()].eq_ignore_ascii_case(prefix.as_bytes())
}

fn find_ci(s: &str, needle: &str) -> Option<usize> {
    s.as_bytes()
        .windows(needle.len())
        .position(|bytes| bytes.eq_ignore_ascii_case(needle.as_bytes()))
}

fn strip_prefix_ci<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
    starts_ci(s, prefix).then(|| &s[prefix.len()..])
}

fn split_ci<'a>(s: &'a str, needle: &str) -> Option<(&'a str, &'a str)> {
    let at = find_ci(s, needle)?;
    Some((&s[..at], &s[at + needle.len()..]))
}

fn number(text: &str) -> Result<Rational, StepError> {
    let expr = parse(text.trim()).map_err(StepError::Parse)?;
    if expr.has_special() || expr.has_hidden_domain() {
        return Err(StepError::NumericForm);
    }
    expr.constant().ok_or(StepError::Undefined)
}

fn compare(actual: Rational, claimed: Rational) -> Result<Step, StepError> {
    if actual == claimed {
        Ok(Step::Right)
    } else {
        Ok(Step::Wrong {
            counterexample: Counterexample::numbers(actual, claimed),
        })
    }
}
