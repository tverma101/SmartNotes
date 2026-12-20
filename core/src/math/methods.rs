//! Bounded integration-method steps: substitution, by parts and partial
//! fractions as written steps, not as a check of the final answer.
//!
//! Each form is self-contained and exact:
//!
//! - `by parts int f dx = A - int B dx` holds when `A' - B = f` on the written
//!   domain, which the exact derivative lane decides. A sign swap changes that
//!   identity, so it is red at an exact point.
//! - `partial fractions R = S` holds when `R - S` is the zero rational
//!   function and both sides are written with the same excluded points.
//! - `substitution u = g(x) in int f dx = int h du` holds when replacing `u`
//!   by the linear `g` in `h`, times `g'`, gives `f` exactly; a definite form
//!   also proves that the written limits are `g` of the original ones in the
//!   order `g` maps the original bounds. In the transformed integral `u` is
//!   the only variable, and it is read as the variable of the substituted
//!   form.
//!
//! Anything outside these forms stays grey: no method is guessed, and an
//! omitted side condition is never filled in.

use super::*;

/// The verdict of one integration-method step.
pub enum MethodCheck {
    Right,
    Wrong { evidence: IntegralEvidence },
}

/// Whether a line is an integration-method step at all.
pub fn is_claim(input: &str) -> bool {
    let text = input.trim_start();
    text.starts_with("by parts ")
        || text.starts_with("partial fractions ")
        || text.starts_with("substitution ")
}

/// One rational expression in x, with every written exclusion kept.
fn rational_of(text: &str) -> Result<RationalFunction, StepError> {
    let expression = parse(text.trim()).map_err(StepError::Parse)?;
    if expression.has_special() || expression.contains_trig() {
        return Err(StepError::UnsupportedIntegral);
    }
    RationalFunction::from_expr(&expression).map_err(|error| match error {
        CanonError::NotPolynomial => StepError::UnsupportedIntegral,
        other => StepError::Canon(other),
    })
}

/// The product of the written denominators and exclusions: the exact points
/// where a side is not defined are its zeros.
fn domain_polynomial(function: &RationalFunction) -> Result<Polynomial, StepError> {
    let mut product = function.denominator.clone();
    for exclusion in &function.exclusions {
        product = product.mul(exclusion).map_err(StepError::Canon)?;
    }
    Ok(product)
}

/// Every real zero of a polynomial, but only when all of them are rational.
/// An irrational zero refuses the comparison rather than guessing a decimal.
fn exact_roots(poly: &Polynomial) -> Result<Vec<Rational>, StepError> {
    if poly.degree().unwrap_or(0) < 1 {
        return Ok(Vec::new());
    }
    let squarefree = poly.squarefree().map_err(StepError::Canon)?;
    let real = squarefree.real_roots().map_err(StepError::Canon)?;
    let mut roots = rational_roots(&squarefree).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    if roots.len() != real {
        return Err(StepError::UnsupportedIntegral);
    }
    Ok(roots)
}

/// The first exact point in the symmetric difference of two point sets.
fn outside(first: &[Rational], second: &[Rational]) -> Option<Rational> {
    first
        .iter()
        .find(|point| !second.contains(point))
        .or_else(|| second.iter().find(|point| !first.contains(point)))
        .copied()
}

/// An exact point where a nonzero polynomial is not zero. A polynomial of
/// degree at most 16 has at most 16 zeros, so this scan always finds one.
fn witness(poly: &Polynomial) -> Result<Rational, StepError> {
    for n in 0..=32i128 {
        let at = if n == 0 {
            Rational::ZERO
        } else if n % 2 == 1 {
            Rational::from_int((n + 1) / 2)
        } else {
            Rational::from_int(-(n / 2))
        };
        let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
        if !value.is_zero() {
            return Ok(at);
        }
    }
    Err(StepError::NoCounterexample)
}

/// An exact point where a nonzero polynomial is not zero and both rational
/// functions are defined (avoiding poles of either side).
fn witness_defined(
    poly: &Polynomial,
    left: &RationalFunction,
    right: &RationalFunction,
) -> Result<Rational, StepError> {
    for n in 0..=96i128 {
        let at = if n == 0 {
            Rational::ZERO
        } else if n % 2 == 1 {
            Rational::from_int((n + 1) / 2)
        } else {
            Rational::from_int(-(n / 2))
        };
        let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
        if !value.is_zero()
            && exact_value(left, at).is_some()
            && exact_value(right, at).is_some()
        {
            return Ok(at);
        }
    }
    Err(StepError::NoCounterexample)
}

/// The exact value of a rational integrand at a point.
fn value_at(f: &RationalFunction, at: Rational) -> Result<Rational, StepError> {
    let num = f.numerator.evaluate(at).ok_or(StepError::Overflow)?;
    let den = f.denominator.evaluate(at).ok_or(StepError::Overflow)?;
    num.over(den).ok_or(StepError::Undefined)
}

/// `p(a*x + b)` by Horner, exactly.
fn compose_linear(poly: &Polynomial, a: Rational, b: Rational) -> Result<Polynomial, StepError> {
    let line = Polynomial::trimmed(vec![b, a]);
    let mut result = Polynomial::constant(Rational::ZERO);
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        result = result.mul(&line).map_err(StepError::Canon)?;
        result = result
            .add(&Polynomial::constant(poly.coeff(power)))
            .map_err(StepError::Canon)?;
    }
    Ok(result)
}

/// One exact rational constant written as text.
fn constant_of(text: &str) -> Option<Rational> {
    let expression = parse(text.trim()).ok()?;
    if expression.names_x() {
        return None;
    }
    expression.constant()
}

/// Whether a leading token is an exact `a^b` bound pair.
fn is_bound_token(token: &str) -> bool {
    let Some((lo, hi)) = token.split_once('^') else {
        return false;
    };
    constant_of(lo).is_some() && constant_of(hi).is_some()
}

/// The body of `int f dx` or `int_a^b f dx`, with any exact bounds.
fn written_integral<'a>(
    side: &'a str,
    differential: &str,
) -> Result<(Option<&'a str>, Option<&'a str>, &'a str), StepError> {
    let text = side.trim();
    let rest = text.strip_prefix("int").ok_or(StepError::IntegralForm)?;
    let rest = rest.trim_start();
    let rest = rest.strip_prefix('_').unwrap_or(rest);
    let body = rest
        .trim_end()
        .strip_suffix(differential)
        .ok_or(StepError::IntegralForm)?;
    let (bounds, body) = match body.split_once(char::is_whitespace) {
        Some((first, tail)) if is_bound_token(first) && !tail.trim().is_empty() => {
            (Some(first), tail.trim())
        }
        _ => (None, body.trim()),
    };
    if body.is_empty() {
        return Err(StepError::IntegralForm);
    }
    match bounds {
        Some(bounds) => {
            let (lo, hi) = bounds.split_once('^').ok_or(StepError::IntegralForm)?;
            Ok((Some(lo.trim()), Some(hi.trim()), body))
        }
        None => Ok((None, None, body)),
    }
}

/// The evidence for a derivative claim's exact point, when the claim names
/// values this card can show.
fn method_evidence(evidence: DerivativeEvidence) -> Option<IntegralEvidence> {
    Some(match evidence {
        DerivativeEvidence::Value { at, actual, claimed } => {
            IntegralEvidence::Method { at, actual, claimed }
        }
        DerivativeEvidence::TrigValue { at, actual, claimed } => {
            IntegralEvidence::MethodTrig {
                at,
                actual: actual.display(),
                claimed: claimed.display(),
            }
        }
        DerivativeEvidence::MixedTrigValue { at, actual, claimed } => {
            IntegralEvidence::MethodTrig { at, actual, claimed }
        }
        DerivativeEvidence::Symbolic { expected, claimed } => {
            IntegralEvidence::MethodSymbolic { expected, claimed }
        }
        // A domain-only difference is a branch question, not a false step.
        _ => return None,
    })
}

/// `by parts int f dx = A - int B dx`, or the `+` form.
fn by_parts(input: &str) -> Result<MethodCheck, StepError> {
    let rest = input
        .trim()
        .strip_prefix("by parts ")
        .ok_or(StepError::IntegralForm)?;
    let (left, right) = split_exact_equality(rest).ok_or(StepError::IntegralForm)?;
    let (lo, hi, integrand) = written_integral(left, "dx")?;
    // This form proves the indefinite rule only; a definite by-parts step is
    // a different claim about limits and stays grey.
    if lo.is_some() || hi.is_some() {
        return Err(StepError::UnsupportedIntegral);
    }
    let (term, tail, minus) = match right.rsplit_once(" - int ") {
        Some((term, tail)) => (term.trim(), tail, true),
        None => match right.rsplit_once(" + int ") {
            Some((term, tail)) => (term.trim(), tail, false),
            None => return Err(StepError::IntegralForm),
        },
    };
    let second = tail
        .trim_end()
        .strip_suffix("dx")
        .ok_or(StepError::IntegralForm)?;
    let second = second.trim();
    if term.is_empty() || second.is_empty() {
        return Err(StepError::IntegralForm);
    }
    // `A - int B dx` is the step for `f = A' - B`, and the `+` form for
    // `f = A' + B`; either way the written terms must reproduce `f`.
    let operator = if minus { "+" } else { "-" };
    let claim = format!("d/dx ({term}) = ({integrand}) {operator} ({second})");
    match derivative_claim(&claim) {
        Ok(DerivativeCheck::Right { .. }) => Ok(MethodCheck::Right),
        Ok(DerivativeCheck::Wrong { evidence }) => match method_evidence(evidence) {
            Some(evidence) => Ok(MethodCheck::Wrong { evidence }),
            None => Err(StepError::UnsupportedIntegral),
        },
        // A domain-only difference is a branch question, not a false step.
        Ok(DerivativeCheck::DomainOnly(_)) | Err(_) => Err(StepError::UnsupportedIntegral),
    }
}

/// `partial fractions R = S`.
fn partial_fractions(input: &str) -> Result<MethodCheck, StepError> {
    let rest = input
        .trim()
        .strip_prefix("partial fractions ")
        .ok_or(StepError::IntegralForm)?;
    let (left, right) = split_exact_equality(rest).ok_or(StepError::IntegralForm)?;
    let left = rational_of(left)?;
    let right = rational_of(right)?;
    // A decomposition is written with a fraction on the left; a plain value
    // has no denominator to decompose.
    if domain_polynomial(&left)?.degree().unwrap_or(0) < 1 {
        return Err(StepError::UnsupportedIntegral);
    }
    let left_roots = exact_roots(&domain_polynomial(&left)?)?;
    let right_roots = exact_roots(&domain_polynomial(&right)?)?;
    let cross = left
        .numerator
        .mul(&right.denominator)
        .map_err(StepError::Canon)?
        .sub(
            &right
                .numerator
                .mul(&left.denominator)
                .map_err(StepError::Canon)?,
        )
        .map_err(StepError::Canon)?;
    if !cross.is_zero() {
        let at = witness_defined(&cross, &left, &right)?;
        // The written decomposition is what the step claims; the fraction is
        // what it should be.
        let actual = exact_value(&right, at).ok_or(StepError::Undefined)?;
        let claimed = exact_value(&left, at).ok_or(StepError::Undefined)?;
        return Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::Method { at, actual, claimed },
        });
    }
    if let Some(at) = outside(&left_roots, &right_roots) {
        return Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::MethodDomain(at),
        });
    }
    Ok(MethodCheck::Right)
}

/// `substitution u = a*x + b in int f dx = int h du`, with optional bounds.
/// Both integrands are polynomials with rational coefficients; a rational
/// integrand needs a side condition this slice does not write, so it is grey.
fn substitution(input: &str) -> Result<MethodCheck, StepError> {
    let rest = input
        .trim()
        .strip_prefix("substitution ")
        .ok_or(StepError::IntegralForm)?;
    let (head, body) = rest.split_once(" in ").ok_or(StepError::IntegralForm)?;
    let (name, definition) = head.split_once('=').ok_or(StepError::IntegralForm)?;
    if name.trim() != "u" {
        return Err(StepError::IntegralForm);
    }
    let function = rational_of(definition)?;
    if function.denominator.degree().unwrap_or(0) > 0 || !function.exclusions.is_empty() {
        return Err(StepError::UnsupportedIntegral);
    }
    let den = function.denominator.coeff(0);
    if den.is_zero() {
        return Err(StepError::Undefined);
    }
    let linear = &function.numerator;
    if linear.degree() != Some(1) {
        return Err(StepError::UnsupportedIntegral);
    }
    let a = linear.coeff(1).over(den).ok_or(StepError::Overflow)?;
    let b = linear.coeff(0).over(den).ok_or(StepError::Overflow)?;
    if a.is_zero() {
        return Err(StepError::UnsupportedIntegral);
    }
    let (left, right) = split_exact_equality(body).ok_or(StepError::IntegralForm)?;
    let (lo, hi, integrand) = written_integral(left, "dx")?;
    let (new_lo, new_hi, transformed) = written_integral(right, "du")?;
    let original = rational_of(integrand)?;
    // In the transformed integral `u` is the only variable, so a body written
    // in `x` is a different claim and stays grey.
    if transformed.contains('x') {
        return Err(StepError::UnsupportedIntegral);
    }
    // This slice reads `u` as the single variable the parser knows.
    let read_u = transformed.replace('u', "x");
    let target = rational_of(&read_u)?;
    if original.denominator.degree() != Some(0)
        || target.denominator.degree() != Some(0)
        || !original.exclusions.is_empty()
        || !target.exclusions.is_empty()
    {
        return Err(StepError::UnsupportedIntegral);
    }
    let composed = compose_linear(&target.numerator, a, b)?;
    // `u = a*x + b` makes `du = a dx`, so the two integrands agree when
    // `h(g(x)) * a * den(f) = num(f) * den(h)` as polynomials. Both
    // denominators are constants here, and dropping them would prove a
    // step with the wrong scale.
    let scaled = composed
        .mul(&Polynomial::constant(a))
        .map_err(StepError::Canon)?;
    let left = scaled
        .mul(&original.denominator)
        .map_err(StepError::Canon)?;
    let right = original
        .numerator
        .mul(&target.denominator)
        .map_err(StepError::Canon)?;
    let difference = left.sub(&right).map_err(StepError::Canon)?;
    if !difference.is_zero() {
        let at = witness(&difference)?;
        let claimed = value_at(&original, at)?;
        let actual = scaled
            .evaluate(at)
            .and_then(|value| value.over(target.denominator.evaluate(at)?))
            .ok_or(StepError::Overflow)?;
        return Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::Method { at, actual, claimed },
        });
    }
    // A definite form also proves its limits: the written bounds must be `g`
    // of the original ones, in that order. The theorem needs no swap, since
    // both sides carry the same orientation. A number is never the same claim
    // as a family, so a half-definite step stays grey.
    if (lo, hi, new_lo, new_hi) == (None, None, None, None) {
        return Ok(MethodCheck::Right);
    }
    let (Some(lo), Some(hi), Some(new_lo), Some(new_hi)) = (lo, hi, new_lo, new_hi) else {
        return Err(StepError::UnsupportedIntegral);
    };
    let lo = constant_of(lo).ok_or(StepError::UnsupportedIntegral)?;
    let hi = constant_of(hi).ok_or(StepError::UnsupportedIntegral)?;
    let written_lo = constant_of(new_lo).ok_or(StepError::UnsupportedIntegral)?;
    let written_hi = constant_of(new_hi).ok_or(StepError::UnsupportedIntegral)?;
    let first = a
        .times(lo)
        .and_then(|value| value.plus(b))
        .ok_or(StepError::Overflow)?;
    let second = a
        .times(hi)
        .and_then(|value| value.plus(b))
        .ok_or(StepError::Overflow)?;
    let expected = (first, second);
    if (written_lo, written_hi) != expected {
        return Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::MethodBounds {
                expected_lo: expected.0,
                expected_hi: expected.1,
                written_lo,
                written_hi,
            },
        });
    }
    Ok(MethodCheck::Right)
}

/// Checks one integration-method step exactly, or refuses it.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    let text = input.trim();
    if text.starts_with("by parts ") {
        return by_parts(text);
    }
    if text.starts_with("partial fractions ") {
        return partial_fractions(text);
    }
    if text.starts_with("substitution ") {
        return substitution(text);
    }
    Err(StepError::MixedForms)
}
