use super::*;

/// Whether a line starts with derivative notation. Malformed derivative lines
/// still count: they must be refused by the derivative lane rather than fall
/// through to an algebra lane that could judge them differently.
pub fn is_derivative(input: &str) -> bool {
    derivative_parts(input).is_some()
}

/// The derivative operator and the variable it differentiates with respect to.
/// Only the first derivative is admitted. `d/dx`, `(d/dx)`, `\frac{d}{dx}` and
/// the reader's `((d)/(dx))` form are the written spellings.
pub(super) fn derivative_parts(input: &str) -> Option<(char, &str)> {
    let text = input.trim_start();
    for prefix in [
        "((d)/(dx))",
        "((d)/(d x))",
        "\\frac{d}{dx}",
        "\\frac{d}{d x}",
        "(d/dx)",
    ] {
        if let Some(rest) = text.strip_prefix(prefix) {
            return derivative_boundary(rest).then(|| ('x', rest.trim_start()));
        }
    }
    let rest = text.strip_prefix("d/d")?;
    let variable = rest.chars().next()?;
    if !variable.is_ascii_alphabetic() {
        return None;
    }
    let body = &rest[variable.len_utf8()..];
    derivative_boundary(body).then(|| (variable, body.trim_start()))
}

pub(super) fn derivative_boundary(rest: &str) -> bool {
    rest.chars()
        .next()
        .is_none_or(|c| c.is_whitespace() || "([{=".contains(c))
}

pub(super) fn derivative_parse_error(error: ParseError) -> StepError {
    match error {
        ParseError::UnsupportedVariable(_)
        | ParseError::MultipleVariables
        | ParseError::NonIntegerPower => StepError::UnsupportedDerivative,
        _ => StepError::DerivativeForm,
    }
}

pub(super) fn derivative_canon_error(error: CanonError) -> StepError {
    match error {
        CanonError::NotPolynomial => StepError::UnsupportedDerivative,
        other => StepError::Canon(other),
    }
}

/// Checks one first-derivative claim exactly. The original function must be a
/// polynomial or rational function; its derivative is computed symbolically by
/// the power, sum, product and quotient rules. The written side is compared as
/// the same rational function, and the written side must be defined everywhere
/// the original function is. Every other form is refused, never approximated.
pub fn derivative_claim(input: &str) -> Result<DerivativeCheck, StepError> {
    let (left, right) = split_exact_equality(input).ok_or(StepError::DerivativeForm)?;
    let (variable, body) = derivative_parts(left).ok_or(StepError::DerivativeForm)?;
    if variable != 'x' {
        return Err(StepError::DerivativeVariable);
    }
    if body.is_empty() {
        return Err(StepError::DerivativeForm);
    }
    let expression = parse(body).map_err(derivative_parse_error)?;
    let written = parse(right).map_err(derivative_parse_error)?;
    if needs_mixed_calculus(&expression) || needs_mixed_calculus(&written) {
        return mixed_derivative_claim(&expression, &written).map_err(|error| match error {
            StepError::UnsupportedTrig => StepError::UnsupportedDerivative,
            other => other,
        });
    }
    if expression.contains_trig() {
        return trig_derivative_claim(&expression, &written);
    }
    if expression.has_exp_log() {
        return exp_log_derivative_claim(&expression, &written);
    }
    if expression.has_special() {
        return Err(StepError::UnsupportedDerivative);
    }
    if written.has_exp_log() {
        return exp_log_derivative_claim(&expression, &written);
    }
    if written.contains_trig() || written.has_special() {
        return Err(StepError::UnsupportedDerivative);
    }
    let function = RationalFunction::from_expr(&expression).map_err(derivative_canon_error)?;
    let claimed = RationalFunction::from_expr(&written).map_err(derivative_canon_error)?;
    let derivative = function.derivative().map_err(StepError::Canon)?;
    let domain = derivative_domain(&function);
    let a = derivative
        .numerator
        .mul(&claimed.denominator)
        .map_err(StepError::Canon)?;
    let b = claimed
        .numerator
        .mul(&derivative.denominator)
        .map_err(StepError::Canon)?;
    let difference = a.sub(&b).map_err(StepError::Canon)?;
    if !difference.is_zero() {
        let at = identity_point(&difference, &derivative, &claimed)?;
        let actual = exact_value(&derivative, at).ok_or(StepError::Undefined)?;
        let shown = exact_value(&claimed, at).ok_or(StepError::Undefined)?;
        return Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Value {
                at,
                actual,
                claimed: shown,
            },
        });
    }
    if let Some(at) = derivative_missing_domain(&derivative, &claimed)? {
        return Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Domain { at },
        });
    }
    Ok(DerivativeCheck::Right { domain })
}

impl RationalFunction {
    /// The first derivative by the exact quotient rule. The derivative has the
    /// same written exclusions as the original function, so a hole is never
    /// silently widened by differentiation.
    pub(super) fn derivative(&self) -> Result<Self, CanonError> {
        let numerator = self
            .numerator
            .derivative()?
            .mul(&self.denominator)?
            .sub(&self.numerator.mul(&self.denominator.derivative()?)?)?;
        let denominator = self.denominator.mul(&self.denominator)?;
        Ok(RationalFunction {
            numerator,
            denominator,
            exclusions: self.exclusions.clone(),
        })
    }
}

pub(super) fn exact_value(function: &RationalFunction, at: Rational) -> Option<Rational> {
    let numerator = function.numerator.evaluate(at)?;
    let denominator = function.denominator.evaluate(at)?;
    if denominator.is_zero() {
        return None;
    }
    numerator.over(denominator)
}

pub(super) fn domain_restrictions(function: &RationalFunction) -> Vec<&Polynomial> {
    let mut restrictions = Vec::new();
    if function.denominator.degree().unwrap_or(0) > 0 {
        restrictions.push(&function.denominator);
    }
    for exclusion in &function.exclusions {
        if exclusion.degree().unwrap_or(0) > 0 {
            restrictions.push(exclusion);
        }
    }
    restrictions
}

/// The original function's written domain, when it can be listed exactly with
/// rational points. A restriction with any irrational real root is `Unlisted`:
/// the domain is still tracked for the proof, but not guessed into a list.
pub(super) fn derivative_domain(function: &RationalFunction) -> DerivativeDomain {
    let mut points = Vec::new();
    let mut unlisted = false;
    for restriction in domain_restrictions(function) {
        let squarefree = match restriction.squarefree() {
            Ok(poly) => poly,
            Err(_) => {
                unlisted = true;
                continue;
            }
        };
        let real = match squarefree.real_roots() {
            Ok(count) => count,
            Err(_) => {
                unlisted = true;
                continue;
            }
        };
        let mut roots = match rational_roots(&squarefree) {
            Ok(roots) => roots,
            Err(_) => {
                unlisted = true;
                continue;
            }
        };
        if real > roots.len() {
            unlisted = true;
        }
        points.append(&mut roots);
    }
    if unlisted {
        return DerivativeDomain::Unlisted;
    }
    if points.is_empty() {
        return DerivativeDomain::AllReals;
    }
    if sort_rationals(&mut points).is_err() {
        return DerivativeDomain::Unlisted;
    }
    points.dedup();
    DerivativeDomain::Excludes(points)
}

/// A rational point where the written side is undefined but the original
/// function is defined. If the only such points are irrational, refuse rather
/// than claim the written side is correct.
pub(super) fn derivative_missing_domain(
    derivative: &RationalFunction,
    claimed: &RationalFunction,
) -> Result<Option<Rational>, StepError> {
    let domain = domain_restrictions(derivative);
    let mut uncertain = false;
    for restriction in domain_restrictions(claimed) {
        if covers_real_roots(restriction, &domain)? {
            continue;
        }
        match missing_point(restriction, derivative) {
            Ok(Some(at)) => return Ok(Some(at)),
            Ok(None) => {}
            Err(StepError::NoRationalRoots) => uncertain = true,
            Err(error) => return Err(error),
        }
    }
    if uncertain {
        Err(StepError::NoRationalRoots)
    } else {
        Ok(None)
    }
}

/// Whether every real root of `restriction` is also excluded by the original
/// function's written domain. Exact gcds remove covered roots; a nonconstant
/// remainder with no real roots adds no missing point.
pub(super) fn covers_real_roots(
    restriction: &Polynomial,
    domain: &[&Polynomial],
) -> Result<bool, StepError> {
    let mut remaining = restriction.squarefree().map_err(StepError::Canon)?;
    if remaining.degree().unwrap_or(0) < 1 {
        return Ok(true);
    }
    for known in domain {
        let known = known.squarefree().map_err(StepError::Canon)?;
        let common = remaining.gcd_poly(&known).map_err(StepError::Canon)?;
        if common.degree().unwrap_or(0) < 1 {
            continue;
        }
        remaining = remaining.div_exact(&common).map_err(StepError::Canon)?;
        if remaining.degree().unwrap_or(0) < 1 {
            return Ok(true);
        }
    }
    Ok(remaining.real_roots().map_err(StepError::Canon)? == 0)
}
