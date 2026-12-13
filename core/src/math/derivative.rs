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
    if let Some(result) = ftc_derivative_claim(body, right) {
        return result;
    }
    let expression = parse(body).map_err(derivative_parse_error)?;
    let written = parse(right).map_err(derivative_parse_error)?;
    derivative_claim_exprs(&expression, &written)
}

/// The shared core of `derivative_claim`, over already-parsed sides. The
/// fundamental-theorem lane and definite-integral verification call it with
/// constructed expressions. Refusal (`Err`) is grey, never a wrong verdict.
pub(super) fn derivative_claim_exprs(
    expression: &Expr,
    written: &Expr,
) -> Result<DerivativeCheck, StepError> {
    if let Some(result) = fractional_power_derivative(expression, written) {
        return result;
    }
    if let Some(result) = variable_exponent_derivative(expression, written) {
        return result;
    }
    if let Some(result) = composite_trig_derivative(expression, written) {
        return result;
    }
    if let Some(result) = log_abs_trig_derivative(expression, written) {
        return result;
    }
    if needs_mixed_calculus(expression) || needs_mixed_calculus(written) {
        return mixed_derivative_claim(expression, written).map_err(|error| match error {
            StepError::UnsupportedTrig => StepError::UnsupportedDerivative,
            other => other,
        });
    }
    if expression.contains_trig() {
        return trig_derivative_claim(expression, written);
    }
    if expression.has_exp_log() {
        return exp_log_derivative_claim(expression, written);
    }
    if expression.has_special() {
        return Err(StepError::UnsupportedDerivative);
    }
    if written.has_exp_log() {
        return exp_log_derivative_claim(expression, written);
    }
    if written.contains_trig() || written.has_special() {
        return Err(StepError::UnsupportedDerivative);
    }
    let function = RationalFunction::from_expr(expression).map_err(derivative_canon_error)?;
    let claimed = RationalFunction::from_expr(written).map_err(derivative_canon_error)?;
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

/// The factors of a product, left to right. A negation stays a factor.
pub(super) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(a, b) => {
            flatten_mul(a, out);
            flatten_mul(b, out);
        }
        Expr::Neg(inner) => {
            out.push(inner);
        }
        _ => out.push(expr),
    }
}

pub(super) fn rebuild_mul(factors: &[Expr]) -> Expr {
    let mut iter = factors.iter();
    let first = iter.next().cloned().unwrap_or(Expr::Number(Rational::ONE));
    iter.fold(first, |acc, factor| {
        Expr::Mul(Box::new(acc), Box::new(factor.clone()))
    })
}

/// Exact equality of rational functions by cross-multiplication.
pub(super) fn ratfunc_eq(a: &RationalFunction, b: &RationalFunction) -> bool {
    match (
        a.numerator.mul(&b.denominator),
        b.numerator.mul(&a.denominator),
    ) {
        (Ok(left), Ok(right)) => left == right,
        _ => false,
    }
}

/// One side as `R(x) * g(x)^r` with `R` rational, `g` a polynomial and a
/// single fractional exponent `r` (denominator other than 1). Written
/// fractional powers parse as `Exp(g, r)`; half powers keep the square
/// root form and never reach here.
fn frac_decompose(expr: &Expr) -> Option<(RationalFunction, Polynomial, Rational)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut rational = RationalFunction::from_expr(&Expr::Number(Rational::ONE)).ok()?;
    let mut base: Option<Polynomial> = None;
    let mut power = Rational::ZERO;
    let mut saw_fraction = false;
    for factor in factors {
        match factor {
            Expr::Exp(g, exponent) => {
                let value = exponent.constant()?;
                let poly = Polynomial::from_expr(g).ok()?;
                if value.denom() == 1 {
                    return None;
                }
                saw_fraction = true;
                match &base {
                    None => base = Some(poly),
                    Some(existing) if *existing == poly => {}
                    Some(_) => return None,
                }
                power = power.plus(value)?;
            }
            Expr::Sqrt(g) => {
                // `x^(3/2)` is written `x*sqrt(x)`: the square root is a
                // fractional factor of its radicand, the integer part
                // staying in the rational factor.
                let poly = Polynomial::from_expr(g).ok()?;
                saw_fraction = true;
                match &base {
                    None => base = Some(poly),
                    Some(existing) if *existing == poly => {}
                    Some(_) => return None,
                }
                power = power.plus(Rational::new(1, 2)?)?;
            }
            _ => {
                let part = RationalFunction::from_expr(factor).ok()?;
                rational = rational.mul(&part).ok()?;
            }
        }
    }
    if !saw_fraction || power.denom() == 1 {
        return None;
    }
    Some((rational, base?, power))
}

/// The domain of `R(x) * g(x)^r` when the fractional power is real: an
/// even denominator restricts to `g >= 0` (unlisted), a negative power
/// excludes the roots of `g`, and a positive odd-denominator power adds
/// no restriction.
fn frac_domain(
    rational: &RationalFunction,
    g: &Polynomial,
    power: Rational,
) -> DerivativeDomain {
    if power.denom() % 2 == 0 {
        return DerivativeDomain::Unlisted;
    }
    let base_domain = derivative_domain(rational);
    if power.numer() > 0 {
        return base_domain;
    }
    let mut points = match base_domain {
        DerivativeDomain::AllReals => Vec::new(),
        DerivativeDomain::Excludes(points) => points,
        DerivativeDomain::Unlisted => return DerivativeDomain::Unlisted,
    };
    let squarefree = match g.squarefree() {
        Ok(poly) => poly,
        Err(_) => return DerivativeDomain::Unlisted,
    };
    if squarefree.real_roots().unwrap_or(0) > 0 {
        let roots = match rational_roots(&squarefree) {
            Ok(roots) => roots,
            Err(_) => return DerivativeDomain::Unlisted,
        };
        if roots.len() != squarefree.real_roots().unwrap_or(0) {
            return DerivativeDomain::Unlisted;
        }
        points.extend(roots);
    }
    if sort_rationals(&mut points).is_err() {
        return DerivativeDomain::Unlisted;
    }
    points.dedup();
    if points.is_empty() {
        DerivativeDomain::AllReals
    } else {
        DerivativeDomain::Excludes(points)
    }
}

fn frac_value(
    rational: &RationalFunction,
    g: &Polynomial,
    power: Rational,
    at: Rational,
) -> Option<Rational> {
    let gv = g.evaluate(at)?;
    let factor = rational_power(gv, power)?;
    exact_value(rational, at)?.times(factor)
}

/// `d/dx (R * g^r) = (R' + r R g'/g) * g^r` for one fractional power. A
/// mismatch is red only at an exact point where both fractional powers
/// are rational (a perfect-power point); otherwise grey.
fn fractional_power_derivative(
    expression: &Expr,
    written: &Expr,
) -> Option<Result<DerivativeCheck, StepError>> {
    let (rational, g, power) = frac_decompose(expression)?;
    let (claimed_rational, claimed_g, claimed_power) = frac_decompose(written)?;
    let g_prime = g.derivative().ok()?;
    // The expected rational coefficient A = R' + r * R * g'/g.
    let g_div = RationalFunction {
        numerator: g_prime.clone(),
        denominator: g.clone(),
        exclusions: Vec::new(),
    };
    let expected_rational = rational
        .derivative()
        .ok()?
        .add(&rational.mul(&g_div).ok()?.scale_number(power).ok()?, false)
        .ok()?;

    // The written side may carry a shifted exponent: A*g^r equals
    // R2*g^r2 exactly when R2 = A*g^(r-r2), which needs an integer shift.
    let shift = power.minus(claimed_power);
    let shifted_expected = shift
        .and_then(|value| {
            if value.denom() == 1 {
                let by = i32::try_from(value.numer()).ok()?;
                let g_function = RationalFunction {
                    numerator: g.clone(),
                    denominator: Polynomial::constant(Rational::ONE),
                    exclusions: Vec::new(),
                };
                expected_rational.mul(&g_function.pow(by).ok()?).ok()
            } else {
                None
            }
        })
        .unwrap_or_else(|| expected_rational.clone());
    let same_shape = claimed_g == g
        && shift.is_some_and(|value| value.denom() == 1);
    let same_coefficient = ratfunc_eq(&claimed_rational, &shifted_expected);
    if same_shape && same_coefficient {
        // The written side must be defined wherever the derivative is,
        // apart from the shared fractional-power factor itself.
        if let Ok(Some(at)) = derivative_missing_domain(&shifted_expected, &claimed_rational) {
            let g_at_zero = power.numer() < 0
                && g.evaluate(at).is_some_and(|value| value.is_zero());
            if !g_at_zero {
                return Some(Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Domain { at },
                }));
            }
            return Some(Err(StepError::UnsupportedDerivative));
        }
        return Some(Ok(DerivativeCheck::Right {
            domain: frac_domain(&rational, &g, power),
        }));
    }

    // Red needs an exact rational witness point.
    let mut points = vec![
        Rational::ZERO,
        Rational::ONE,
        Rational::new(-1, 1)?,
        Rational::from_int(2),
        Rational::new(-2, 1)?,
        Rational::new(1, 2)?,
        Rational::new(-1, 2)?,
    ];
    if let Ok(roots) = rational_roots(&g) {
        points.extend(roots);
    }
    let denom_q = power.denom();
    if denom_q > 1 && denom_q <= 6 {
        for base in [2i128, 3] {
            if let Some(root) = Rational::from_int(base).pow(i32::try_from(denom_q).ok()?) {
                points.push(root);
                points.push(root);
                if let Some(inv) = Rational::ONE.over(root) {
                    points.push(inv);
                    points.push(inv.negated()?);
                }
            }
        }
    }
    for at in points {
        let actual = frac_value(&expected_rational, &g, power, at);
        let shown = frac_value(&claimed_rational, &claimed_g, claimed_power, at);
        if let (Some(actual), Some(shown)) = (actual, shown) {
            if actual != shown {
                return Some(Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Value { at, actual, claimed: shown },
                }));
            }
        }
    }
    Some(Err(StepError::UnsupportedDerivative))
}

impl RationalFunction {
    pub(super) fn scale_number(&self, factor: Rational) -> Result<Self, CanonError> {
        Ok(RationalFunction {
            numerator: self.numerator.mul(&Polynomial::constant(factor))?,
            denominator: self.denominator.clone(),
            exclusions: self.exclusions.clone(),
        })
    }
}

/// One side split at its single nonconstant written exponent: the base
/// and exponent expressions, and every other factor unchanged.
fn var_exp_decompose(expr: &Expr) -> Option<(Expr, Expr, Vec<Expr>)> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut found: Option<usize> = None;
    for (index, factor) in factors.iter().enumerate() {
        if let Expr::Exp(base, exponent) = factor {
            if exponent.constant().is_some() {
                continue;
            }
            if found.is_some() {
                return None;
            }
            if Polynomial::from_expr(base).is_err() && RationalFunction::from_expr(base).is_err() {
                return None;
            }
            found = Some(index);
        }
    }
    let at = found?;
    let Expr::Exp(base, exponent) = factors[at] else {
        return None;
    };
    let rest: Vec<Expr> = factors
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != at)
        .map(|(_, factor)| (*factor).clone())
        .collect();
    Some(((**base).clone(), (**exponent).clone(), rest))
}

fn ratfunc_zero() -> RationalFunction {
    RationalFunction::constant(Rational::ZERO)
}

fn ratfunc_is_zero(function: &RationalFunction) -> bool {
    function.numerator.is_zero()
}

/// Splits an expression into `A + B * ln(g)` with rational `A` and `B`,
/// distributing over sums and products. A squared logarithm refuses.
fn ln_split(
    expr: &Expr,
    g_rational: &RationalFunction,
) -> Option<(RationalFunction, RationalFunction)> {
    match expr {
        Expr::Add(a, b) => {
            let (a1, b1) = ln_split(a, g_rational)?;
            let (a2, b2) = ln_split(b, g_rational)?;
            Some((
                a1.add(&a2, false).ok()?,
                b1.add(&b2, false).ok()?,
            ))
        }
        Expr::Sub(a, b) => {
            let (a1, b1) = ln_split(a, g_rational)?;
            let (a2, b2) = ln_split(b, g_rational)?;
            Some((
                a1.add(&a2, true).ok()?,
                b1.add(&b2, true).ok()?,
            ))
        }
        Expr::Neg(inner) => {
            let (a, b) = ln_split(inner, g_rational)?;
            Some((
                a.scale_number(Rational::new(-1, 1)?).ok()?,
                b.scale_number(Rational::new(-1, 1)?).ok()?,
            ))
        }
        Expr::Mul(a, b) => {
            let (a1, b1) = ln_split(a, g_rational)?;
            let (a2, b2) = ln_split(b, g_rational)?;
            if !ratfunc_is_zero(&b1) && !ratfunc_is_zero(&b2) {
                return None;
            }
            Some((
                a1.mul(&a2).ok()?,
                a1.mul(&b2).ok()?.add(&a2.mul(&b1).ok()?, false).ok()?,
            ))
        }
        Expr::Pow(inner, 1) => ln_split(inner, g_rational),
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            let arg_rational = RationalFunction::from_expr(arg).ok()?;
            if ratfunc_eq(&arg_rational, g_rational) {
                Some((ratfunc_zero(), RationalFunction::constant(Rational::ONE)))
            } else {
                None
            }
        }
        _ => {
            let rational = RationalFunction::from_expr(expr).ok()?;
            Some((rational, ratfunc_zero()))
        }
    }
}

/// `d/dx (R * g^h) = g^h * ((R' + R h g'/g) + (R h') * ln g)` by the
/// logarithmic rule, whenever both sides carry the same written
/// exponent. Red is proved at an exact point with `g = 1` (so `g^h = 1`
/// and `ln g = 0` are rational); `x^x` at `x = 1` is the model case.
fn variable_exponent_derivative(
    expression: &Expr,
    written: &Expr,
) -> Option<Result<DerivativeCheck, StepError>> {
    if !matches!(expression, Expr::Exp(..)) && !matches!(written, Expr::Exp(..)) {
        return None;
    }
    let (g_expr, h_expr, body_rest) = var_exp_decompose(expression)?;
    // A constant base belongs to the exponential lane, which reports the
    // all-reals domain; only a base that moves with x needs this lane.
    if !expr_uses_x(&g_expr) {
        return None;
    }
    let g_rational = RationalFunction::from_expr(&g_expr).ok()?;
    let h_rational = RationalFunction::from_expr(&h_expr).ok()?;
    let rational = RationalFunction::from_expr(&rebuild_mul(&body_rest)).ok()?;
    let (claimed_g, claimed_h, rest) = var_exp_decompose(written)?;
    if claimed_g != g_expr || claimed_h != h_expr {
        return None;
    }
    let claimed_factor = rebuild_mul(&rest);
    let (claimed_a, claimed_b) = ln_split(&claimed_factor, &g_rational)?;

    // A0 = R' + R * h * g'/g, B0 = R * h', with g' the rational
    // derivative of g itself (not only of its numerator).
    let g_prime = g_rational.derivative().ok()?;
    let g_reciprocal = RationalFunction {
        numerator: g_rational.denominator.clone(),
        denominator: g_rational.numerator.clone(),
        exclusions: g_rational.exclusions.clone(),
    };
    let expected_a = rational
        .derivative()
        .ok()?
        .add(
            &rational
                .mul(&h_rational)
                .ok()?
                .mul(&g_prime)
                .ok()?
                .mul(&g_reciprocal)
                .ok()?,
            false,
        )
        .ok()?;
    let expected_b = rational.mul(&h_rational.derivative().ok()?).ok()?;

    if ratfunc_eq(&claimed_a, &expected_a) && ratfunc_eq(&claimed_b, &expected_b) {
        // The written rational parts must be defined wherever the
        // expected derivative is, at points where `g > 0`.
        for (expected, claimed) in [(&expected_a, &claimed_a), (&expected_b, &claimed_b)] {
            if let Ok(Some(at)) = derivative_missing_domain(expected, claimed) {
                let positive = exact_value(&g_rational, at)
                    .is_some_and(|value| value.numer() > 0);
                if !positive {
                    return Some(Err(StepError::UnsupportedDerivative));
                }
                return Some(Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Domain { at },
                }));
            }
        }
        return Some(Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted,
        }));
    }

    // Witness points with g(at) = 1: both values are then rational.
    let mut points = vec![
        Rational::ZERO,
        Rational::ONE,
        Rational::new(-1, 1)?,
        Rational::from_int(2),
        Rational::new(1, 2)?,
        Rational::new(3, 2)?,
    ];
    // Roots of g - 1.
    let shifted = {
        let diff = g_rational.add(&RationalFunction::from_expr(&Expr::Number(Rational::ONE)).ok()?, true).ok()?;
        diff.numerator.clone()
    };
    if let Ok(roots) = rational_roots(&shifted) {
        points.extend(roots);
    }
    for at in points {
        let Some(g_at) = exact_value(&g_rational, at) else {
            continue;
        };
        if g_at != Rational::ONE {
            continue;
        }
        let Some(actual) = exact_value(&expected_a, at) else {
            continue;
        };
        let Some(shown) = exact_value(&claimed_a, at) else {
            continue;
        };
        if actual != shown {
            return Some(Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::Value { at, actual, claimed: shown },
            }));
        }
    }
    Some(Err(StepError::UnsupportedDerivative))
}

/// The six direct trigonometric heads, for factor-shape work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TrigHead {
    Sin,
    Cos,
    Tan,
    Sec,
    Csc,
    Cot,
}

fn trig_head_of(expr: &Expr) -> Option<(TrigHead, &Expr)> {
    match expr {
        Expr::Sin(arg) => Some((TrigHead::Sin, arg)),
        Expr::Cos(arg) => Some((TrigHead::Cos, arg)),
        Expr::Tan(arg) => Some((TrigHead::Tan, arg)),
        Expr::Sec(arg) => Some((TrigHead::Sec, arg)),
        Expr::Csc(arg) => Some((TrigHead::Csc, arg)),
        Expr::Cot(arg) => Some((TrigHead::Cot, arg)),
        _ => None,
    }
}

fn trig_expr(head: TrigHead, arg: Expr) -> Expr {
    match head {
        TrigHead::Sin => Expr::Sin(Box::new(arg)),
        TrigHead::Cos => Expr::Cos(Box::new(arg)),
        TrigHead::Tan => Expr::Tan(Box::new(arg)),
        TrigHead::Sec => Expr::Sec(Box::new(arg)),
        TrigHead::Csc => Expr::Csc(Box::new(arg)),
        TrigHead::Cot => Expr::Cot(Box::new(arg)),
    }
}

/// The derivative factor of `head(arg)` with respect to its argument, as a
/// written expression. The chain factor is multiplied in by the caller.
fn trig_deriv_factor(head: TrigHead, arg: &Expr) -> Expr {
    let a = arg.clone();
    match head {
        TrigHead::Sin => trig_expr(TrigHead::Cos, a),
        TrigHead::Cos => Expr::Neg(Box::new(trig_expr(TrigHead::Sin, a))),
        TrigHead::Tan => Expr::Pow(Box::new(trig_expr(TrigHead::Sec, a)), 2),
        TrigHead::Sec => Expr::Mul(
            Box::new(trig_expr(TrigHead::Sec, a.clone())),
            Box::new(trig_expr(TrigHead::Tan, a)),
        ),
        TrigHead::Csc => Expr::Neg(Box::new(Expr::Mul(
            Box::new(trig_expr(TrigHead::Csc, a.clone())),
            Box::new(trig_expr(TrigHead::Cot, a)),
        ))),
        TrigHead::Cot => Expr::Div(
            Box::new(Expr::Number(Rational::ONE)),
            Box::new(Expr::Pow(Box::new(trig_expr(TrigHead::Csc, a)), 2)),
        ),
    }
}

fn rf_to_expr(function: &RationalFunction) -> Expr {
    Expr::Div(
        Box::new(poly_term_expr(&function.numerator)),
        Box::new(poly_term_expr(&function.denominator)),
    )
}

/// A polynomial as a sum of coefficient times power terms.
pub(super) fn poly_term_expr(poly: &Polynomial) -> Expr {
    let degree = poly.degree().unwrap_or(0);
    let mut out: Option<Expr> = None;
    for power in 0..=degree {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let magnitude = coeff.abs_value().unwrap_or(coeff);
        let term = if power == 0 {
            Expr::Number(magnitude)
        } else if power == 1 {
            if magnitude == Rational::ONE {
                Expr::X
            } else {
                Expr::Mul(Box::new(Expr::Number(magnitude)), Box::new(Expr::X))
            }
        } else if magnitude == Rational::ONE {
            Expr::Pow(
                Box::new(Expr::X),
                i32::try_from(power).unwrap_or(i32::MAX),
            )
        } else {
            Expr::Mul(
                Box::new(Expr::Number(magnitude)),
                Box::new(Expr::Pow(
                    Box::new(Expr::X),
                    i32::try_from(power).unwrap_or(i32::MAX),
                )),
            )
        };
        out = Some(match out {
            None => {
                if coeff.numer() < 0 {
                    Expr::Neg(Box::new(term))
                } else {
                    term
                }
            }
            Some(acc) => {
                if coeff.numer() < 0 {
                    Expr::Sub(Box::new(acc), Box::new(term))
                } else {
                    Expr::Add(Box::new(acc), Box::new(term))
                }
            }
        });
    }
    out.unwrap_or(Expr::Number(Rational::ZERO))
}

/// Collects one product-form expression into a rational part and raw
/// trigonometric factors `(head, argument, signed power)`. `sign` is `+1`
/// in a numerator and `-1` inside a denominator. Returns `false` on any
/// factor outside that shape.
fn collect_factors(
    expr: &Expr,
    sign: i64,
    rational: &mut RationalFunction,
    trigs: &mut Vec<(TrigHead, Expr, i64)>,
) -> bool {
    match expr {
        Expr::Mul(a, b) => {
            collect_factors(a, sign, rational, trigs)
                && collect_factors(b, sign, rational, trigs)
        }
        Expr::Div(a, b) => {
            collect_factors(a, sign, rational, trigs)
                && collect_factors(b, -sign, rational, trigs)
        }
        Expr::Neg(inner) => {
            let Ok(negated) = rational.mul(&RationalFunction::constant(Rational::new(-1, 1).unwrap_or(Rational::ZERO))) else {
                return false;
            };
            *rational = negated;
            collect_factors(inner, sign, rational, trigs)
        }
        Expr::Pow(base, by) => {
            if let Some((head, arg)) = trig_head_of(base) {
                let by = i64::from(*by);
                let Some(power) = sign.checked_mul(by) else {
                    return false;
                };
                trigs.push((head, arg.clone(), power));
                true
            } else if let Ok(part) = RationalFunction::from_expr(expr) {
                combine_rational(rational, &part, sign)
            } else {
                false
            }
        }
        _ => {
            if let Some((head, arg)) = trig_head_of(expr) {
                trigs.push((head, arg.clone(), sign));
                true
            } else if let Ok(part) = RationalFunction::from_expr(expr) {
                combine_rational(rational, &part, sign)
            } else {
                false
            }
        }
    }
}

fn combine_rational(
    rational: &mut RationalFunction,
    part: &RationalFunction,
    sign: i64,
) -> bool {
    let combined = if sign >= 0 {
        rational.mul(part)
    } else {
        rational.div(part)
    };
    match combined {
        Ok(next) => {
            *rational = next;
            true
        }
        Err(_) => false,
    }
}

/// One product form reduced to a rational part times powers of `sin(arg)`
/// and `cos(arg)` for a single argument. `tan`, `cot`, `sec` and `csc`
/// factors are rewritten through those two, which holds exactly wherever
/// either side is written.
#[derive(Clone)]
struct FactorForm {
    rational: RationalFunction,
    sin_pow: i64,
    cos_pow: i64,
    arg: Option<Expr>,
}

fn factor_form(expr: &Expr) -> Option<FactorForm> {
    let mut rational = RationalFunction::constant(Rational::ONE);
    let mut trigs: Vec<(TrigHead, Expr, i64)> = Vec::new();
    if !collect_factors(expr, 1, &mut rational, &mut trigs) {
        return None;
    }
    let mut form = FactorForm {
        rational,
        sin_pow: 0,
        cos_pow: 0,
        arg: None,
    };
    for (head, arg, power) in trigs {
        if let Some(seen) = &form.arg {
            if seen != &arg {
                return None;
            }
        } else {
            form.arg = Some(arg);
        }
        match head {
            TrigHead::Sin => form.sin_pow += power,
            TrigHead::Cos => form.cos_pow += power,
            TrigHead::Tan => {
                form.sin_pow += power;
                form.cos_pow -= power;
            }
            TrigHead::Cot => {
                form.sin_pow -= power;
                form.cos_pow += power;
            }
            TrigHead::Sec => form.cos_pow -= power,
            TrigHead::Csc => form.sin_pow -= power,
        }
    }
    Some(form)
}

fn factor_forms_equal(left: &FactorForm, right: &FactorForm) -> bool {
    left.sin_pow == right.sin_pow
        && left.cos_pow == right.cos_pow
        && ratfunc_eq(&left.rational, &right.rational)
}

/// Replaces every variable node by `replacement`. The tree is already
/// depth-bounded by the parser, and constructed expressions here stay
/// shallow, so plain recursion cannot run away.
pub(super) fn subst_x(expr: &Expr, replacement: &Expr) -> Expr {
    match expr {
        Expr::X => replacement.clone(),
        Expr::Number(_) | Expr::E | Expr::Pi => expr.clone(),
        Expr::Neg(inner) => Expr::Neg(Box::new(subst_x(inner, replacement))),
        Expr::Add(a, b) => Expr::Add(Box::new(subst_x(a, replacement)), Box::new(subst_x(b, replacement))),
        Expr::Sub(a, b) => Expr::Sub(Box::new(subst_x(a, replacement)), Box::new(subst_x(b, replacement))),
        Expr::Mul(a, b) => Expr::Mul(Box::new(subst_x(a, replacement)), Box::new(subst_x(b, replacement))),
        Expr::Div(a, b) => Expr::Div(Box::new(subst_x(a, replacement)), Box::new(subst_x(b, replacement))),
        Expr::Pow(base, by) => Expr::Pow(Box::new(subst_x(base, replacement)), *by),
        Expr::Exp(base, by) => Expr::Exp(
            Box::new(subst_x(base, replacement)),
            Box::new(subst_x(by, replacement)),
        ),
        Expr::Log { base, arg } => Expr::Log {
            base: Box::new(subst_x(base, replacement)),
            arg: Box::new(subst_x(arg, replacement)),
        },
        Expr::Sqrt(inner) => Expr::Sqrt(Box::new(subst_x(inner, replacement))),
        Expr::Abs(inner) => Expr::Abs(Box::new(subst_x(inner, replacement))),
        Expr::Sin(arg) => Expr::Sin(Box::new(subst_x(arg, replacement))),
        Expr::Cos(arg) => Expr::Cos(Box::new(subst_x(arg, replacement))),
        Expr::Tan(arg) => Expr::Tan(Box::new(subst_x(arg, replacement))),
        Expr::Sec(arg) => Expr::Sec(Box::new(subst_x(arg, replacement))),
        Expr::Csc(arg) => Expr::Csc(Box::new(subst_x(arg, replacement))),
        Expr::Cot(arg) => Expr::Cot(Box::new(subst_x(arg, replacement))),
        Expr::Asin(arg) => Expr::Asin(Box::new(subst_x(arg, replacement))),
        Expr::Acos(arg) => Expr::Acos(Box::new(subst_x(arg, replacement))),
        Expr::Atan(arg) => Expr::Atan(Box::new(subst_x(arg, replacement))),
        Expr::Angle(inner, unit) => {
            Expr::Angle(Box::new(subst_x(inner, replacement)), *unit)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum ConstEval {
    Value(Rational),
    Undefined,
    Unsupported,
}

/// Exact rational evaluation of a constant expression. Trigonometric
/// values are known only at argument zero, the one rational point whose
/// exact value is elementary; anything else is unsupported, never
/// approximated.
fn eval_const(expr: &Expr) -> ConstEval {
    match expr {
        Expr::Number(value) => ConstEval::Value(*value),
        Expr::Neg(inner) => match eval_const(inner) {
            ConstEval::Value(value) => match value.negated() {
                Some(next) => ConstEval::Value(next),
                None => ConstEval::Unsupported,
            },
            other => other,
        },
        Expr::Add(a, b) => eval_pair(a, b, |x, y| x.plus(y)),
        Expr::Sub(a, b) => eval_pair(a, b, |x, y| x.minus(y)),
        Expr::Mul(a, b) => eval_pair(a, b, |x, y| x.times(y)),
        Expr::Div(a, b) => match (eval_const(a), eval_const(b)) {
            (ConstEval::Value(x), ConstEval::Value(y)) => {
                if y.is_zero() {
                    ConstEval::Undefined
                } else {
                    match x.over(y) {
                        Some(next) => ConstEval::Value(next),
                        None => ConstEval::Unsupported,
                    }
                }
            }
            (ConstEval::Undefined, _) | (_, ConstEval::Undefined) => ConstEval::Undefined,
            _ => ConstEval::Unsupported,
        },
        Expr::Abs(inner) => match eval_const(inner) {
            ConstEval::Value(value) => match value.abs_value() {
                Some(next) => ConstEval::Value(next),
                None => ConstEval::Unsupported,
            },
            other => other,
        },
        Expr::Pow(base, by) => match eval_const(base) {
            ConstEval::Value(value) => {
                if value.is_zero() && *by < 0 {
                    ConstEval::Undefined
                } else {
                    match value.pow(*by) {
                        Some(next) => ConstEval::Value(next),
                        None => ConstEval::Unsupported,
                    }
                }
            }
            other => other,
        },
        Expr::Sqrt(inner) => match eval_const(inner) {
            ConstEval::Value(value) => {
                if value.numer() < 0 {
                    ConstEval::Undefined
                } else {
                    match positive_exact_sqrt(value) {
                        Some(next) => ConstEval::Value(next),
                        None => ConstEval::Unsupported,
                    }
                }
            }
            other => other,
        },
        Expr::Sin(arg) | Expr::Cos(arg) | Expr::Tan(arg) | Expr::Sec(arg)
        | Expr::Csc(arg) | Expr::Cot(arg) => match eval_const(arg) {
            ConstEval::Value(value) if value.is_zero() => match expr {
                Expr::Sin(_) | Expr::Tan(_) => ConstEval::Value(Rational::ZERO),
                Expr::Cos(_) | Expr::Sec(_) => ConstEval::Value(Rational::ONE),
                _ => ConstEval::Undefined,
            },
            ConstEval::Value(_) => ConstEval::Unsupported,
            other => other,
        },
        Expr::X | Expr::E | Expr::Pi | Expr::Exp(..) | Expr::Log { .. }
        | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) | Expr::Angle(_, _) => {
            ConstEval::Unsupported
        }
    }
}

fn eval_pair(
    a: &Expr,
    b: &Expr,
    op: impl Fn(Rational, Rational) -> Option<Rational>,
) -> ConstEval {
    match (eval_const(a), eval_const(b)) {
        (ConstEval::Value(x), ConstEval::Value(y)) => match op(x, y) {
            Some(next) => ConstEval::Value(next),
            None => ConstEval::Unsupported,
        },
        (ConstEval::Undefined, _) | (_, ConstEval::Undefined) => ConstEval::Undefined,
        _ => ConstEval::Unsupported,
    }
}

/// An exact rational square root of a nonnegative rational, when both
/// parts are perfect squares.
fn positive_exact_sqrt(value: Rational) -> Option<Rational> {
    let num_root = integer_sqrt(value.numer())?;
    if num_root.checked_mul(num_root)? != value.numer() {
        return None;
    }
    let den_root = integer_sqrt(value.denom())?;
    if den_root.checked_mul(den_root)? != value.denom() {
        return None;
    }
    Rational::new(num_root, den_root)
}

fn integer_sqrt(value: i128) -> Option<i128> {
    if value < 0 {
        return None;
    }
    let mut root = (value as f64).sqrt() as i128;
    while root > 0 && root.checked_mul(root).is_some_and(|v| v > value) {
        root -= 1;
    }
    while (root + 1).checked_mul(root + 1).is_some_and(|v| v <= value) {
        root += 1;
    }
    Some(root)
}

/// Sample rational points for exact witness searches, extended with the
/// rational roots of caller-supplied polynomials.
fn witness_points(extra_polys: &[&Polynomial]) -> Vec<Rational> {
    let mut points = vec![
        Rational::ZERO,
        Rational::ONE,
        Rational::new(-1, 1).unwrap_or(Rational::ZERO),
        Rational::from_int(2),
        Rational::new(1, 2).unwrap_or(Rational::ZERO),
        Rational::new(3, 2).unwrap_or(Rational::ZERO),
        Rational::new(-1, 2).unwrap_or(Rational::ZERO),
    ];
    for poly in extra_polys {
        if let Ok(roots) = rational_roots(poly) {
            points.extend(roots);
        }
    }
    points
}

/// Either a value mismatch or a written-side hole at one sample point,
/// with both sides evaluated exactly there.
fn witness_between(
    expected: &Expr,
    written: &Expr,
    points: &[Rational],
) -> Option<DerivativeCheck> {
    for at in points {
        let replacement = Expr::Number(*at);
        let actual = eval_const(&subst_x(expected, &replacement));
        let shown = eval_const(&subst_x(written, &replacement));
        match (actual, shown) {
            (ConstEval::Value(a), ConstEval::Value(b)) if a != b => {
                return Some(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Value {
                        at: *at,
                        actual: a,
                        claimed: b,
                    },
                });
            }
            (ConstEval::Value(_), ConstEval::Undefined) => {
                return Some(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Domain { at: *at },
                });
            }
            _ => {}
        }
    }
    None
}

/// Whether the two expressions have the same canonical mixed form, when
/// both reduce through that lane.
fn canon_equal(left: &Expr, right: &Expr) -> bool {
    let difference = Expr::Sub(Box::new(left.clone()), Box::new(right.clone()));
    mixed_form_canon(&difference).is_ok_and(|canon| mixed_canon_is_zero(&canon))
}

/// The body of a composite-trig claim: a rational part times one direct
/// trigonometric power `head(arg)^k`.
struct TrigBody {
    rational: RationalFunction,
    head: TrigHead,
    arg: Expr,
    power: i64,
}

fn trig_body_decompose(expr: &Expr) -> Option<TrigBody> {
    let mut rational = RationalFunction::constant(Rational::ONE);
    let mut trigs: Vec<(TrigHead, Expr, i64)> = Vec::new();
    if !collect_factors(expr, 1, &mut rational, &mut trigs) {
        return None;
    }
    let (head, arg, first) = trigs.first()?;
    let mut power = *first;
    for (other_head, other_arg, other_power) in &trigs[1..] {
        if *other_head != *head || other_arg != arg {
            return None;
        }
        power = power.checked_add(*other_power)?;
    }
    if power == 0 {
        return None;
    }
    Some(TrigBody {
        rational,
        head: *head,
        arg: arg.clone(),
        power,
    })
}

fn composite_trig_derivative(
    expression: &Expr,
    written: &Expr,
) -> Option<Result<DerivativeCheck, StepError>> {
    let body = trig_body_decompose(expression)?;
    // The argument must be a rational function of x (a polynomial in the
    // usual course forms); an exact chain factor exists only then.
    let arg_rational = RationalFunction::from_expr(&body.arg).ok()?;
    if arg_rational.numerator.is_zero() {
        return None;
    }
    // Affine arguments belong to the trig and mixed lanes, which report
    // their own domains; this lane only takes the non-affine arguments
    // those lanes refuse, such as `sin(x^2)`.
    let affine = arg_rational.numerator.degree().unwrap_or(0) <= 1
        && arg_rational.denominator.degree().unwrap_or(0) == 0;
    if affine {
        return None;
    }
    let arg_prime = arg_rational.derivative().ok()?;
    let rational_prime = body.rational.derivative().ok()?;
    let power_value = Rational::new(body.power as i128, 1)?;
    // Expected derivative, built term by term:
    // R' * T(g)^k + R * k * T'(g) * g'.
    let coeff = body
        .rational
        .mul(&RationalFunction::constant(power_value))
        .ok()?;
    let coeff = coeff.mul(&arg_prime).ok()?;
    let chain_term = Expr::Mul(
        Box::new(rf_to_expr(&coeff)),
        Box::new(trig_deriv_factor(body.head, &body.arg)),
    );
    let expected = if rational_prime.numerator.is_zero() {
        chain_term
    } else {
        let head_part = if body.power == 1 {
            trig_expr(body.head, body.arg.clone())
        } else {
            Expr::Pow(
                Box::new(trig_expr(body.head, body.arg.clone())),
                i32::try_from(body.power).ok()?,
            )
        };
        Expr::Add(
            Box::new(Expr::Mul(
                Box::new(rf_to_expr(&rational_prime)),
                Box::new(head_part),
            )),
            Box::new(chain_term),
        )
    };

    let arg_poly = arg_rational.numerator.clone();
    let points = witness_points(&[&arg_poly]);
    if let (Some(expected_form), Some(written_form)) =
        (factor_form(&expected), factor_form(written))
    {
        if factor_forms_equal(&expected_form, &written_form) {
            // Equal factor forms still differ if the written rational part
            // is undefined at a point where the expected one is defined.
            if let Ok(Some(at)) =
                derivative_missing_domain(&expected_form.rational, &written_form.rational)
            {
                return Some(Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Domain { at },
                }));
            }
            return Some(Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted,
            }));
        }
    } else if canon_equal(&expected, written) {
        return Some(Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted,
        }));
    }
    if let Some(wrong) = witness_between(&expected, written, &points) {
        return Some(Ok(wrong));
    }
    None
}

fn log_abs_trig_derivative(
    expression: &Expr,
    written: &Expr,
) -> Option<Result<DerivativeCheck, StepError>> {
    // The body is a rational part times `ln|head(g)|`, with the sign of a
    // leading negation folded into the rational part by the collector.
    let mut rational = RationalFunction::constant(Rational::ONE);
    // Peel a product whose one non-rational factor is the logarithm.
    fn peel(
        expr: &Expr,
        rational: &mut RationalFunction,
        found: &mut Option<(TrigHead, Expr)>,
    ) -> bool {
        match expr {
            Expr::Mul(a, b) => peel(a, rational, found) && peel(b, rational, found),
            Expr::Neg(inner) => {
                let Ok(negated) = rational.mul(&RationalFunction::constant(
                    Rational::new(-1, 1).unwrap_or(Rational::ZERO),
                )) else {
                    return false;
                };
                *rational = negated;
                peel(inner, rational, found)
            }
            Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
                if let Expr::Abs(inner) = arg.as_ref() {
                    if let Some((head, trig_arg)) = trig_head_of(inner) {
                        if found.is_some() {
                            return false;
                        }
                        *found = Some((head, trig_arg.clone()));
                        return true;
                    }
                }
                false
            }
            _ => match RationalFunction::from_expr(expr) {
                Ok(part) => match rational.mul(&part) {
                    Ok(next) => {
                        *rational = next;
                        true
                    }
                    Err(_) => false,
                },
                Err(_) => false,
            },
        }
    }
    let mut found: Option<(TrigHead, Expr)> = None;
    if !peel(expression, &mut rational, &mut found) {
        return None;
    }
    let (head, arg) = found?;
    let arg_rational = RationalFunction::from_expr(&arg).ok()?;
    if arg_rational.numerator.is_zero() {
        return None;
    }
    let arg_prime = arg_rational.derivative().ok()?;
    let rational_prime = rational.derivative().ok()?;
    // Expected: R' * ln|T(g)| + R * (T'(g)/T(g)) * g'. Only the constant-R
    // form can be compared by factors; the general form needs the mixed
    // lane's canonical equality, logarithms included.
    let expected = {
        let chain = Expr::Div(
            Box::new(Expr::Mul(
                Box::new(rf_to_expr(&rational.mul(&arg_prime).ok()?)),
                Box::new(trig_deriv_factor(head, &arg)),
            )),
            Box::new(trig_expr(head, arg.clone())),
        );
        if rational_prime.numerator.is_zero() {
            chain
        } else {
            let log_part = Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(Expr::Abs(Box::new(trig_expr(head, arg.clone())))),
            };
            Expr::Add(
                Box::new(Expr::Mul(
                    Box::new(rf_to_expr(&rational_prime)),
                    Box::new(log_part),
                )),
                Box::new(chain),
            )
        }
    };
    if let (Some(expected_form), Some(written_form)) =
        (factor_form(&expected), factor_form(written))
    {
        if factor_forms_equal(&expected_form, &written_form) {
            return Some(Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted,
            }));
        }
    } else if canon_equal(&expected, written) {
        return Some(Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted,
        }));
    }
    let arg_poly = arg_rational.numerator.clone();
    let points = witness_points(&[&arg_poly]);
    if let Some(wrong) = witness_between(&expected, written, &points) {
        return Some(Ok(wrong));
    }
    // A sign or factor error in a purely trigonometric answer may have
    // no rational witness point (`-tan(x)` against `tan(x)` agree at
    // every rational point where both are exact); a special angle
    // decides it exactly in the mixed lane.
    if let (Ok(expected_canon), Ok(written_canon)) =
        (mixed_form_canon(&expected), mixed_form_canon(written))
    {
        if let Some(evidence) = mixed_value_witness(&expected_canon, &written_canon) {
            return Some(Ok(DerivativeCheck::Wrong { evidence }));
        }
    }
    None
}

/// Whether an integrand is defined and continuous on the whole real line,
/// so the fundamental theorem applies on every interval: no division, no
/// logarithm, no root of a variable quantity, no pole-bearing head.
pub(super) fn entire_everywhere(expr: &Expr) -> bool {
    match expr {
        Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => true,
        Expr::Neg(inner) => entire_everywhere(inner),
        Expr::Sqrt(_) => false,
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            entire_everywhere(a) && entire_everywhere(b)
        }
        Expr::Pow(base, by) => *by >= 0 && entire_everywhere(base),
        Expr::Sin(arg) | Expr::Cos(arg) => entire_everywhere(arg),
        Expr::Exp(base, by) => {
            matches!(base.as_ref(), Expr::E) && entire_everywhere(by)
        }
        Expr::Abs(inner) => entire_everywhere(inner),
        Expr::Div(..)
        | Expr::Log { .. }
        | Expr::Tan(_)
        | Expr::Sec(_)
        | Expr::Csc(_)
        | Expr::Cot(_)
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_)
        | Expr::Angle(_, _) => false,
    }
}

fn expr_uses_x(expr: &Expr) -> bool {
    match expr {
        Expr::X => true,
        Expr::Number(_) | Expr::E | Expr::Pi => false,
        Expr::Neg(inner) | Expr::Sqrt(inner) | Expr::Abs(inner) | Expr::Sin(inner)
        | Expr::Cos(inner) | Expr::Tan(inner) | Expr::Sec(inner) | Expr::Csc(inner)
        | Expr::Cot(inner) | Expr::Asin(inner) | Expr::Acos(inner) | Expr::Atan(inner) => {
            expr_uses_x(inner)
        }
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Exp(a, b) => expr_uses_x(a) || expr_uses_x(b),
        Expr::Pow(base, _) => expr_uses_x(base),
        Expr::Log { base, arg } => expr_uses_x(base) || expr_uses_x(arg),
        Expr::Angle(inner, _) => expr_uses_x(inner),
    }
}

fn ftc_derivative_claim(
    body: &str,
    right: &str,
) -> Option<Result<DerivativeCheck, StepError>> {
    let body = body.trim();
    // The derivative part keeps one pair of wrapping brackets, as in
    // `d/dx (int_0^x t^2 dt)`; the integral text follows without them.
    let body = body
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or(body);
    let (lo_text, hi_text, integrand_text, dummy) = ftc_text_parts(body.trim())?;
    let lo = parse(lo_text).ok()?;
    let hi = parse(hi_text).ok()?;
    if expr_uses_x(&lo) && RationalFunction::from_expr(&lo).is_err() {
        return None;
    }
    let integrand = parse_var(integrand_text, dummy).ok()?;
    if !entire_everywhere(&integrand) {
        return None;
    }
    // The candidate antiderivative must be proved by differentiation, so
    // the equality below is the fundamental theorem and nothing else.
    let candidate = antiderivative_candidate(&integrand)?;
    match derivative_claim_exprs(&candidate, &integrand) {
        Ok(DerivativeCheck::Right { .. }) => {}
        _ => return None,
    }
    let written = parse(right).ok()?;
    let hi_rational = RationalFunction::from_expr(&hi).ok()?;
    let lo_rational = RationalFunction::from_expr(&lo).ok()?;
    let hi_prime = rf_to_expr(&hi_rational.derivative().ok()?);
    let lo_prime = rf_to_expr(&lo_rational.derivative().ok()?);
    let hi_term = Expr::Mul(
        Box::new(subst_x(&integrand, &hi)),
        Box::new(hi_prime),
    );
    let expected = if lo_rational.derivative().ok()?.numerator.is_zero() {
        hi_term
    } else {
        Expr::Sub(
            Box::new(hi_term),
            Box::new(Expr::Mul(
                Box::new(subst_x(&integrand, &lo)),
                Box::new(lo_prime),
            )),
        )
    };
    if let (Some(expected_form), Some(written_form)) =
        (factor_form(&expected), factor_form(&written))
    {
        if factor_forms_equal(&expected_form, &written_form) {
            if let Ok(Some(at)) =
                derivative_missing_domain(&expected_form.rational, &written_form.rational)
            {
                return Some(Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::Domain { at },
                }));
            }
            return Some(Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted,
            }));
        }
    } else if canon_equal(&expected, &written) {
        return Some(Ok(DerivativeCheck::Right {
            domain: DerivativeDomain::Unlisted,
        }));
    }
    let hi_poly = hi_rational.numerator.clone();
    let lo_poly = lo_rational.numerator.clone();
    let points = witness_points(&[&hi_poly, &lo_poly]);
    if let Some(wrong) = witness_between(&expected, &written, &points) {
        return Some(Ok(wrong));
    }
    None
}
