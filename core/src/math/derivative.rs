use super::*;

/// Whether a line starts with derivative notation. Malformed derivative lines
/// still count: they must be refused by the derivative lane rather than fall
/// through to an algebra lane that could judge them differently.
pub fn is_derivative(input: &str) -> bool {
    derivative_parts(input).is_some() || second_derivative_parts(input).is_some()
}

/// The second-derivative operator and its variable: `d^2/dx^2 (body)`,
/// `(d^2)/(dx^2) (body)`, `\frac{d^2}{dx^2} (body)` and the trailing
/// `d^2 (body)/dx^2` spelling. The letter may be any one letter.
pub(super) fn second_derivative_parts(input: &str) -> Option<(char, &str)> {
    let text = input.trim_start();
    // Bracketed and fraction spellings, in any single letter.
    for (open, close) in [
        ("((d^2)/(d", ")^2)"),
        ("(d^2)/(d", "^2)"),
        ("\\frac{d^2}{d", "^2}"),
    ] {
        if let Some(after) = text.strip_prefix(open) {
            let variable = after.chars().next()?;
            if !variable.is_ascii_alphabetic() {
                continue;
            }
            if let Some(rest) = after[variable.len_utf8()..].strip_prefix(close) {
                return derivative_boundary(rest).then(|| (variable, rest.trim_start()));
            }
        }
    }
    // The bare prefix spelling `d^2/dx^2`.
    if let Some(rest) = text.strip_prefix("d^2/d") {
        let variable = rest.chars().next()?;
        if variable.is_ascii_alphabetic() {
            if let Some(after) = rest[variable.len_utf8()..].strip_prefix("^2") {
                if derivative_boundary(after) {
                    return Some((variable, after.trim_start()));
                }
            }
        }
    }
    // The trailing spelling `d^2 body/dx^2`.
    let rest = text.strip_prefix("d^2")?.trim_start();
    let mut search = 0;
    let mut found = None;
    while let Some(pos) = rest[search..].find("/d") {
        let at = search + pos;
        let after = &rest[at + 2..];
        let variable = after.chars().next()?;
        if variable.is_ascii_alphabetic() {
            if let Some(tail) = after[variable.len_utf8()..].strip_prefix("^2") {
                if tail.is_empty() || tail.starts_with(|c: char| c.is_whitespace()) {
                    found = Some((variable, rest[..at].trim_end()));
                }
            }
        }
        search = at + 2;
    }
    found
}

/// The derivative operator and the variable it differentiates with respect to.
/// Only the first derivative is admitted. `d/dx`, `(d/dx)`, `\frac{d}{dx}` and
/// the reader's `((d)/(dx))` form are the written spellings; the letter may
/// be any one letter, and the body is then read in that letter alone.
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
    // The same bracketed spellings in any other single letter.
    for (open, close) in [
        ("((d)/(d", "))"),
        ("((d)/(d ", "))"),
        ("\\frac{d}{d", "}"),
        ("\\frac{d}{d ", "}"),
        ("(d/d", ")"),
    ] {
        if let Some(after) = text.strip_prefix(open) {
            let variable = after.chars().next()?;
            if !variable.is_ascii_alphabetic() {
                return None;
            }
            if let Some(rest) = after[variable.len_utf8()..].strip_prefix(close) {
                return derivative_boundary(rest).then(|| (variable, rest.trim_start()));
            }
            return None;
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
    // A second-derivative claim: differentiate the body once with the
    // exact rules, then judge the result as a first-derivative claim
    // against the written side.
    if let Some((variable, body)) = second_derivative_parts(left) {
        if variable == 'e' {
            return Err(StepError::DerivativeVariable);
        }
        if body.is_empty() {
            return Err(StepError::DerivativeForm);
        }
        let expression = parse_var(body, variable).map_err(derivative_parse_error)?;
        let written = parse_var(right, variable).map_err(derivative_parse_error)?;
        let first = diff_expr(&expression).ok_or(StepError::UnsupportedDerivative)?;
        return derivative_claim_exprs(&first, &written);
    }
    let (variable, body) = derivative_parts(left).ok_or(StepError::DerivativeForm)?;
    // `e` already names Euler's number in the one grammar, so a body read
    // in `e` would not be read in the written letter at all: stay grey.
    if variable == 'e' {
        return Err(StepError::DerivativeVariable);
    }
    if body.is_empty() {
        return Err(StepError::DerivativeForm);
    }
    // The fundamental-theorem shortcut reads its body in `x`; only take it
    // when the written letter is `x`.
    if variable == 'x' {
        if let Some(result) = ftc_derivative_claim(body, right) {
            return result;
        }
    }
    // Both sides are read in the written letter alone: any other letter
    // is refused grey by the parser, and `pi` stays a constant.
    let expression = parse_var(body, variable).map_err(derivative_parse_error)?;
    let written = parse_var(right, variable).map_err(derivative_parse_error)?;
    match derivative_claim_exprs(&expression, &written) {
        Err(StepError::UnprovenTrig) if proven_apart(&expression, &written) => Ok(DerivativeCheck::Wrong {
            evidence: symbolic_evidence(&expression, &written).ok_or(StepError::UnprovenTrig)?,
        }),
        Err(error) => match missed_everywhere(&expression, &written) {
            Some(at) => Ok(DerivativeCheck::Wrong { evidence: DerivativeEvidence::Domain { at } }),
            None => Err(error),
        },
        judged => judged,
    }
}

/// A point where the derivative exists and the written side does not, when
/// the written side only exists where the function does not: `1/sqrt(x^2-1)`
/// for `asin(x)`. A side that meets the derivative somewhere is left to the
/// exact comparison, and one that exists nowhere is not read at all.
fn missed_everywhere(expression: &Expr, written: &Expr) -> Option<Rational> {
    let derivative = diff_expr(expression)?;
    let mut missed = Vec::new();
    let mut written_somewhere = false;
    for (n, d) in [(0, 1), (1, 2), (-1, 2), (1, 3), (-1, 3), (1, 1), (-1, 1), (2, 1), (-2, 1), (5, 4), (-5, 4)] {
        let at = Rational::new(n, d)?;
        if expr_defined_at(expression, at) == Some(true) && expr_defined_at(&derivative, at) == Some(true) {
            match expr_defined_at(written, at) {
                Some(false) => missed.push(at),
                _ => return None,
            }
        } else {
            written_somewhere |= expr_defined_at(written, at) == Some(true);
        }
    }
    (written_somewhere && missed.len() >= 3).then(|| missed[0])
}

/// The shared core of `derivative_claim`, over already-parsed sides. The
/// fundamental-theorem lane and definite-integral verification call it with
/// constructed expressions. Refusal (`Err`) is grey, never a wrong verdict.
pub(super) fn derivative_claim_exprs(
    expression: &Expr,
    written: &Expr,
) -> Result<DerivativeCheck, StepError> {
    let primary = derivative_claim_exprs_inner(expression, written);
    // Only the plain refusals are intercepted: an exp-log lane
    // refusal (for example a form carrying pi) must keep falling
    // through to the substitution and givens lanes above this one,
    // whose verdicts a red here would block.
    match &primary {
        Err(
            StepError::UnsupportedDerivative
            | StepError::UnsupportedTrig
            | StepError::Canon(CanonError::DegreeTooLarge | CanonError::PowerTooLarge),
        ) => {
            match calc_derivative_claim(expression, written) {
                Some(result) => result,
                None => primary,
            }
        }
        // The older canonical form can miss an identity the calc
        // lane proves (for example `|x|^2 = x^2` inside a product).
        // Only a proved right overrides a symbolic wrong; every
        // other calc outcome keeps the older verdict.
        Ok(DerivativeCheck::Wrong {
            evidence: DerivativeEvidence::Symbolic { .. },
        }) => match calc_derivative_claim(expression, written) {
            Some(right @ Ok(DerivativeCheck::Right { .. })) => right,
            _ => primary,
        },
        _ => primary,
    }
}

fn derivative_claim_exprs_inner(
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
        return Ok(DerivativeCheck::undefined_at(rational_text(at)));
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

static MINUS_ONE: Expr = Expr::Number(Rational { n: -1, d: 1 });

/// The factors of a product, left to right. A negation becomes a factor of
/// -1, so the factors always multiply back to the whole.
pub(crate) fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match expr {
        Expr::Mul(a, b) => {
            flatten_mul(a, out);
            flatten_mul(b, out);
        }
        Expr::Neg(inner) => {
            out.push(&MINUS_ONE);
            flatten_mul(inner, out);
        }
        _ => out.push(expr),
    }
}

pub(crate) fn rebuild_mul(factors: &[Expr]) -> Expr {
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
    struct Found {
        rational: RationalFunction,
        base: Option<Polynomial>,
        power: Rational,
        any: bool,
    }
    fn gather(expr: &Expr, over: bool, found: &mut Found) -> Option<()> {
        let mut factors = Vec::new();
        flatten_mul(expr, &mut factors);
        for factor in factors {
            let (g, power) = match factor {
                Expr::Div(top, bottom) if RationalFunction::from_expr(factor).is_err() => {
                    gather(top, over, found)?;
                    gather(bottom, !over, found)?;
                    continue;
                }
                Expr::Exp(g, exponent) => {
                    let value = exponent.constant()?;
                    if value.denom() == 1 {
                        return None;
                    }
                    (g, value)
                }
                // `x^(3/2)` is written `x*sqrt(x)`: the square root is a
                // fractional factor of its radicand, the integer part
                // staying in the rational factor.
                Expr::Sqrt(g) => (g, Rational::new(1, 2)?),
                _ => {
                    let part = RationalFunction::from_expr(factor).ok()?;
                    found.rational = if over {
                        found.rational.div(&part).ok()?
                    } else {
                        found.rational.mul(&part).ok()?
                    };
                    continue;
                }
            };
            let poly = Polynomial::from_expr(g).ok()?;
            if found.base.get_or_insert_with(|| poly.clone()) != &poly {
                return None;
            }
            found.any = true;
            found.power = if over { found.power.minus(power)? } else { found.power.plus(power)? };
        }
        Some(())
    }
    let mut found = Found {
        rational: RationalFunction::constant(Rational::ONE),
        base: None,
        power: Rational::ZERO,
        any: false,
    };
    gather(expr, false, &mut found)?;
    if !found.any || found.power.denom() == 1 {
        return None;
    }
    Some((found.rational, found.base?, found.power))
}

/// The domain of `R(x) * g(x)^r` when the fractional power is real: an
/// even denominator restricts to `g >= 0` (unlisted), a power below 1
/// excludes the roots of `g`, where there is no slope, and a greater
/// odd-denominator power adds no restriction.
fn frac_domain(
    rational: &RationalFunction,
    g: &Polynomial,
    power: Rational,
) -> DerivativeDomain {
    if power.denom() % 2 == 0 {
        return DerivativeDomain::Unlisted;
    }
    let base_domain = derivative_domain(rational);
    // `x^(1/3)` is defined at 0 but has no slope there.
    if power.numer() > power.denom() {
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
                return Some(Ok(DerivativeCheck::undefined_at(rational_text(at))));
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
                return Some(Ok(DerivativeCheck::undefined_at(rational_text(at))));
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
        TrigHead::Cot => {
            Expr::Neg(Box::new(Expr::Pow(Box::new(trig_expr(TrigHead::Csc, a)), 2)))
        }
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
        && same_trig_argument(left, right)
}

/// Whether the powers of sine and cosine stand on one argument: `cos(x)` is
/// not `cos(x^2)`. Powers that cancelled leave nothing to compare.
fn same_trig_argument(left: &FactorForm, right: &FactorForm) -> bool {
    if left.sin_pow == 0 && left.cos_pow == 0 {
        return true;
    }
    match (&left.arg, &right.arg) {
        (Some(a), Some(b)) => a == b || calc_exprs_equal(a, b),
        _ => false,
    }
}

/// Replaces every variable node by `replacement`. The tree is already
/// depth-bounded by the parser, and constructed expressions here stay
/// shallow, so plain recursion cannot run away.
pub(crate) fn subst_x(expr: &Expr, replacement: &Expr) -> Expr {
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
        Expr::Exp(base, by) => {
            if matches!(base.as_ref(), Expr::E) {
                match eval_const(by) {
                    ConstEval::Value(value) if value.is_zero() => ConstEval::Value(Rational::ONE),
                    ConstEval::Undefined => ConstEval::Undefined,
                    _ => ConstEval::Unsupported,
                }
            } else {
                match (eval_const(base), eval_const(by)) {
                    (ConstEval::Undefined, _) | (_, ConstEval::Undefined) => ConstEval::Undefined,
                    (ConstEval::Value(base), ConstEval::Value(by)) => {
                        rational_power(base, by).map_or(ConstEval::Unsupported, ConstEval::Value)
                    }
                    _ => ConstEval::Unsupported,
                }
            }
        }
        Expr::Log { base, arg } => {
            if matches!(base.as_ref(), Expr::E) {
                match eval_const(arg) {
                    ConstEval::Value(value) if value == Rational::ONE => {
                        ConstEval::Value(Rational::ZERO)
                    }
                    ConstEval::Value(value) if value.numer() <= 0 => ConstEval::Undefined,
                    ConstEval::Undefined => ConstEval::Undefined,
                    _ => ConstEval::Unsupported,
                }
            } else {
                match eval_const(arg) {
                    ConstEval::Undefined => ConstEval::Undefined,
                    _ => ConstEval::Unsupported,
                }
            }
        }
        Expr::X | Expr::E | Expr::Pi | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_)
        | Expr::Angle(_, _) => ConstEval::Unsupported,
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

/// A value mismatch at one sample point, with both sides evaluated exactly
/// there. A hole in the written side alone says nothing about the rest.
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
    // R' * T(g)^k + R * k * T(g)^(k-1) * T'(g) * g'.
    let coeff = body
        .rational
        .mul(&RationalFunction::constant(power_value))
        .ok()?;
    let coeff = coeff.mul(&arg_prime).ok()?;
    let head_power = |by: i64| {
        let head = Box::new(trig_expr(body.head, body.arg.clone()));
        i32::try_from(by).ok().map(|by| Expr::Pow(head, by))
    };
    let slope = trig_deriv_factor(body.head, &body.arg);
    let slope = if body.power == 1 {
        slope
    } else {
        Expr::Mul(Box::new(head_power(body.power.checked_sub(1)?)?), Box::new(slope))
    };
    let chain_term = Expr::Mul(Box::new(rf_to_expr(&coeff)), Box::new(slope));
    let expected = if rational_prime.numerator.is_zero() {
        chain_term
    } else {
        let head_part = if body.power == 1 {
            trig_expr(body.head, body.arg.clone())
        } else {
            head_power(body.power)?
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
                return Some(Ok(DerivativeCheck::undefined_at(rational_text(at))));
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
        Expr::Div(a, b) => entire_everywhere(a) && entire_everywhere(b) && always_nonzero(b),
        Expr::Pow(base, by) => {
            // Zero powers are entire only if the written base cannot vanish:
            // 0^0 is undefined even when the simplified value would be 1.
            *by >= 0 && entire_everywhere(base) && (*by != 0 || always_nonzero(base))
        }
        Expr::Sin(arg) | Expr::Cos(arg) => entire_everywhere(arg),
        Expr::Exp(base, by) => {
            matches!(base.as_ref(), Expr::E) && entire_everywhere(by)
        }
        Expr::Abs(inner) => entire_everywhere(inner),
        Expr::Log { .. }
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

/// Continuity on each connected piece of the domain, for the
/// elementary heads: every form except degree angles is continuous
/// wherever it is written.
fn continuous_where_defined(expr: &Expr) -> bool {
    match expr {
        Expr::Angle(..) => false,
        Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => true,
        Expr::Neg(inner)
        | Expr::Sqrt(inner)
        | Expr::Abs(inner)
        | Expr::Sin(inner)
        | Expr::Cos(inner)
        | Expr::Tan(inner)
        | Expr::Sec(inner)
        | Expr::Csc(inner)
        | Expr::Cot(inner)
        | Expr::Asin(inner)
        | Expr::Acos(inner)
        | Expr::Atan(inner) => continuous_where_defined(inner),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            continuous_where_defined(a) && continuous_where_defined(b)
        }
        Expr::Pow(base, _) => continuous_where_defined(base),
        Expr::Log { base, arg } => continuous_where_defined(base) && continuous_where_defined(arg),
    }
}

/// Whether the integrand, evaluated at a bound, is not identically
/// undefined there: `int_0^x 1/t dt` fails at its lower bound, while
/// `int_1^x 1/t dt` and `int_x^1 1/t dt` pass.
fn bound_defined(integrand: &Expr, bound: &Expr) -> bool {
    match expr_restrictions(&subst_x(integrand, bound)) {
        Some(restrictions) => restrictions.iter().all(|r| !r.always_false()),
        None => false,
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
    // Braced integral bounds read the same as plain ones here too.
    let plain = plain_bounds(body);
    let (lo_text, hi_text, integrand_text, dummy) = ftc_text_parts(plain.trim())?;
    let lo = parse(lo_text).ok()?;
    let hi = parse(hi_text).ok()?;
    if expr_uses_x(&lo) && RationalFunction::from_expr(&lo).is_err() {
        return None;
    }
    let integrand = parse_var(integrand_text, dummy).ok()?;
    // Two exact routes to the fundamental theorem: an integrand
    // continuous on the whole line needs no antiderivative at all
    // (`int_0^x e^(t^2) dt` differentiates to `e^(x^2)`), while an
    // integrand continuous only where defined needs a proved
    // antiderivative and definedness of the integrand at both
    // moving bounds, so `int_0^x 1/t dt` (never defined) stays grey
    // while `int_1^x 1/t dt` proves on its positive component.
    let candidate_proven = antiderivative_candidate(&integrand).is_some_and(|candidate| {
        matches!(
            derivative_claim_exprs(&candidate, &integrand),
            Ok(DerivativeCheck::Right { .. })
        )
    });
    if !entire_everywhere(&integrand)
        && !(continuous_where_defined(&integrand)
            && candidate_proven
            && bound_defined(&integrand, &lo)
            && bound_defined(&integrand, &hi))
    {
        return None;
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
                return Some(Ok(DerivativeCheck::undefined_at(rational_text(at))));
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
    if calc_exprs_equal(&expected, &written) {
        let mut assumptions: Vec<Restrict> = Vec::new();
        if let Some(restrictions) = expr_restrictions(&lo) {
            assumptions.extend(restrictions);
        }
        if let Some(restrictions) = expr_restrictions(&hi) {
            assumptions.extend(restrictions);
        }
        if let Some(restrictions) = expr_restrictions(&subst_x(&integrand, &lo)) {
            assumptions.extend(restrictions);
        }
        if let Some(restrictions) = expr_restrictions(&subst_x(&integrand, &hi)) {
            assumptions.extend(restrictions);
        }
        let covered = match expr_restrictions(&written) {
            Some(targets) => restrictions_all_covered(&assumptions, &targets),
            None => false,
        };
        if covered {
            return Some(Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted,
            }));
        }
    }
    let hi_poly = hi_rational.numerator.clone();
    let lo_poly = lo_rational.numerator.clone();
    let points = witness_points(&[&hi_poly, &lo_poly]);
    if let Some(wrong) = witness_between(&expected, &written, &points) {
        return Some(Ok(wrong));
    }
    // No rational witness exists when the two sides differ by a chain
    // factor against an irrational value (`sin(x^2)` for `2x sin(x^2)`):
    // the factor forms differ structurally, and the rigorous interval
    // spans in `apart_somewhere` separate the sides at some exact point
    // where the everywhere-continuous integrand makes the fundamental
    // theorem give the expected side. That separation is the proof.
    if entire_everywhere(&integrand) {
        if let (Some(expected_form), Some(written_form)) =
            (factor_form(&expected), factor_form(&written))
        {
            if !factor_forms_equal(&expected_form, &written_form)
                && super::definite::apart_somewhere(&expected, &expected, &written)
            {
                if let (Some(expected_text), Some(written_text)) = (
                    crate::insight::render_nice(&expected),
                    crate::insight::render_nice(&written),
                ) {
                    return Some(Ok(DerivativeCheck::Wrong {
                        evidence: DerivativeEvidence::Symbolic {
                            expected: expected_text,
                            claimed: written_text,
                        },
                    }));
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------
// General symbolic differentiation over expression trees, with a
// canonical form for the mixed exp/log/trig/rational fragment. Every
// rule is the textbook derivative rule applied where the written body
// is differentiable; equality of the result with the written side is
// proved only through the canonical identities in `calc_canon` (ring
// arithmetic, `e^a * e^b = e^(a+b)`, `sin^2 + cos^2 = 1` per argument,
// `sqrt(u)^2 = u` and `|u|^2 = u^2` where defined), never by sampling.

fn calc_zero() -> Expr {
    Expr::Number(Rational::ZERO)
}

fn calc_one() -> Expr {
    Expr::Number(Rational::ONE)
}

fn is_number(expr: &Expr, value: Rational) -> bool {
    matches!(expr, Expr::Number(found) if *found == value)
}

fn mk_neg(expr: Expr) -> Expr {
    match expr {
        Expr::Neg(inner) => *inner,
        Expr::Number(value) => value
            .negated()
            .map_or_else(|| Expr::Neg(Box::new(Expr::Number(value))), Expr::Number),
        other => Expr::Neg(Box::new(other)),
    }
}

fn mk_add(a: Expr, b: Expr) -> Expr {
    if is_number(&a, Rational::ZERO) {
        return b;
    }
    if is_number(&b, Rational::ZERO) {
        return a;
    }
    Expr::Add(Box::new(a), Box::new(b))
}

fn mk_sub(a: Expr, b: Expr) -> Expr {
    if is_number(&b, Rational::ZERO) {
        return a;
    }
    if is_number(&a, Rational::ZERO) {
        return mk_neg(b);
    }
    Expr::Sub(Box::new(a), Box::new(b))
}

fn mk_mul(a: Expr, b: Expr) -> Expr {
    if is_number(&a, Rational::ZERO) || is_number(&b, Rational::ZERO) {
        return calc_zero();
    }
    if is_number(&a, Rational::ONE) {
        return b;
    }
    if is_number(&b, Rational::ONE) {
        return a;
    }
    Expr::Mul(Box::new(a), Box::new(b))
}

fn mk_div(a: Expr, b: Expr) -> Expr {
    if is_number(&a, Rational::ZERO) {
        return calc_zero();
    }
    if is_number(&b, Rational::ONE) {
        return a;
    }
    Expr::Div(Box::new(a), Box::new(b))
}

/// The symbolic derivative of `expr` with respect to `x`, or `None` on
/// any form outside the exact rules (degree angles, variable bases).
/// The result holds wherever the original is differentiable.
pub(super) fn diff_expr(expr: &Expr) -> Option<Expr> {
    // A flat sum is one Add/Sub spine as deep as it has terms (a page line
    // may reach the parser's depth cap), and a recursive frame per term
    // overflows a 1 MiB thread. Walk the spine on a heap stack instead,
    // differentiate each short term, and rebuild the chain in written order.
    if !matches!(expr, Expr::Add(..) | Expr::Sub(..)) {
        return diff_node(expr);
    }
    let mut terms: Vec<(bool, &Expr)> = Vec::new();
    let mut stack = vec![(false, expr)];
    while let Some((minus, node)) = stack.pop() {
        match node {
            Expr::Add(a, b) => {
                stack.push((minus, b));
                stack.push((minus, a));
            }
            Expr::Sub(a, b) => {
                stack.push((!minus, b));
                stack.push((minus, a));
            }
            other => terms.push((minus, other)),
        }
    }
    let mut out: Option<Expr> = None;
    for (minus, term) in terms {
        let d = diff_expr(term)?;
        out = Some(match out {
            None if minus => mk_neg(d),
            None => d,
            Some(acc) if minus => mk_sub(acc, d),
            Some(acc) => mk_add(acc, d),
        });
    }
    Some(out.unwrap_or_else(calc_zero))
}

fn diff_node(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Number(_) | Expr::E | Expr::Pi => Some(calc_zero()),
        Expr::X => Some(calc_one()),
        Expr::Neg(inner) => diff_expr(inner).map(mk_neg),
        Expr::Add(a, b) => Some(mk_add(diff_expr(a)?, diff_expr(b)?)),
        Expr::Sub(a, b) => Some(mk_sub(diff_expr(a)?, diff_expr(b)?)),
        Expr::Mul(a, b) => {
            let da = diff_expr(a)?;
            let db = diff_expr(b)?;
            Some(mk_add(mk_mul(da, (**b).clone()), mk_mul((**a).clone(), db)))
        }
        Expr::Div(a, b) => {
            let da = diff_expr(a)?;
            let db = diff_expr(b)?;
            let numerator = mk_sub(mk_mul(da, (**b).clone()), mk_mul((**a).clone(), db));
            Some(mk_div(numerator, Expr::Pow(b.clone(), 2)))
        }
        Expr::Pow(base, by) => {
            let by = *by;
            if by == 0 {
                return Some(calc_zero());
            }
            let dbase = diff_expr(base)?;
            let coeff = Expr::Number(Rational::from_int(i128::from(by)));
            if by == 1 {
                return Some(dbase);
            }
            let rest = if by == 2 {
                (**base).clone()
            } else {
                Expr::Pow(base.clone(), by - 1)
            };
            Some(mk_mul(mk_mul(coeff, rest), dbase))
        }
        Expr::Exp(base, by) => diff_exp(base, by),
        Expr::Log { base, arg } => diff_log(base, arg),
        Expr::Sqrt(inner) => {
            let din = diff_expr(inner)?;
            Some(mk_div(
                din,
                mk_mul(
                    Expr::Number(Rational::from_int(2)),
                    Expr::Sqrt(inner.clone()),
                ),
            ))
        }
        Expr::Abs(inner) => {
            let din = diff_expr(inner)?;
            Some(mk_mul(
                din,
                mk_div((**inner).clone(), Expr::Abs(inner.clone())),
            ))
        }
        Expr::Sin(arg) => diff_expr(arg).map(|d| mk_mul(Expr::Cos(arg.clone()), d)),
        Expr::Cos(arg) => diff_expr(arg).map(|d| mk_neg(mk_mul(Expr::Sin(arg.clone()), d))),
        Expr::Tan(arg) => diff_expr(arg)
            .map(|d| mk_div(d, Expr::Pow(Box::new(Expr::Cos(arg.clone())), 2))),
        Expr::Sec(arg) => {
            let d = diff_expr(arg)?;
            Some(mk_mul(
                mk_mul(Expr::Sec(arg.clone()), Expr::Tan(arg.clone())),
                d,
            ))
        }
        Expr::Csc(arg) => {
            let d = diff_expr(arg)?;
            Some(mk_neg(mk_mul(
                mk_mul(Expr::Csc(arg.clone()), Expr::Cot(arg.clone())),
                d,
            )))
        }
        Expr::Cot(arg) => diff_expr(arg)
            .map(|d| mk_neg(mk_div(d, Expr::Pow(Box::new(Expr::Sin(arg.clone())), 2)))),
        Expr::Asin(arg) => {
            let d = diff_expr(arg)?;
            let radicand = mk_sub(calc_one(), Expr::Pow(arg.clone(), 2));
            Some(mk_div(d, Expr::Sqrt(Box::new(radicand))))
        }
        Expr::Acos(arg) => {
            let d = diff_expr(arg)?;
            let radicand = mk_sub(calc_one(), Expr::Pow(arg.clone(), 2));
            Some(mk_neg(mk_div(d, Expr::Sqrt(Box::new(radicand)))))
        }
        Expr::Atan(arg) => {
            let d = diff_expr(arg)?;
            let denom = mk_add(calc_one(), Expr::Pow(arg.clone(), 2));
            Some(mk_div(d, denom))
        }
        Expr::Angle(..) => None,
    }
}

fn diff_exp(base: &Expr, by: &Expr) -> Option<Expr> {
    // `d/dx u^c = c u^(c-1) u'`
    if let Some(power) = fraction_power(base, by) {
        let less = Expr::Number(power.minus(Rational::ONE)?);
        let rest = Expr::Exp(Box::new(base.clone()), Box::new(less));
        return Some(mk_mul(mk_mul(Expr::Number(power), rest), diff_expr(base)?));
    }
    let dby = diff_expr(by)?;
    if matches!(base, Expr::E) {
        return Some(mk_mul(
            Expr::Exp(Box::new(Expr::E), Box::new(by.clone())),
            dby,
        ));
    }
    if matches!(base, Expr::X) {
        return None;
    }
    let value = base.constant()?;
    if value.numer() <= 0 {
        return None;
    }
    if value == Rational::ONE {
        return Some(calc_zero());
    }
    let log_factor = Expr::Log {
        base: Box::new(Expr::E),
        arg: Box::new(base.clone()),
    };
    Some(mk_mul(
        mk_mul(
            Expr::Exp(Box::new(base.clone()), Box::new(by.clone())),
            log_factor,
        ),
        dby,
    ))
}

fn diff_log(base: &Expr, arg: &Expr) -> Option<Expr> {
    // `d/dx ln|u| = u'/u`, whichever side of zero `u` is on.
    if let Expr::Abs(inside) = arg {
        return diff_log(base, inside);
    }
    let darg = diff_expr(arg)?;
    if matches!(base, Expr::E) {
        return Some(mk_div(darg, arg.clone()));
    }
    if matches!(base, Expr::X) {
        return None;
    }
    let value = base.constant()?;
    if value.numer() <= 0 || value == Rational::ONE {
        return None;
    }
    let log_factor = Expr::Log {
        base: Box::new(Expr::E),
        arg: Box::new(base.clone()),
    };
    Some(mk_div(darg, mk_mul(arg.clone(), log_factor)))
}

/// A node count with an early stop, so a hostile constructed derivative
/// is refused by size instead of by running out of stack or time.
pub(super) fn expr_node_count(expr: &Expr) -> usize {
    fn go(expr: &Expr, budget: &mut usize) -> usize {
        if *budget == 0 {
            return 1;
        }
        *budget -= 1;
        let mut total = 1usize;
        match expr {
            Expr::Neg(inner)
            | Expr::Sqrt(inner)
            | Expr::Abs(inner)
            | Expr::Sin(inner)
            | Expr::Cos(inner)
            | Expr::Tan(inner)
            | Expr::Sec(inner)
            | Expr::Csc(inner)
            | Expr::Cot(inner)
            | Expr::Asin(inner)
            | Expr::Acos(inner)
            | Expr::Atan(inner)
            | Expr::Angle(inner, _) => total += go(inner, budget),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => {
                total += go(a, budget);
                total += go(b, budget);
            }
            Expr::Pow(base, _) => total += go(base, budget),
            Expr::Log { base, arg } => {
                total += go(base, budget);
                total += go(arg, budget);
            }
            Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => {}
        }
        total
    }
    go(expr, &mut 8192usize)
}

/// One exact definedness restriction on a written expression: a
/// denominator or pole factor that must be nonzero, a logarithm
/// argument that must be positive, a radicand that must be
/// nonnegative, or an inverse-trig argument that must lie in
/// `[-1, 1]`. Coverage between restrictions is decided exactly, so a
/// written side proved defined wherever the body is can be green
/// while an over-wide written domain stays grey or red by witness.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Restrict {
    Ne(Expr),
    Pos(Expr),
    NonNeg(Expr),
    AbsLe(Expr),
}

impl Restrict {
    pub(super) fn expr(&self) -> &Expr {
        match self {
            Restrict::Ne(e) | Restrict::Pos(e) | Restrict::NonNeg(e) | Restrict::AbsLe(e) => e,
        }
    }

    fn always_false(&self) -> bool {
        let Some(value) = self.expr().constant() else {
            return false;
        };
        match self {
            Restrict::Ne(_) => value.is_zero(),
            Restrict::Pos(_) => value.numer() <= 0,
            Restrict::NonNeg(_) => value.numer() < 0,
            Restrict::AbsLe(_) => value
                .abs_value()
                .is_some_and(|magnitude| magnitude.numer() > magnitude.denom()),
        }
    }
}

/// The definedness restrictions of a written expression, or `None` on
/// a form whose definedness this lane does not read exactly.
pub(super) fn expr_restrictions(expr: &Expr) -> Option<Vec<Restrict>> {
    let mut out = Vec::new();
    collect_restrictions(expr, &mut out)?;
    Some(out)
}

/// A product or quotient is nonzero exactly where every factor is,
/// so its restriction splits into the factors' restrictions.
fn push_ne(out: &mut Vec<Restrict>, denominator: &Expr) {
    match denominator {
        Expr::Abs(inner) => out.push(Restrict::Ne((**inner).clone())),
        Expr::Mul(a, b) | Expr::Div(a, b) => {
            push_ne(out, a);
            push_ne(out, b);
        }
        // A power or a root is nonzero exactly where its base is, and an
        // exponential always is.
        Expr::Pow(inner, by) if *by != 0 => push_ne(out, inner),
        Expr::Neg(inner) | Expr::Sqrt(inner) => push_ne(out, inner),
        Expr::Exp(base, by) => match by.constant() {
            Some(_) => push_ne(out, base),
            None if matches!(base.as_ref(), Expr::E) => {}
            None => out.push(Restrict::Ne(denominator.clone())),
        },
        Expr::E | Expr::Pi => {}
        Expr::Number(value) if !value.is_zero() => {}
        other => out.push(Restrict::Ne(other.clone())),
    }
}

fn collect_restrictions(expr: &Expr, out: &mut Vec<Restrict>) -> Option<()> {
    match expr {
        Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => Some(()),
        Expr::Neg(inner) => collect_restrictions(inner, out),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            collect_restrictions(a, out)?;
            collect_restrictions(b, out)
        }
        Expr::Div(a, b) => {
            collect_restrictions(a, out)?;
            collect_restrictions(b, out)?;
            push_ne(out, b);
            Some(())
        }
        Expr::Pow(base, by) => {
            collect_restrictions(base, out)?;
            // A zero power is `0^0` at a zero base, so it needs a nonzero base
            // too, exactly like a negative power.
            if *by <= 0 {
                push_ne(out, base);
            }
            Some(())
        }
        Expr::Exp(base, by) => {
            collect_restrictions(by, out)?;
            if matches!(base.as_ref(), Expr::E) {
                return Some(());
            }
            // A fractional power is a root, underneath when it is negative.
            if let Some(power) = fraction_power(base, by) {
                collect_restrictions(base, out)?;
                if power.denom() % 2 == 0 {
                    out.push(Restrict::NonNeg((**base).clone()));
                }
                if power.numer() < 0 {
                    push_ne(out, base);
                }
                return Some(());
            }
            let value = base.constant()?;
            if value.numer() <= 0 {
                return None;
            }
            collect_restrictions(base, out)
        }
        Expr::Log { base, arg } => {
            collect_restrictions(arg, out)?;
            out.push(Restrict::Pos((**arg).clone()));
            if matches!(base.as_ref(), Expr::E) {
                return Some(());
            }
            let value = base.constant()?;
            if value.numer() <= 0 || value == Rational::ONE {
                return None;
            }
            collect_restrictions(base, out)
        }
        Expr::Sqrt(inner) => {
            collect_restrictions(inner, out)?;
            out.push(Restrict::NonNeg((**inner).clone()));
            Some(())
        }
        Expr::Abs(inner) => collect_restrictions(inner, out),
        Expr::Sin(arg) | Expr::Cos(arg) | Expr::Atan(arg) => collect_restrictions(arg, out),
        Expr::Tan(arg) | Expr::Sec(arg) => {
            collect_restrictions(arg, out)?;
            out.push(Restrict::Ne(Expr::Cos(arg.clone())));
            Some(())
        }
        Expr::Csc(arg) | Expr::Cot(arg) => {
            collect_restrictions(arg, out)?;
            out.push(Restrict::Ne(Expr::Sin(arg.clone())));
            Some(())
        }
        Expr::Asin(arg) | Expr::Acos(arg) => {
            collect_restrictions(arg, out)?;
            out.push(Restrict::AbsLe((**arg).clone()));
            Some(())
        }
        Expr::Angle(..) => None,
    }
}

/// Differentiability restrictions beyond definedness: absolute values
/// are not differentiable where the inside vanishes, and square roots
/// and inverse trig functions only inside their open domains.
pub(super) fn collect_diff_restrictions(expr: &Expr, out: &mut Vec<Restrict>) {
    match expr {
        Expr::Abs(inner) => {
            out.push(Restrict::Ne((**inner).clone()));
            collect_diff_restrictions(inner, out);
        }
        Expr::Sqrt(inner) => {
            out.push(Restrict::Pos((**inner).clone()));
            collect_diff_restrictions(inner, out);
        }
        Expr::Asin(arg) | Expr::Acos(arg) => {
            out.push(Restrict::Ne(Expr::Sub(
                Box::new(calc_one()),
                Box::new(Expr::Pow(arg.clone(), 2)),
            )));
            collect_diff_restrictions(arg, out);
        }
        Expr::Neg(inner)
        | Expr::Sin(inner)
        | Expr::Cos(inner)
        | Expr::Tan(inner)
        | Expr::Sec(inner)
        | Expr::Csc(inner)
        | Expr::Cot(inner)
        | Expr::Atan(inner) => collect_diff_restrictions(inner, out),
        Expr::Exp(base, by) if fraction_power(base, by).is_some() => {
            let power = fraction_power(base, by).unwrap_or(Rational::ONE);
            if power.denom() % 2 == 0 {
                out.push(Restrict::Pos((**base).clone()));
            } else if power.numer() < power.denom() {
                push_ne(out, base);
            }
            collect_diff_restrictions(base, out);
        }
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Exp(a, b) => {
            collect_diff_restrictions(a, out);
            collect_diff_restrictions(b, out);
        }
        Expr::Pow(base, _) => collect_diff_restrictions(base, out),
        Expr::Log { base, arg } => {
            collect_diff_restrictions(base, out);
            collect_diff_restrictions(arg, out);
        }
        Expr::Angle(inner, _) => collect_diff_restrictions(inner, out),
        Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => {}
    }
}

fn unwrap_abs(expr: &Expr) -> &Expr {
    match expr {
        Expr::Abs(inner) => inner,
        other => other,
    }
}

/// Whether two expressions vanish at exactly the same rational points:
/// equal up to an absolute value, syntactically equal, or rational
/// functions whose cross products are proportional polynomials.
/// The zero-pattern of a trig head: which heads vanish exactly
/// where the sine of the argument vanishes, and which where its
/// cosine does. `tan` shares the sine zeros (where it is defined)
/// and `cot` shares the cosine zeros.
fn trig_zero_kind(expr: &Expr) -> Option<(bool, &Expr)> {
    match expr {
        Expr::Sin(arg) | Expr::Tan(arg) => Some((true, arg)),
        Expr::Cos(arg) | Expr::Sec(arg) => Some((false, arg)),
        Expr::Csc(arg) => Some((true, arg)),
        Expr::Cot(arg) => Some((false, arg)),
        _ => None,
    }
}

fn same_zero(a: &Expr, b: &Expr) -> bool {
    let (a, b) = (unwrap_abs(a), unwrap_abs(b));
    if let (Some((sine_a, arg_a)), Some((sine_b, arg_b))) = (trig_zero_kind(a), trig_zero_kind(b)) {
        if sine_a == sine_b && arg_a == arg_b {
            return true;
        }
    }
    if a == b {
        return true;
    }
    if let (Ok(left), Ok(right)) = (RationalFunction::from_expr(a), RationalFunction::from_expr(b)) {
        if let (Ok(p), Ok(q)) = (
            left.numerator.mul(&right.denominator),
            right.numerator.mul(&left.denominator),
        ) {
            return proportional(&p, &q).unwrap_or(false);
        }
    }
    false
}

/// Whether `a` is a positive rational multiple of `b` as rational
/// functions, so positivity of `a` and positivity of `b` coincide.
fn positive_multiple(a: &Expr, b: &Expr) -> bool {
    if a == b {
        return true;
    }
    let (Ok(left), Ok(right)) = (RationalFunction::from_expr(a), RationalFunction::from_expr(b))
    else {
        return false;
    };
    let (Ok(p), Ok(q)) = (
        left.numerator.mul(&right.denominator),
        right.numerator.mul(&left.denominator),
    ) else {
        return false;
    };
    if !proportional(&p, &q).unwrap_or(false) || p.is_zero() {
        return false;
    }
    // `p = c * q` with `c` the value ratio `a / b`; the leading
    // coefficients carry its sign.
    let (lp, lq) = (p.leading(), q.leading());
    (lp.numer() > 0) == (lq.numer() > 0)
}

fn poly_sign_everywhere(poly: &Polynomial) -> Option<i32> {
    if poly.is_zero() {
        return None;
    }
    let degree = poly.degree().unwrap_or(0);
    let lead = poly.leading();
    let sign = if lead.numer() > 0 { 1 } else { -1 };
    if degree == 0 {
        return Some(sign);
    }
    if degree % 2 == 1 {
        return None;
    }
    match poly.real_roots() {
        Ok(0) => Some(sign),
        _ => None,
    }
}

fn always_positive_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Number(value) => value.numer() > 0,
        Expr::E => true,
        Expr::Exp(base, by) => matches!(base.as_ref(), Expr::E) && entire_everywhere(by),
        Expr::Neg(inner) => always_negative_expr(inner),
        Expr::Add(a, b) => {
            (always_positive_expr(a) && always_nonneg(b))
                || (always_positive_expr(b) && always_nonneg(a))
        }
        Expr::Sub(a, b) => always_positive_expr(a) && always_negative_expr(b),
        Expr::Mul(a, b) | Expr::Div(a, b) => {
            (always_positive_expr(a) && always_positive_expr(b))
                || (always_negative_expr(a) && always_negative_expr(b))
        }
        Expr::Pow(base, by) => *by % 2 == 0 && *by != 0 && always_nonzero(base),
        Expr::Abs(inner) => always_nonzero(inner),
        _ => match RationalFunction::from_expr(expr) {
            Ok(function) => {
                let num_sign = poly_sign_everywhere(&function.numerator);
                let den_sign = poly_sign_everywhere(&function.denominator);
                num_sign.is_some() && num_sign == den_sign
            }
            Err(_) => false,
        },
    }
}

/// Whether every target restriction is implied by the assumptions.
/// Implication is exact: same zero sets for nonzero conditions,
/// positive multiples for positivity, and the elementary facts that
/// an exponential is positive, a square is nonnegative, and
/// `|u| <= 1` gives `1 - u^2 >= 0`.
pub(super) fn restrictions_all_covered(
    assumptions: &[Restrict],
    targets: &[Restrict],
) -> bool {
    targets.iter().all(|target| {
        target_elementary(assumptions, target)
            || assumptions.iter().any(|a| covers_one(assumptions, a, target))
            || matches!(target, Restrict::Ne(u) if roots_ruled_out(assumptions, u))
    })
}

/// Whether a rational `u` has no real zero the assumptions do not already
/// rule out between them, as `x^3 > 0` does for `x`.
fn roots_ruled_out(assumptions: &[Restrict], u: &Expr) -> bool {
    let Ok(u) = RationalFunction::from_expr(u) else {
        return false;
    };
    let ruled: Vec<RationalFunction> = assumptions
        .iter()
        .filter(|a| matches!(a, Restrict::Ne(_) | Restrict::Pos(_)))
        .filter_map(|a| RationalFunction::from_expr(unwrap_abs(a.expr())).ok())
        .collect();
    let ruled: Vec<&Polynomial> = ruled.iter().map(|f| &f.numerator).filter(|p| !p.is_zero()).collect();
    !u.numerator.is_zero() && covers_real_roots(&u.numerator, &ruled).unwrap_or(false)
}

fn covers_one(assumptions: &[Restrict], assumption: &Restrict, target: &Restrict) -> bool {
    match (assumption, target) {
        (Restrict::Ne(v), Restrict::Ne(u)) => same_zero(v, u),
        (Restrict::Pos(v), Restrict::Ne(u)) => same_zero(v, u),
        (Restrict::Pos(v), Restrict::Pos(u)) => positive_multiple(v, u),
        (Restrict::Pos(v), Restrict::NonNeg(u)) => positive_multiple(v, u),
        (Restrict::NonNeg(v), Restrict::Pos(u)) => {
            positive_multiple(v, u)
                && assumptions
                    .iter()
                    .any(|a| matches!(a, Restrict::Ne(w) if same_zero(w, u)))
        }
        (Restrict::NonNeg(v), Restrict::NonNeg(u)) => positive_multiple(v, u),
        (Restrict::AbsLe(_), Restrict::NonNeg(u)) => match u {
            Expr::Sub(one, square)
                if matches!(one.as_ref(), Expr::Number(v) if *v == Rational::ONE) =>
            {
                match square.as_ref() {
                    Expr::Pow(base, 2) => assumptions.iter().any(
                        |a| matches!(a, Restrict::AbsLe(w) if w == base.as_ref() || exprs_neg_equal(w, base)),
                    ),
                    _ => false,
                }
            }
            Expr::Pow(base, 2) => {
                matches!(assumption, Restrict::AbsLe(w) if w == base.as_ref())
            }
            _ => false,
        },
        (Restrict::AbsLe(v), Restrict::AbsLe(u)) => exprs_eq_or_neg(v, u),
        _ => false,
    }
}

/// Target-side elementary facts: a positive exponential, a nonzero
/// square, an absolute value or root, and always-signed rational
/// functions satisfy their own restrictions wherever they are
/// defined, with no assumption needed.
fn target_elementary(assumptions: &[Restrict], target: &Restrict) -> bool {
    match target {
        Restrict::Pos(u) => match u {
            Expr::Abs(inner) => assumptions
                .iter()
                .any(|a| matches!(a, Restrict::Ne(w) if same_zero(w, inner))),
            Expr::Pow(base, by) if *by % 2 == 0 && *by != 0 => assumptions
                .iter()
                .any(|a| matches!(a, Restrict::Ne(w) if same_zero(w, base))),
            Expr::Exp(base, by) => matches!(base.as_ref(), Expr::E) && entire_everywhere(by),
            _ => always_positive_expr(u),
        },
        Restrict::NonNeg(u) => match u {
            Expr::Abs(_) | Expr::Sqrt(_) => true,
            Expr::Pow(_, by) if *by % 2 == 0 => true,
            Expr::Sub(one, square)
                if matches!(one.as_ref(), Expr::Number(v) if *v == Rational::ONE) =>
            {
                match square.as_ref() {
                    Expr::Pow(base, 2) => assumptions.iter().any(
                        |a| matches!(a, Restrict::AbsLe(w) if exprs_eq_or_neg(w, base)),
                    ),
                    _ => false,
                }
            }
            _ => always_positive_expr(u),
        },
        Restrict::Ne(u) => always_positive_expr(u) || always_negative_expr(u),
        Restrict::AbsLe(_) => false,
    }
}

fn exprs_eq_or_neg(a: &Expr, b: &Expr) -> bool {
    a == b || matches!((a, b), (Expr::Neg(inner), other) | (other, Expr::Neg(inner)) if inner.as_ref() == other)
}

fn exprs_neg_equal(a: &Expr, b: &Expr) -> bool {
    exprs_eq_or_neg(a, b)
}

fn always_negative_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Number(value) => value.numer() < 0,
        Expr::Neg(inner) => always_positive_expr(inner),
        _ => match RationalFunction::from_expr(expr) {
            Ok(function) => {
                if function.numerator.is_zero() {
                    return false;
                }
                let num_sign = poly_sign_everywhere(&function.numerator);
                let den_sign = poly_sign_everywhere(&function.denominator);
                num_sign.is_some()
                    && den_sign.is_some()
                    && num_sign != den_sign
            }
            Err(_) => false,
        },
    }
}

fn always_nonzero(expr: &Expr) -> bool {
    always_positive_expr(expr)
        || always_negative_expr(expr)
        || match expr {
            Expr::Abs(inner) => always_nonzero(inner),
            Expr::Mul(a, b) | Expr::Div(a, b) => always_nonzero(a) && always_nonzero(b),
            Expr::Pow(base, _) => always_nonzero(base),
            _ => false,
        }
}

fn always_nonneg(expr: &Expr) -> bool {
    always_positive_expr(expr)
        || match expr {
            Expr::Number(value) => value.is_zero(),
            Expr::Abs(_) => true,
            Expr::Sqrt(inner) => entire_everywhere(inner),
            Expr::Pow(base, by) => *by % 2 == 0 && entire_everywhere(base),
            Expr::Mul(a, b) => {
                (always_nonneg(a) && always_nonneg(b))
                    || (always_negative_expr(a) && always_negative_expr(b))
            }
            Expr::Add(a, b) => always_nonneg(a) && always_nonneg(b),
            Expr::Neg(inner) => always_negative_expr(inner),
            _ => false,
        }
}

// ---------------------------------------------------------------------
// The canonical form. A sum of terms, each a rational-function
// coefficient times one exponential `e^(exponent canon)` times
// integer powers of atoms keyed by length-prefixed renderings of
// their argument canons. Normalization folds exponentials by adding
// exponents, reduces `cos^2` through `sin^2 + cos^2 = 1` per
// argument, folds even powers of square roots and absolute values
// of rational arguments, and merges like terms. Two expressions
// with equal canons are equal wherever both are defined; unequal
// canons settle nothing, and red needs a point where the values are
// certainly different (see `apart_somewhere`).

#[derive(Clone)]
struct CalcTerm {
    coeff: RationalFunction,
    exp: Option<Box<CalcCanon>>,
    atoms: std::collections::BTreeMap<String, i64>,
    args: std::collections::BTreeMap<String, CalcCanon>,
}

#[derive(Clone)]
struct CalcCanon {
    terms: Vec<CalcTerm>,
}

const CALC_MAX_TERMS: usize = 128;
const CALC_MAX_ATOMS: usize = 24;

fn poly_key(poly: &Polynomial) -> String {
    if poly.is_zero() {
        return "Z".to_string();
    }
    let degree = poly.degree().unwrap_or(0);
    let mut out = format!("d{degree}");
    for power in 0..=degree {
        let coeff = poly.coeff(power);
        out.push_str(&format!(";{}/{}", coeff.numer(), coeff.denom()));
    }
    out
}

fn rf_key(function: &RationalFunction) -> String {
    let mut out = poly_key(&function.numerator);
    out.push('|');
    out.push_str(&poly_key(&function.denominator));
    out
}

/// The same function in lowest terms over a monic denominator, so equal
/// functions are written alike and get one key. Cancelled factors stay in
/// the exclusions; where a form is defined is settled apart from its value.
fn rf_lowest(function: &RationalFunction) -> Option<RationalFunction> {
    let shared = function.numerator.gcd_poly(&function.denominator).ok()?;
    let (mut numerator, mut denominator) = (function.numerator.clone(), function.denominator.clone());
    if shared.degree().unwrap_or(0) > 0 {
        numerator = numerator.div_exact(&shared).ok()?;
        denominator = denominator.div_exact(&shared).ok()?;
    }
    let lead = denominator.leading();
    Some(RationalFunction {
        numerator: numerator.divide(lead).ok()?,
        denominator: denominator.divide(lead).ok()?,
        exclusions: function.exclusions.clone(),
    })
}

fn push_lp(out: &mut String, part: &str) {
    out.push_str(&part.len().to_string());
    out.push(':');
    out.push_str(part);
    out.push(';');
}

fn render_calc(canon: &CalcCanon) -> String {
    let mut out = format!("C{}", canon.terms.len());
    for term in &canon.terms {
        out.push(';');
        push_lp(&mut out, &rf_key(&term.coeff));
        match &term.exp {
            None => push_lp(&mut out, ""),
            Some(exponent) => push_lp(&mut out, &render_calc(exponent)),
        }
        out.push_str(&term.atoms.len().to_string());
        out.push(';');
        for (key, power) in &term.atoms {
            push_lp(&mut out, key);
            out.push_str(&power.to_string());
            out.push(';');
        }
    }
    out
}

fn atom_key(tag: &str, arg: &CalcCanon) -> String {
    let mut key = String::from(tag);
    key.push('(');
    key.push_str(&render_calc(arg));
    key.push(')');
    key
}

fn calc_is_zero(canon: &CalcCanon) -> bool {
    canon.terms.is_empty()
}

fn calc_zero_canon() -> CalcCanon {
    CalcCanon { terms: Vec::new() }
}

fn calc_const_canon(coeff: RationalFunction) -> CalcCanon {
    if coeff.numerator.is_zero() {
        return calc_zero_canon();
    }
    CalcCanon {
        terms: vec![CalcTerm {
            coeff,
            exp: None,
            atoms: std::collections::BTreeMap::new(),
            args: std::collections::BTreeMap::new(),
        }],
    }
}

/// The constant rational value of a one-term canon, when it is a
/// plain number. The variable's own canon is not constant, so root
/// and absolute folds below never trade on the variable itself.
fn calc_rational_canon(canon: &CalcCanon) -> Option<&RationalFunction> {
    if canon.terms.len() != 1 {
        return None;
    }
    let term = &canon.terms[0];
    let numerator_constant = term.coeff.numerator.degree().is_none_or(|degree| degree == 0);
    let denominator_constant = term.coeff.denominator.degree() == Some(0);
    if term.exp.is_none()
        && term.atoms.is_empty()
        && numerator_constant
        && denominator_constant
    {
        Some(&term.coeff)
    } else {
        None
    }
}

fn term_sort_key(term: &CalcTerm) -> String {
    let mut out = String::new();
    match &term.exp {
        None => push_lp(&mut out, ""),
        Some(exponent) => push_lp(&mut out, &render_calc(exponent)),
    }
    out.push_str(&term.atoms.len().to_string());
    out.push(';');
    for (key, power) in &term.atoms {
        push_lp(&mut out, key);
        out.push_str(&power.to_string());
        out.push(';');
    }
    out
}

fn calc_terms_equal(a: &CalcTerm, b: &CalcTerm) -> bool {
    ratfunc_eq(&a.coeff, &b.coeff) && calc_like_terms(a, b)
}

/// Whether two terms differ at most in their coefficients.
fn calc_like_terms(a: &CalcTerm, b: &CalcTerm) -> bool {
    if a.atoms != b.atoms {
        return false;
    }
    match (&a.exp, &b.exp) {
        (None, None) => true,
        (Some(x), Some(y)) => calc_canon_eq(x, y),
        _ => false,
    }
}

fn calc_canon_eq(a: &CalcCanon, b: &CalcCanon) -> bool {
    a.terms.len() == b.terms.len()
        && a.terms
            .iter()
            .zip(b.terms.iter())
            .all(|(x, y)| calc_terms_equal(x, y))
}

fn calc_neg(canon: &CalcCanon) -> Option<CalcCanon> {
    let minus_one = RationalFunction::constant(Rational::new(-1, 1)?);
    let mut out = canon.clone();
    for term in &mut out.terms {
        term.coeff = term.coeff.mul(&minus_one).ok()?;
    }
    Some(out)
}

fn calc_add(a: &CalcCanon, b: &CalcCanon, subtract: bool) -> Option<CalcCanon> {
    if a.terms.len() + b.terms.len() > CALC_MAX_TERMS {
        return None;
    }
    let mut terms = a.terms.clone();
    if subtract {
        terms.extend(calc_neg(b)?.terms);
    } else {
        terms.extend(b.terms.iter().cloned());
    }
    calc_normalize(terms, true)
}

fn calc_mul(a: &CalcCanon, b: &CalcCanon) -> Option<CalcCanon> {
    if a.terms.len().checked_mul(b.terms.len()).is_none_or(|n| n > CALC_MAX_TERMS) {
        return None;
    }
    let mut terms = Vec::with_capacity(a.terms.len() * b.terms.len());
    for left in &a.terms {
        for right in &b.terms {
            terms.push(calc_term_mul(left, right)?);
        }
    }
    calc_normalize(terms, true)
}

fn calc_term_pow(term: &CalcTerm, by: i32) -> Option<CalcTerm> {
    let coeff = match term.coeff.pow(by) {
        Ok(coeff) => coeff,
        // A number may go past the power a polynomial may.
        Err(_) => {
            let number = calc_rational_canon(&calc_const_canon(term.coeff.clone()))?.numerator.coeff(0);
            let below = term.coeff.denominator.coeff(0);
            RationalFunction::constant(number.over(below)?.pow(by)?)
        }
    };
    let exp = match &term.exp {
        None => None,
        Some(exponent) => {
            let factor =
                calc_const_canon(RationalFunction::constant(Rational::from_int(i128::from(by))));
            let scaled = calc_mul(exponent, &factor)?;
            if calc_is_zero(&scaled) {
                None
            } else {
                Some(Box::new(scaled))
            }
        }
    };
    let mut atoms: std::collections::BTreeMap<String, i64> = std::collections::BTreeMap::new();
    for (key, power) in &term.atoms {
        let scaled = power.checked_mul(i64::from(by))?;
        if scaled != 0 {
            atoms.insert(key.clone(), scaled);
        }
    }
    Some(CalcTerm {
        coeff,
        exp,
        atoms,
        args: term.args.clone(),
    })
}

fn calc_term_mul(a: &CalcTerm, b: &CalcTerm) -> Option<CalcTerm> {
    let coeff = a.coeff.mul(&b.coeff).ok()?;
    let exp = match (&a.exp, &b.exp) {
        (None, None) => None,
        (Some(e), None) => Some(e.clone()),
        (None, Some(e)) => Some(e.clone()),
        (Some(x), Some(y)) => Some(Box::new(calc_add(x, y, false)?)),
    };
    let mut atoms = a.atoms.clone();
    let mut args = a.args.clone();
    for (key, power) in &b.atoms {
        let total = atoms.get(key).copied().unwrap_or(0).checked_add(*power)?;
        if total == 0 {
            atoms.remove(key);
            args.remove(key);
        } else {
            atoms.insert(key.clone(), total);
            if let Some(arg) = b.args.get(key) {
                args.insert(key.clone(), arg.clone());
            }
        }
    }
    if atoms.len() > CALC_MAX_ATOMS {
        return None;
    }
    Some(CalcTerm {
        coeff,
        exp,
        atoms,
        args,
    })
}

fn calc_term_inverse(term: &CalcTerm) -> Option<CalcTerm> {
    let coeff = RationalFunction::constant(Rational::ONE)
        .div(&term.coeff)
        .ok()?;
    let exp = match &term.exp {
        None => None,
        Some(e) => Some(Box::new(calc_neg(e)?)),
    };
    let mut atoms: std::collections::BTreeMap<String, i64> = std::collections::BTreeMap::new();
    for (key, power) in &term.atoms {
        atoms.insert(key.clone(), power.checked_neg()?);
    }
    Some(CalcTerm {
        coeff,
        exp,
        atoms,
        args: term.args.clone(),
    })
}

fn calc_div(a: &CalcCanon, b: &CalcCanon) -> Option<CalcCanon> {
    if b.terms.len() != 1 {
        return None;
    }
    let divisor = CalcCanon {
        terms: vec![calc_term_inverse(&b.terms[0])?],
    };
    calc_mul(a, &divisor)
}

/// `(x^2 + 1)^10`, too long to multiply out, kept as a power of its base.
fn tall_power(base: &CalcCanon, by: i32) -> Option<CalcCanon> {
    let function = calc_function(base)?;
    let degree = function.numerator.degree()?;
    let whole = function.denominator.degree() == Some(0);
    let tall = degree * usize::try_from(by).ok()? > MAX_DEGREE;
    (whole && degree > 0 && tall)
        .then(|| CalcCanon { terms: vec![calc_atom_term("w", base, i64::from(by))] })
}

/// The smallest of each tall power is taken out of every term, where it does
/// not change whether the sum is zero, and what is left is multiplied out.
fn lower_powers(canon: CalcCanon) -> Option<CalcCanon> {
    let mut least: std::collections::BTreeMap<String, (i64, CalcCanon)> = Default::default();
    for (key, arg) in canon.terms.iter().flat_map(|term| &term.args) {
        if key.starts_with("w(") {
            let of = |term: &CalcTerm| term.atoms.get(key).copied().unwrap_or(0);
            let low = canon.terms.iter().map(of).min()?;
            least.insert(key.clone(), (low, arg.clone()));
        }
    }
    if least.is_empty() {
        return Some(canon);
    }
    let mut terms = Vec::new();
    for mut term in canon.terms {
        for (key, (low, arg)) in &least {
            let over = term.atoms.remove(key).unwrap_or(0).checked_sub(*low)?;
            term.args.remove(key);
            if calc_function(arg)?.numerator.degree()? * usize::try_from(over).ok()? > MAX_DEGREE {
                return None;
            }
            let factor = calc_function(arg)?.pow(i32::try_from(over).ok()?).ok()?;
            term.coeff = term.coeff.mul(&factor).ok()?;
        }
        terms.push(term);
    }
    calc_normalize(terms, true)
}

fn calc_pow(base: &CalcCanon, by: i32) -> Option<CalcCanon> {
    if by == 0 {
        return Some(calc_const_canon(RationalFunction::constant(Rational::ONE)));
    }
    if by < 0 {
        if base.terms.len() != 1 {
            return None;
        }
        let inverse = CalcCanon {
            terms: vec![calc_term_inverse(&base.terms[0])?],
        };
        return calc_pow(&inverse, by.checked_neg()?);
    }
    if calc_is_zero(base) {
        return Some(calc_zero_canon());
    }
    if let Some(power) = tall_power(base, by) {
        return Some(power);
    }
    if let [term] = base.terms.as_slice() {
        return calc_normalize(vec![calc_term_pow(term, by)?], false);
    }
    if by > 16 {
        return None;
    }
    let mut out = calc_const_canon(RationalFunction::constant(Rational::ONE));
    for _ in 0..by {
        out = calc_mul(&out, base)?;
    }
    Some(out)
}

fn calc_normalize(mut terms: Vec<CalcTerm>, reduce_trig: bool) -> Option<CalcCanon> {
    // Per-term folding: zero powers out, a zero exponent out, even
    // powers of rational roots and absolute values folded into the
    // coefficient, and `cos^2` reduced through `sin^2 + cos^2 = 1`.
    let mut splits = 0usize;
    let mut index = 0usize;
    while index < terms.len() {
        if terms.len() > CALC_MAX_TERMS {
            return None;
        }
        let term = &mut terms[index];
        term.atoms.retain(|_, power| *power != 0);
        if term
            .exp
            .as_ref()
            .is_some_and(|exponent| calc_is_zero(exponent))
        {
            term.exp = None;
        }
        calc_open_logs(term)?;
        // Even root and absolute powers of rational arguments.
        let keys: Vec<String> = term.atoms.keys().cloned().collect();
        for key in keys {
            let sized = key.starts_with("a(");
            let Some(whole) = (if sized { Some(2) } else { root_index(&key) }) else {
                continue;
            };
            let Some(arg) = term.args.get(&key).cloned() else {
                continue;
            };
            let power = term.atoms.get(&key).copied().unwrap_or(0);
            let Some(rational) = calc_function(&arg) else {
                // `sqrt(pi)^3 = pi sqrt(pi)`
                if !sized && matches!(arg.terms.as_slice(), [only] if only.atoms.contains_key("p")) {
                    *term.atoms.entry("p".to_string()).or_insert(0) += power.div_euclid(whole);
                    term.atoms.insert(key, power.rem_euclid(whole));
                    term.atoms.retain(|_, power| *power != 0);
                }
                continue;
            };
            if sized && calc_rational_canon(&arg).is_some() {
                // `|c|^p` for a constant `c` is the plain power of
                // `|c|`; the atom leaves the term entirely.
                if power.abs() > 16 {
                    return None;
                }
                let value = rational
                    .numerator
                    .coeff(0)
                    .over(rational.denominator.coeff(0));
                let Some(value) = value else {
                    continue;
                };
                let magnitude = if value.numer() < 0 {
                    value.negated()?
                } else {
                    value
                };
                let power_int = i32::try_from(power).ok()?;
                let raised = RationalFunction::constant(magnitude).pow(power_int);
                let raised = match raised {
                    Ok(raised) => raised,
                    Err(_) => return None,
                };
                term.coeff = term.coeff.mul(&raised).ok()?;
                term.atoms.remove(&key);
                term.args.remove(&key);
                continue;
            }
            // A root of a negative constant is undefined over the
            // reals, so no fold is claimed for it.
            let root_value = calc_rational_canon(&arg).and_then(|constant| {
                constant.numerator.coeff(0).over(constant.denominator.coeff(0))
            });
            if root_value.is_some_and(|value| value.numer() < 0) {
                continue;
            }
            let quotient = power.div_euclid(whole);
            let remainder = power.rem_euclid(whole);
            if quotient != 0 {
                if quotient.abs() > 8 {
                    return None;
                }
                // `sqrt(u)^2 = u`, and `|u|^2 = u^2`.
                let pairs = if sized { 2 * quotient } else { quotient };
                let factor = rational.pow(i32::try_from(pairs).ok()?);
                let scaled = match factor {
                    Ok(factor) => term.coeff.mul(&factor).ok()?,
                    Err(_) => return None,
                };
                term.coeff = scaled;
            }
            if remainder == 0 {
                term.atoms.remove(&key);
                term.args.remove(&key);
            } else {
                term.atoms.insert(key, remainder);
            }
        }
        // One `cos^2` reduction splits this term in two.
        let cos_key = if reduce_trig {
            terms[index]
                .atoms
                .iter()
                .find(|(key, power)| key.starts_with("c(") && **power >= 2)
                .map(|(key, _)| key.clone())
        } else {
            None
        };
        if let Some(cos_key) = cos_key {
            splits += 1;
            if splits > 64 {
                return None;
            }
            let mut reduced = terms[index].clone();
            let mut sin_key = cos_key.clone();
            sin_key.replace_range(0..1, "s");
            let arg = terms[index].args.get(&cos_key).cloned()?;
            // First copy: `cos^(p-2)` with the original coefficient.
            *terms[index].atoms.get_mut(&cos_key).unwrap() -= 2;
            if terms[index].atoms[&cos_key] == 0 {
                terms[index].atoms.remove(&cos_key);
                terms[index].args.remove(&cos_key);
            }
            // Second copy: `- sin^(q+2) * cos^(p-2)`.
            let sin_power = reduced.atoms.get(&sin_key).copied().unwrap_or(0);
            *reduced.atoms.get_mut(&cos_key).unwrap() -= 2;
            if reduced.atoms[&cos_key] == 0 {
                reduced.atoms.remove(&cos_key);
                reduced.args.remove(&cos_key);
            }
            reduced
                .atoms
                .insert(sin_key.clone(), sin_power.checked_add(2)?);
            reduced.args.insert(sin_key, arg);
            let minus_one = RationalFunction::constant(Rational::new(-1, 1)?);
            reduced.coeff = reduced.coeff.mul(&minus_one).ok()?;
            terms.insert(index + 1, reduced);
        }
        // `sqrt(1 + pi)^2` is the sum it is the root of.
        let rooted = terms[index].atoms.iter().find_map(|(key, power)| {
            let arg = terms[index].args.get(key)?;
            (reduce_trig && arg.terms.len() > 1 && *power >= root_index(key)?)
                .then(|| (key.clone(), arg.clone()))
        });
        if let Some((key, sum)) = rooted {
            splits += 1;
            if splits > 64 {
                return None;
            }
            let mut rest = terms.remove(index);
            *rest.atoms.get_mut(&key)? -= root_index(&key)?;
            for part in &sum.terms {
                terms.insert(index, calc_term_mul(&rest, part)?);
            }
            // The parts are folded in their turn.
            continue;
        }
        index += 1;
    }
    terms.retain(|term| !term.coeff.numerator.is_zero());
    terms.sort_by_key(term_sort_key);
    // Merge adjacent terms with the same atoms and an equal exponent.
    let mut merged: Vec<CalcTerm> = Vec::with_capacity(terms.len());
    for term in terms {
        if let Some(last) = merged.last_mut() {
            if calc_like_terms(last, &term) {
                last.coeff = last.coeff.add(&term.coeff, false).ok()?;
                continue;
            }
        }
        merged.push(term);
    }
    merged.retain(|term| !term.coeff.numerator.is_zero());
    if merged.len() > CALC_MAX_TERMS {
        return None;
    }
    for term in &mut merged {
        term.coeff = rf_lowest(&term.coeff)?;
    }
    Some(CalcCanon { terms: merged })
}

/// Takes `e^(n ln u)` out of an exponent as `u^n`, and small fractional
/// powers of a number as its root.
fn calc_open_logs(term: &mut CalcTerm) -> Option<()> {
    let Some(exponent) = term.exp.take() else {
        return Some(());
    };
    let mut kept = exponent.terms;
    let mut at = 0;
    while at < kept.len() {
        let part = &kept[at];
        let under = part.args.values().next().and_then(calc_function);
        let lone = part.exp.is_none()
            && part.atoms.len() == 1
            && part.atoms.iter().all(|(key, by)| key.starts_with("l(") && *by == 1);
        // The part of the power that does not hang on `x`: 1 in `2^(x+1)`.
        let fixed = (part.coeff.denominator.degree() == Some(0))
            .then(|| part.coeff.numerator.coeff(0).over(part.coeff.denominator.coeff(0)))
            .flatten();
        let (Some(fixed), Some(under), true) = (fixed, under, lone) else {
            at += 1;
            continue;
        };
        let constant = calc_rational_canon(&calc_const_canon(under.clone())).is_some();
        let whole = fixed.numer().div_euclid(fixed.denom());
        let part_root = constant && (2..=6).contains(&fixed.denom());
        if !(fixed.denom() == 1 || part_root) || whole.abs() > 64 {
            at += 1;
            continue;
        }
        term.coeff = term.coeff.mul(&under.pow(i32::try_from(whole).ok()?).ok()?).ok()?;
        if part_root {
            let arg = calc_const_canon(under);
            let key = atom_key(root_tag(i64::try_from(fixed.denom()).ok()?)?, &arg);
            let times = i64::try_from(fixed.numer().rem_euclid(fixed.denom())).ok()?;
            *term.atoms.entry(key.clone()).or_insert(0) += times;
            term.args.insert(key, arg);
        }
        let left = part.coeff.add(&RationalFunction::constant(fixed), true).ok()?;
        if left.numerator.is_zero() {
            kept.remove(at);
        } else {
            kept[at].coeff = left;
            at += 1;
        }
    }
    if !kept.is_empty() {
        term.exp = Some(Box::new(CalcCanon { terms: kept }));
    }
    Some(())
}

fn calc_atom_term(tag: &str, arg: &CalcCanon, power: i64) -> CalcTerm {
    let key = atom_key(tag, arg);
    let mut atoms = std::collections::BTreeMap::new();
    let mut args = std::collections::BTreeMap::new();
    if power != 0 {
        atoms.insert(key.clone(), power);
        args.insert(key, arg.clone());
    }
    CalcTerm {
        coeff: RationalFunction::constant(Rational::ONE),
        exp: None,
        atoms,
        args,
    }
}

fn calc_canon_top(expr: &Expr) -> Option<CalcCanon> {
    calc_canon(expr, 4)
}

/// The canonical form of a written expression, bounded in nesting
/// depth and term count; `None` is grey, never a guess.
pub(super) fn calc_exprs_equal(a: &Expr, b: &Expr) -> bool {
    calc_gap(a, b).is_some_and(|gap| calc_is_zero(&gap))
}

fn calc_canon(expr: &Expr, depth: u32) -> Option<CalcCanon> {
    // A flat sum is one Add/Sub spine as deep as it has terms. Walking it
    // recursively costs a frame per term (each frame holds whole canonical
    // forms), which overflows a 1 MiB thread at the parser's depth cap.
    // Fold the spine on a heap stack instead; normalization is canonical,
    // so the left-to-right fold is the written chain's own order.
    if !matches!(expr, Expr::Add(..) | Expr::Sub(..)) {
        return calc_canon_node(expr, depth);
    }
    enum Work<'a> {
        Visit(&'a Expr),
        Combine(bool),
    }
    let mut work = vec![Work::Visit(expr)];
    let mut values: Vec<CalcCanon> = Vec::new();
    while let Some(item) = work.pop() {
        match item {
            Work::Visit(node) => match node {
                Expr::Add(a, b) => {
                    work.push(Work::Combine(false));
                    work.push(Work::Visit(b));
                    work.push(Work::Visit(a));
                }
                Expr::Sub(a, b) => {
                    work.push(Work::Combine(true));
                    work.push(Work::Visit(b));
                    work.push(Work::Visit(a));
                }
                other => values.push(calc_canon(other, depth)?),
            },
            Work::Combine(subtract) => {
                let b = values.pop()?;
                let a = values.pop()?;
                values.push(calc_add(&a, &b, subtract)?);
            }
        }
    }
    values.pop()
}

fn calc_canon_node(expr: &Expr, depth: u32) -> Option<CalcCanon> {
    match expr {
        Expr::Number(value) => Some(calc_const_canon(RationalFunction::constant(*value))),
        Expr::X => {
            let function = RationalFunction::from_expr(expr).ok()?;
            Some(calc_const_canon(function))
        }
        Expr::E => {
            if depth == 0 {
                return None;
            }
            let mut term = calc_atom_term("p", &calc_zero_canon(), 0);
            term.exp = Some(Box::new(calc_const_canon(RationalFunction::constant(
                Rational::ONE,
            ))));
            Some(CalcCanon { terms: vec![term] })
        }
        Expr::Pi => {
            let mut atoms = std::collections::BTreeMap::new();
            atoms.insert("p".to_string(), 1i64);
            Some(CalcCanon {
                terms: vec![CalcTerm {
                    coeff: RationalFunction::constant(Rational::ONE),
                    exp: None,
                    atoms,
                    args: std::collections::BTreeMap::new(),
                }],
            })
        }
        Expr::Neg(inner) => calc_neg(&calc_canon(inner, depth)?),
        Expr::Add(a, b) => calc_add(&calc_canon(a, depth)?, &calc_canon(b, depth)?, false),
        Expr::Sub(a, b) => calc_add(&calc_canon(a, depth)?, &calc_canon(b, depth)?, true),
        Expr::Mul(a, b) => calc_mul(&calc_canon(a, depth)?, &calc_canon(b, depth)?),
        Expr::Div(a, b) => calc_div(&calc_canon(a, depth)?, &calc_canon(b, depth)?),
        Expr::Pow(base, by) => {
            let base_canon = calc_canon(base, depth)?;
            if base_canon.terms.len() == 1 {
                // A monomial power stays a monomial (`1/cos^2` must
                // not reduce through `sin^2 + cos^2 = 1` here, or a
                // later division by it has no single term to invert).
                if let Some(power) = tall_power(&base_canon, *by) {
                    return Some(power);
                }
                let term = calc_term_pow(&base_canon.terms[0], *by)?;
                return calc_normalize(vec![term], false);
            }
            calc_pow(&base_canon, *by)
        }
        Expr::Exp(base, by) => calc_exp_canon(base, by, depth),
        Expr::Log { base, arg } => calc_log_canon(base, arg, depth),
        Expr::Sqrt(inner) => {
            if depth == 0 {
                return None;
            }
            calc_root(&calc_canon(inner, depth - 1)?, 2)
        }
        Expr::Abs(inner) => {
            if depth == 0 {
                return None;
            }
            if !inner.names_x() {
                // A number's size is the number or its opposite.
                if let Some(negative) = super::definite::is_negative(inner) {
                    let inside = calc_canon(inner, depth)?;
                    return if negative { calc_neg(&inside) } else { Some(inside) };
                }
            }
            let arg = calc_canon(inner, depth - 1)?;
            let term = calc_atom_term("a", &arg, 1);
            calc_normalize(vec![term], true)
        }
        Expr::Sin(arg) => calc_trig_canon(arg, depth, 1, 0),
        Expr::Cos(arg) => calc_trig_canon(arg, depth, 0, 1),
        Expr::Tan(arg) => calc_trig_canon(arg, depth, 1, -1),
        Expr::Sec(arg) => calc_trig_canon(arg, depth, 0, -1),
        Expr::Csc(arg) => calc_trig_canon(arg, depth, -1, 0),
        Expr::Cot(arg) => calc_trig_canon(arg, depth, -1, 1),
        Expr::Asin(arg) => calc_named_atom_canon("as", arg, depth),
        Expr::Acos(arg) => calc_named_atom_canon("ac", arg, depth),
        Expr::Atan(arg) => calc_named_atom_canon("at", arg, depth),
        Expr::Angle(..) => None,
    }
}

fn calc_exp_canon(base: &Expr, by: &Expr, depth: u32) -> Option<CalcCanon> {
    if depth == 0 {
        return None;
    }
    if matches!(base, Expr::E) {
        let exponent = calc_canon(by, depth - 1)?;
        let mut term = calc_atom_term("p", &calc_zero_canon(), 0);
        term.exp = Some(Box::new(exponent));
        return calc_normalize(vec![term], true);
    }
    // A fractional power is a power of a root.
    if let Some(power) = fraction_power(base, by) {
        let root = calc_root(&calc_canon(base, depth - 1)?, i64::try_from(power.denom()).ok()?)?;
        let [term] = root.terms.as_slice() else {
            return None;
        };
        let raised = calc_term_pow(term, i32::try_from(power.numer()).ok()?)?;
        return calc_normalize(vec![raised], false);
    }
    if matches!(base, Expr::X) {
        return None;
    }
    let value = base.constant()?;
    if value.numer() <= 0 {
        return None;
    }
    if value == Rational::ONE {
        return Some(calc_const_canon(RationalFunction::constant(Rational::ONE)));
    }
    // `a^u = e^(u * ln a)` with `ln a` an atom over the constant canon.
    let base_canon = calc_const_canon(RationalFunction::constant(value));
    let ln_atom = calc_atom_term("l", &base_canon, 1);
    let ln_canon = calc_normalize(vec![ln_atom], true)?;
    let exponent_term = calc_canon(by, depth - 1)?;
    let exponent = calc_mul(&exponent_term, &ln_canon)?;
    let mut term = calc_atom_term("p", &calc_zero_canon(), 0);
    term.exp = Some(Box::new(exponent));
    calc_normalize(vec![term], true)
}

/// Which root an atom is: `q(u)` the second, `r3(u)` the third.
fn root_index(key: &str) -> Option<i64> {
    match key.split_once('(')?.0 {
        "q" => Some(2),
        "r3" => Some(3),
        "r4" => Some(4),
        "r5" => Some(5),
        "r6" => Some(6),
        _ => None,
    }
}

/// The exponent of a small fractional power.
fn fraction_power(base: &Expr, by: &Expr) -> Option<Rational> {
    if matches!(base, Expr::E) {
        return None;
    }
    let power = by.constant()?;
    (2..=6).contains(&power.denom()).then_some(power)
}

/// The `index`-th root of a canon. A number under it is split into primes and
/// powers of `e` and `pi` come out, so `sqrt(8 x)` and `2 sqrt(2) sqrt(x)` are
/// written alike.
fn calc_root(arg: &CalcCanon, index: i64) -> Option<CalcCanon> {
    let tag = root_tag(index)?;
    if calc_is_zero(arg) {
        return Some(calc_zero_canon());
    }
    let atom = |arg: &CalcCanon| calc_normalize(vec![calc_atom_term(tag, arg, 1)], true);
    let [term] = arg.terms.as_slice() else {
        return atom(arg);
    };
    // The number in front, which must be positive to come out of an even root.
    let mut size = term.coeff.numerator.coeff(term.coeff.numerator.degree()?);
    size = size.over(term.coeff.denominator.coeff(term.coeff.denominator.degree()?))?;
    let number = calc_rational_canon(&calc_const_canon(term.coeff.clone())).is_some();
    if size.numer() < 0 && index % 2 == 0 {
        if number && term.atoms.is_empty() {
            return None;
        }
        size = size.negated()?;
    }
    let Some(mut root) = number_root(size, index) else {
        return atom(arg);
    };
    let mut left = term.clone();
    let over = RationalFunction::constant(Rational::ONE.over(size)?);
    left.coeff = left.coeff.mul(&over).ok()?;
    if let Some(exponent) = left.exp.take() {
        let share = calc_const_canon(RationalFunction::constant(Rational::new(
            1,
            i128::from(index),
        )?));
        let mut out = calc_atom_term("p", &calc_zero_canon(), 0);
        out.exp = Some(Box::new(calc_mul(&exponent, &share)?));
        root = calc_mul(&root, &calc_normalize(vec![out], true)?)?;
    }
    if let Some(power) = left.atoms.remove("p") {
        let pi = calc_canon(&Expr::Pi, 0)?;
        let mut out = calc_atom_term(tag, &pi, power.rem_euclid(index));
        if power.div_euclid(index) != 0 {
            out.atoms.insert("p".to_string(), power.div_euclid(index));
        }
        root = calc_mul(&root, &CalcCanon { terms: vec![out] })?;
    }
    let left = calc_normalize(vec![left], false)?;
    match calc_rational_canon(&left) {
        Some(one) if one.numerator.coeff(0) == one.denominator.coeff(0) => Some(root),
        _ => calc_mul(&root, &atom(&left)?),
    }
}

fn root_tag(index: i64) -> Option<&'static str> {
    Some(match index {
        2 => "q",
        3 => "r3",
        4 => "r4",
        5 => "r5",
        6 => "r6",
        _ => return None,
    })
}

/// The root of a number, its primes apart: `sqrt(n/d)` is `sqrt(n d)/d`. A
/// negative number has only odd roots.
fn number_root(value: Rational, index: i64) -> Option<CalcCanon> {
    let mut root = calc_const_canon(RationalFunction::constant(Rational::ONE));
    for (part, up) in [(value.numer().checked_abs()?, true), (value.denom(), false)] {
        for (prime, times) in primes(part)? {
            let times = i64::try_from(times).ok()? * if up { 1 } else { -1 };
            let (whole, left) = (times.div_euclid(index), times.rem_euclid(index));
            let number = RationalFunction::constant(Rational::from_int(prime));
            let outside = number.pow(i32::try_from(whole).ok()?).ok()?;
            root = calc_mul(&root, &calc_const_canon(outside))?;
            if left != 0 {
                let shared = gcd_small(left, index);
                let under = calc_const_canon(number);
                let atom = calc_atom_term(root_tag(index / shared)?, &under, left / shared);
                root = calc_mul(&root, &CalcCanon { terms: vec![atom] })?;
            }
        }
    }
    if value.numer() < 0 { calc_neg(&root) } else { Some(root) }
}

fn gcd_small(a: i64, b: i64) -> i64 {
    if b == 0 { a } else { gcd_small(b, a % b) }
}

fn calc_log_canon(base: &Expr, arg: &Expr, depth: u32) -> Option<CalcCanon> {
    if depth == 0 {
        return None;
    }
    let arg_canon = calc_canon(arg, depth - 1)?;
    if matches!(base, Expr::E) {
        return calc_ln(&arg_canon);
    }
    if matches!(base, Expr::X) {
        return None;
    }
    let value = base.constant()?;
    if value.numer() <= 0 || value == Rational::ONE {
        return None;
    }
    // `log_a(u) = ln(u) / ln(a)`, an atom ratio.
    let ln_base = calc_ln(&calc_const_canon(RationalFunction::constant(value)))?;
    calc_div(&calc_ln(&arg_canon)?, &ln_base)
}

/// The natural logarithm of a canon. A number is split into its primes, so
/// `ln 4` is `2 ln 2`, and a power of e comes out whole.
fn calc_ln(arg: &CalcCanon) -> Option<CalcCanon> {
    let atom = |arg: &CalcCanon| calc_normalize(vec![calc_atom_term("l", arg, 1)], true);
    let [term] = arg.terms.as_slice() else {
        return if calc_is_zero(arg) { None } else { atom(arg) };
    };
    let number = calc_const_canon(term.coeff.clone());
    let Some(constant) = calc_rational_canon(&number) else {
        return atom(arg);
    };
    let value = constant.numerator.coeff(0).over(constant.denominator.coeff(0))?;
    if value.numer() <= 0 {
        return None;
    }
    let mut out = term.exp.as_deref().cloned().unwrap_or_else(calc_zero_canon);
    for (key, power) in &term.atoms {
        // `pi` and the roots of positive numbers come apart as well.
        let (inside, index) = match root_index(key) {
            Some(index) if calc_rational_canon(term.args.get(key)?).is_some() => {
                (term.args.get(key)?.clone(), index)
            }
            None if key == "p" => (calc_canon(&Expr::Pi, 0)?, 1),
            _ => return atom(arg),
        };
        let share = Rational::new(i128::from(*power), i128::from(index))?;
        let share = calc_const_canon(RationalFunction::constant(share));
        out = calc_add(&out, &calc_mul(&atom(&inside)?, &share)?, false)?;
    }
    for (part, minus) in [(value.numer(), false), (value.denom(), true)] {
        for (prime, times) in primes(part)? {
            let prime = calc_const_canon(RationalFunction::constant(Rational::from_int(prime)));
            let times = calc_const_canon(RationalFunction::constant(Rational::from_int(times)));
            out = calc_add(&out, &calc_mul(&atom(&prime)?, &times)?, minus)?;
        }
    }
    Some(out)
}

/// The primes of a positive number, each with its power.
fn primes(mut left: i128) -> Option<Vec<(i128, i128)>> {
    if !(1..=1_000_000_000).contains(&left) {
        return None;
    }
    let mut out = Vec::new();
    let mut prime = 2;
    while left > 1 {
        if prime * prime > left {
            prime = left;
        }
        let mut times = 0;
        while left % prime == 0 {
            left /= prime;
            times += 1;
        }
        if times > 0 {
            out.push((prime, times));
        }
        prime += 1;
    }
    Some(out)
}

/// `sin(arg)^sin_power * cos(arg)^cos_power`.
fn calc_trig_canon(arg: &Expr, depth: u32, sin_power: i64, cos_power: i64) -> Option<CalcCanon> {
    let (sine, cosine) = calc_wave(&calc_canon(arg, depth.checked_sub(1)?)?)?;
    let raise = |wave: &CalcCanon, power: i64| -> Option<CalcCanon> {
        match (power, wave.terms.as_slice()) {
            (0, _) => Some(calc_const_canon(RationalFunction::constant(Rational::ONE))),
            (1.., _) => calc_pow(wave, i32::try_from(power).ok()?),
            (_, [term]) => {
                let raised = calc_term_pow(term, i32::try_from(power).ok()?)?;
                calc_normalize(vec![raised], false)
            }
            // The wave is 0 there, or a sum with no single term to invert.
            _ => None,
        }
    };
    calc_mul(&raise(&sine, sin_power)?, &raise(&cosine, cos_power)?)
}

/// The sine and cosine of an argument. Quarter turns are taken out first, so
/// `sin(x + pi/2)` is `cos x` and `cos(pi/3)` is `1/2`; then the first
/// coefficient is made positive, sine being odd and cosine even.
fn calc_wave(arg: &CalcCanon) -> Option<(CalcCanon, CalcCanon)> {
    let one = calc_const_canon(RationalFunction::constant(Rational::ONE));
    let mut arg = arg.clone();
    let mut quarters = 0;
    let mut special = None;
    if let Some(at) = arg.terms.iter().position(|term| calc_turns(term).is_some()) {
        let turns = calc_turns(&arg.terms[at])?;
        let halves = turns.times(Rational::from_int(2))?;
        let whole = halves.numer().div_euclid(halves.denom());
        quarters = whole.rem_euclid(4);
        let left = turns.minus(Rational::new(whole, 2)?)?;
        if left.is_zero() {
            arg.terms.remove(at);
        } else {
            arg.terms[at].coeff = RationalFunction::constant(left);
            special = (arg.terms.len() == 1).then_some(left);
        }
    }
    let root = |of: i128| calc_root(&calc_const_canon(RationalFunction::constant(Rational::from_int(of))), 2);
    let half = |canon: CalcCanon| calc_mul(&canon, &calc_const_canon(RationalFunction::constant(Rational::new(1, 2)?)));
    let known = match special.map(|turns| (turns.numer(), turns.denom())) {
        Some((1, 6)) => Some((half(one.clone())?, half(root(3)?)?)),
        Some((1, 4)) => Some((half(root(2)?)?, half(root(2)?)?)),
        Some((1, 3)) => Some((half(root(3)?)?, half(one.clone())?)),
        _ => None,
    };
    let (sine, cosine) = if let Some(known) = known {
        known
    } else if let Some(first) = arg.terms.first() {
        let flip = first.coeff.numerator.leading().numer() < 0;
        if flip {
            arg = calc_neg(&arg)?;
        }
        let sine = calc_normalize(vec![calc_atom_term("s", &arg, 1)], true)?;
        let cosine = calc_normalize(vec![calc_atom_term("c", &arg, 1)], true)?;
        (if flip { calc_neg(&sine)? } else { sine }, cosine)
    } else {
        (calc_zero_canon(), one)
    };
    Some(match quarters {
        0 => (sine, cosine),
        1 => (cosine, calc_neg(&sine)?),
        2 => (calc_neg(&sine)?, calc_neg(&cosine)?),
        _ => (calc_neg(&cosine)?, sine),
    })
}

/// The number of times pi a term is, when it is that and nothing else.
fn calc_turns(term: &CalcTerm) -> Option<Rational> {
    let coeff = calc_rational_canon(&calc_const_canon(term.coeff.clone()))?.clone();
    let only_pi = term.exp.is_none() && term.atoms.len() == 1 && term.atoms.get("p") == Some(&1);
    if !only_pi {
        return None;
    }
    coeff.numerator.coeff(0).over(coeff.denominator.coeff(0))
}

/// An inverse trigonometric value that is a simple part of pi.
fn calc_known_angle(tag: &str, arg: &CalcCanon) -> Option<CalcCanon> {
    let number = |n, d| Some(calc_const_canon(RationalFunction::constant(Rational::new(n, d)?)));
    let mut pi = calc_atom_term("p", &calc_zero_canon(), 0);
    pi.atoms.insert("p".to_string(), 1);
    let pi = CalcCanon { terms: vec![pi] };
    // Each turn with its sine, cosine and tangent.
    for (n, d) in [(0, 1), (1, 6), (1, 4), (1, 3), (1, 2)] {
        let angle = calc_mul(&pi, &number(n, d)?)?;
        let (sine, cosine) = calc_wave(&angle)?;
        let opposite = calc_neg(&angle)?;
        match tag {
            "as" | "at" => {
                let value = match (tag, cosine.terms.as_slice()) {
                    ("as", _) => sine,
                    (_, [_]) => calc_div(&sine, &cosine)?,
                    _ => continue,
                };
                if calc_canon_eq(&value, arg) {
                    return Some(angle);
                }
                if calc_canon_eq(&calc_neg(&value)?, arg) {
                    return Some(opposite);
                }
            }
            _ => {
                if calc_canon_eq(&cosine, arg) {
                    return Some(angle);
                }
                if calc_canon_eq(&calc_neg(&cosine)?, arg) {
                    return calc_add(&pi, &angle, true);
                }
            }
        }
    }
    None
}

fn calc_named_atom_canon(tag: &str, arg: &Expr, depth: u32) -> Option<CalcCanon> {
    if depth == 0 {
        return None;
    }
    let arg_canon = calc_canon(arg, depth - 1)?;
    if let Some(angle) = calc_known_angle(tag, &arg_canon) {
        return Some(angle);
    }
    // Arcsine and arctangent are odd.
    let flip = tag != "ac"
        && arg_canon.terms.first().is_some_and(|term| term.coeff.numerator.leading().numer() < 0);
    if flip {
        let term = calc_atom_term(tag, &calc_neg(&arg_canon)?, 1);
        return calc_neg(&calc_normalize(vec![term], true)?);
    }
    let term = calc_atom_term(tag, &arg_canon, 1);
    calc_normalize(vec![term], true)
}

/// An expression with no `x`, gathered into its plainest sum of terms.
pub(super) fn calc_tidy(expr: &Expr) -> Option<Expr> {
    fn term_expr(term: &CalcTerm) -> Option<(bool, Expr)> {
        let number = calc_rational_canon(&calc_const_canon(term.coeff.clone()))?.clone();
        let number = number.numerator.coeff(0).over(number.denominator.coeff(0))?;
        let mut over = Vec::new();
        let mut under = Vec::new();
        if number.numer().unsigned_abs() != 1 {
            over.push(Expr::Number(Rational::from_int(number.numer().checked_abs()?)));
        }
        if number.denom() != 1 {
            under.push(Expr::Number(Rational::from_int(number.denom())));
        }
        for (key, power) in &term.atoms {
            let arg = match key.as_str() {
                "p" => Box::new(Expr::Pi),
                _ => Box::new(canon_expr(term.args.get(key)?)?),
            };
            if let Some(index) = root_index(key).filter(|index| *index > 2) {
                let by = Rational::new(i128::from(*power), i128::from(index))?;
                let by_size = Expr::Number(by.abs_value()?);
                let part = Expr::Exp(arg, Box::new(by_size));
                if *power > 0 { over.push(part) } else { under.push(part) }
                continue;
            }
            let atom = match key.split('(').next()? {
                "p" => Expr::Pi,
                "s" => Expr::Sin(arg),
                "c" => Expr::Cos(arg),
                "l" => Expr::Log { base: Box::new(Expr::E), arg },
                "q" => Expr::Sqrt(arg),
                "as" => Expr::Asin(arg),
                "ac" => Expr::Acos(arg),
                "at" => Expr::Atan(arg),
                _ => return None,
            };
            let size = i32::try_from(power.checked_abs()?).ok()?;
            let part = if size == 1 { atom } else { Expr::Pow(Box::new(atom), size) };
            if *power > 0 { over.push(part) } else { under.push(part) }
        }
        if let Some(by) = &term.exp {
            let power = |by: &CalcCanon| Some(Expr::Exp(Box::new(Expr::E), Box::new(canon_expr(by)?)));
            let below = by.terms.iter().all(|term| term.coeff.numerator.coeff(0).numer() < 0);
            if below { under.push(power(&calc_neg(by)?)?) } else { over.push(power(by)?) }
        }
        let mut out = rebuild_mul(&over);
        if !under.is_empty() {
            out = Expr::Div(Box::new(out), Box::new(rebuild_mul(&under)));
        }
        Some((number.numer() < 0, out))
    }
    fn canon_expr(canon: &CalcCanon) -> Option<Expr> {
        let mut terms = canon.terms.iter().map(term_expr).collect::<Option<Vec<_>>>()?;
        // A term to add goes first when there is one.
        terms.sort_by_key(|(minus, _)| *minus);
        let mut out: Option<Expr> = None;
        for (minus, term) in terms {
            out = Some(match out {
                None if minus => Expr::Neg(Box::new(term)),
                None => term,
                Some(sum) if minus => Expr::Sub(Box::new(sum), Box::new(term)),
                Some(sum) => Expr::Add(Box::new(sum), Box::new(term)),
            });
        }
        Some(out.unwrap_or(Expr::Number(Rational::ZERO)))
    }
    canon_expr(&calc_canon_top(expr)?)
}

/// The rational function a canon is, when it is nothing more.
fn calc_function(canon: &CalcCanon) -> Option<RationalFunction> {
    match canon.terms.as_slice() {
        [] => Some(RationalFunction::constant(Rational::ZERO)),
        [term] if term.exp.is_none() && term.atoms.is_empty() => Some(term.coeff.clone()),
        _ => None,
    }
}

/// An expression as one canon over another, so that a sum underneath
/// (`1 + cos x`) is no obstacle.
fn calc_over(expr: &Expr) -> Option<(CalcCanon, CalcCanon)> {
    // The same deep Add/Sub spine as `calc_canon`: fold it on a heap stack
    // instead of spending one large frame per term.
    if !matches!(expr, Expr::Add(..) | Expr::Sub(..)) {
        return calc_over_node(expr);
    }
    enum Work<'a> {
        Visit(&'a Expr),
        Combine(bool),
    }
    let mut work = vec![Work::Visit(expr)];
    let mut values: Vec<(CalcCanon, CalcCanon)> = Vec::new();
    while let Some(item) = work.pop() {
        match item {
            Work::Visit(node) => match node {
                Expr::Add(a, b) => {
                    work.push(Work::Combine(false));
                    work.push(Work::Visit(b));
                    work.push(Work::Visit(a));
                }
                Expr::Sub(a, b) => {
                    work.push(Work::Combine(true));
                    work.push(Work::Visit(b));
                    work.push(Work::Visit(a));
                }
                other => values.push(calc_over(other)?),
            },
            Work::Combine(subtract) => {
                let (b, under_b) = values.pop()?;
                let (a, under_a) = values.pop()?;
                values.push(if calc_canon_eq(&under_a, &under_b) {
                    (calc_add(&a, &b, subtract)?, under_a)
                } else {
                    (
                        calc_add(&calc_mul(&a, &under_b)?, &calc_mul(&b, &under_a)?, subtract)?,
                        calc_mul(&under_a, &under_b)?,
                    )
                });
            }
        }
    }
    values.pop()
}

fn calc_over_node(expr: &Expr) -> Option<(CalcCanon, CalcCanon)> {
    let one = || calc_const_canon(RationalFunction::constant(Rational::ONE));
    Some(match expr {
        Expr::Neg(inner) => {
            let (top, bottom) = calc_over(inner)?;
            (calc_neg(&top)?, bottom)
        }
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let subtract = matches!(expr, Expr::Sub(..));
            let ((a, under_a), (b, under_b)) = (calc_over(a)?, calc_over(b)?);
            if calc_canon_eq(&under_a, &under_b) {
                (calc_add(&a, &b, subtract)?, under_a)
            } else {
                (
                    calc_add(&calc_mul(&a, &under_b)?, &calc_mul(&b, &under_a)?, subtract)?,
                    calc_mul(&under_a, &under_b)?,
                )
            }
        }
        Expr::Mul(a, b) => {
            let ((a, under_a), (b, under_b)) = (calc_over(a)?, calc_over(b)?);
            (calc_mul(&a, &b)?, calc_mul(&under_a, &under_b)?)
        }
        Expr::Div(a, b) => {
            let ((a, under_a), (b, under_b)) = (calc_over(a)?, calc_over(b)?);
            if calc_is_zero(&b) {
                return None;
            }
            (calc_mul(&a, &under_b)?, calc_mul(&under_a, &b)?)
        }
        Expr::Pow(base, by) => {
            let (top, bottom) = calc_over(base)?;
            let size = i32::try_from(by.unsigned_abs()).ok()?;
            let (top, bottom) = (calc_pow(&top, size)?, calc_pow(&bottom, size)?);
            if *by < 0 {
                if calc_is_zero(&top) {
                    return None;
                }
                (bottom, top)
            } else {
                (top, bottom)
            }
        }
        _ => (calc_canon_top(expr)?, one()),
    })
}

/// `a - b` with every denominator multiplied away, which is zero exactly
/// when the two agree wherever both are defined.
fn calc_gap(a: &Expr, b: &Expr) -> Option<CalcCanon> {
    let ((a, under_a), (b, under_b)) = (calc_over(a)?, calc_over(b)?);
    let mut gap = calc_add(&calc_mul(&a, &under_b)?, &calc_mul(&b, &under_a)?, true)?;
    // Sines and cosines still written with negative powers.
    let mut owed: std::collections::BTreeMap<String, (i64, CalcCanon)> = Default::default();
    for term in &gap.terms {
        for (key, power) in &term.atoms {
            if *power < 0 && (key.starts_with("s(") || key.starts_with("c(")) {
                let arg = term.args.get(key)?.clone();
                let most = owed.entry(key.clone()).or_insert((0, arg));
                most.0 = most.0.max(-power);
            }
        }
    }
    for (key, (power, arg)) in owed {
        if power > 16 {
            return None;
        }
        // Multiplied in before any `cos^2` is rewritten.
        let mut terms = gap.terms;
        for term in &mut terms {
            *term.atoms.entry(key.clone()).or_insert(0) += power;
            term.args.insert(key.clone(), arg.clone());
        }
        gap = calc_normalize(terms, true)?;
    }
    lower_powers(gap)
}

/// Exact definedness of a closed (variable-free) expression, when
/// rational evaluation decides it. Unknown transcendental values
/// return `None`, never a guess.
fn defined_closed(expr: &Expr) -> Option<bool> {
    match expr {
        Expr::Number(_) | Expr::E | Expr::Pi => Some(true),
        Expr::X => None,
        Expr::Neg(inner) => defined_closed(inner),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            match (defined_closed(a), defined_closed(b)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            }
        }
        Expr::Div(a, b) => match (defined_closed(a), defined_closed(b), eval_const(b)) {
            (_, Some(false), _) | (Some(false), _, _) => Some(false),
            (Some(true), Some(true), ConstEval::Value(v)) => Some(!v.is_zero()),
            (Some(true), Some(true), ConstEval::Undefined) => Some(false),
            // `sqrt(3)/2` has no rational value, but it is not zero.
            (Some(true), Some(true), ConstEval::Unsupported) => match b.as_ref() {
                Expr::Sqrt(inner) if matches!(eval_const(inner), ConstEval::Value(v) if v.numer() > 0) => Some(true),
                _ => None,
            },
            _ => None,
        },
        Expr::Pow(base, by) => {
            if *by >= 0 {
                defined_closed(base)
            } else {
                match eval_const(base) {
                    ConstEval::Value(v) => Some(!v.is_zero()),
                    ConstEval::Undefined => Some(false),
                    ConstEval::Unsupported => {
                        if defined_closed(base) == Some(false) {
                            Some(false)
                        } else {
                            None
                        }
                    }
                }
            }
        }
        Expr::Exp(base, by) => {
            if matches!(base.as_ref(), Expr::E) {
                defined_closed(by)
            } else {
                match eval_const(base) {
                    ConstEval::Value(v) if v.numer() > 0 => defined_closed(by),
                    // `0^p` needs a positive power, and a negative base a
                    // fraction with an odd denominator: `(-8)^(1/3) = -2`.
                    ConstEval::Value(v) => match by.constant() {
                        Some(power) if v.is_zero() => Some(power.numer() > 0),
                        Some(power) => Some(power.denom() % 2 != 0),
                        None => None,
                    },
                    ConstEval::Undefined => Some(false),
                    ConstEval::Unsupported => None,
                }
            }
        }
        Expr::Log { base, arg } => {
            let base_ok = matches!(base.as_ref(), Expr::E)
                || eval_const(base).is_value_positive_ne_one();
            if !base_ok {
                return None;
            }
            match (defined_closed(arg), eval_const(arg)) {
                (Some(true), ConstEval::Value(v)) => Some(v.numer() > 0),
                (Some(false), _) => Some(false),
                _ => None,
            }
        }
        Expr::Sqrt(inner) => match (defined_closed(inner), eval_const(inner)) {
            (Some(true), ConstEval::Value(v)) => Some(v.numer() >= 0),
            (Some(false), _) => Some(false),
            _ => None,
        },
        Expr::Abs(inner) => defined_closed(inner),
        Expr::Sin(arg) | Expr::Cos(arg) | Expr::Atan(arg) => defined_closed(arg),
        Expr::Tan(arg) | Expr::Sec(arg) => match defined_closed(arg) {
            Some(false) => Some(false),
            Some(true) => match eval_const(arg) {
                ConstEval::Value(v) if v.is_zero() => Some(true),
                _ => None,
            },
            None => None,
        },
        Expr::Csc(arg) | Expr::Cot(arg) => match defined_closed(arg) {
            Some(false) => Some(false),
            Some(true) => match eval_const(arg) {
                ConstEval::Value(v) if v.is_zero() => Some(false),
                _ => None,
            },
            None => None,
        },
        Expr::Asin(arg) | Expr::Acos(arg) => match (defined_closed(arg), eval_const(arg)) {
            (Some(true), ConstEval::Value(v)) => {
                Some(v.abs_value().is_some_and(|m| m.numer() <= m.denom()))
            }
            (Some(false), _) => Some(false),
            _ => None,
        },
        Expr::Angle(..) => None,
    }
}

impl ConstEval {
    fn is_value_positive_ne_one(self) -> bool {
        matches!(self, ConstEval::Value(v) if v.numer() > 0 && v != Rational::ONE)
    }
}

fn expr_defined_at(expr: &Expr, at: Rational) -> Option<bool> {
    defined_closed(&subst_x(expr, &Expr::Number(at)))
}

fn restriction_holds_at(restriction: &Restrict, at: Rational) -> Option<bool> {
    let substituted = subst_x(restriction.expr(), &Expr::Number(at));
    match eval_const(&substituted) {
        ConstEval::Value(value) => Some(match restriction {
            Restrict::Ne(_) => !value.is_zero(),
            Restrict::Pos(_) => value.numer() > 0,
            Restrict::NonNeg(_) => value.numer() >= 0,
            Restrict::AbsLe(_) => value
                .abs_value()
                .is_some_and(|m| m.numer() <= m.denom()),
        }),
        ConstEval::Undefined => Some(false),
        ConstEval::Unsupported => None,
    }
}

/// The general derivative lane: differentiate the body symbolically,
/// then prove equality with the written side through `calc_canon`.
/// Green needs the written side defined wherever the body is
/// differentiable (exact restriction coverage); red needs an exact
/// rational witness, a special-angle witness, or unequal canons in
/// the faithful fragment. Anything else is grey.
/// Whether a restriction sitting on a constant expression already
/// fails there (`acos(2)` needs `|2| <= 1`): the domain is empty,
/// so no derivative identity is judged on it.
fn constant_domain_empty(expr: &Expr) -> bool {
    // Nested constant arguments that already violate their own
    // domain (`acos(2)`, `ln(-1)`, `sqrt(-4)`).
    fn arg_violates(expr: &Expr) -> bool {
        let rational_arg = |arg: &Expr| {
            arg.constant()
                .or_else(|| const_value(arg).and_then(|value| value.as_rational()))
        };
        let violated = match expr {
            Expr::Asin(arg) | Expr::Acos(arg) => rational_arg(arg)
                .is_some_and(|value| value.numer().abs() > value.denom()),
            Expr::Log { arg, .. } => {
                rational_arg(arg).is_some_and(|value| value.numer() <= 0)
            }
            Expr::Sqrt(arg) => rational_arg(arg).is_some_and(|value| value.numer() < 0),
            Expr::Div(_, denominator) => {
                rational_arg(denominator).is_some_and(|value| value.is_zero())
            }
            _ => false,
        };
        if violated {
            return true;
        }
        let children: Vec<&Expr> = match expr {
            Expr::Neg(inner) | Expr::Sqrt(inner) | Expr::Abs(inner) | Expr::Sin(inner)
            | Expr::Cos(inner) | Expr::Tan(inner) | Expr::Sec(inner) | Expr::Csc(inner)
            | Expr::Cot(inner) | Expr::Asin(inner) | Expr::Acos(inner) | Expr::Atan(inner) => {
                vec![inner.as_ref()]
            }
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
            | Expr::Exp(a, b) => vec![a.as_ref(), b.as_ref()],
            Expr::Pow(base, _) => vec![base.as_ref()],
            Expr::Log { base, arg } => vec![base.as_ref(), arg.as_ref()],
            Expr::Angle(inner, _) => vec![inner.as_ref()],
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => Vec::new(),
        };
        children.into_iter().any(arg_violates)
    }
    if arg_violates(expr) {
        return true;
    }
    let mut restrictions = Vec::new();
    collect_diff_restrictions(expr, &mut restrictions);
    restrictions.iter().any(|restriction| {
        let inner = restriction.expr();
        if inner.names_x() {
            return false;
        }
        let Some(value) = const_value(inner).and_then(|value| value.as_rational()) else {
            return false;
        };
        match restriction {
            Restrict::Ne(_) => value.is_zero(),
            Restrict::Pos(_) => value.numer() <= 0,
            Restrict::NonNeg(_) => value.numer() < 0,
            Restrict::AbsLe(_) => value.numer().abs() > value.denom(),
        }
    })
}

fn calc_derivative_claim(
    expression: &Expr,
    written: &Expr,
) -> Option<Result<DerivativeCheck, StepError>> {
    if constant_domain_empty(expression) || constant_domain_empty(written) {
        return None;
    }
    let expected = diff_expr(expression)?;
    if expr_node_count(&expected) > 4096 {
        return None;
    }
    if calc_exprs_equal(&expected, written) {
        let mut assumptions = expr_restrictions(expression)?;
        collect_diff_restrictions(expression, &mut assumptions);
        let targets = expr_restrictions(written)?;
        if restrictions_all_covered(&assumptions, &targets) {
            return Some(Ok(DerivativeCheck::Right {
                domain: DerivativeDomain::Unlisted,
            }));
        }
        for at in witness_points(&[]) {
            let body_ok = assumptions
                .iter()
                .all(|r| restriction_holds_at(r, at) == Some(true));
            if body_ok && expr_defined_at(written, at) == Some(false) {
                return Some(Ok(DerivativeCheck::undefined_at(rational_text(at))));
            }
        }
        return None;
    }
    let points = witness_points(&[]);
    if let Some(wrong) = witness_between(&expected, written, &points) {
        return Some(Ok(wrong));
    }
    if let (Ok(expected_canon), Ok(written_canon)) =
        (mixed_form_canon(&expected), mixed_form_canon(written))
    {
        if let Some(evidence) = mixed_value_witness(&expected_canon, &written_canon) {
            return Some(Ok(DerivativeCheck::Wrong { evidence }));
        }
    }
    if super::definite::apart_somewhere(expression, &expected, written) {
        return Some(Ok(DerivativeCheck::Wrong { evidence: symbolic_evidence(expression, written)? }));
    }
    None
}

/// Whether the written side certainly differs from the derivative at some
/// point where both exist, however awkward the numbers there.
pub(super) fn proven_apart(expression: &Expr, written: &Expr) -> bool {
    diff_expr(expression).is_some_and(|expected| super::definite::apart_somewhere(expression, &expected, written))
}

pub(super) fn symbolic_evidence(expression: &Expr, written: &Expr) -> Option<DerivativeEvidence> {
    Some(DerivativeEvidence::Symbolic {
        expected: crate::insight::render_nice(&diff_expr(expression)?)?,
        claimed: crate::insight::render_nice(written)?,
    })
}
