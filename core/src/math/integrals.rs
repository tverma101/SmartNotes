use super::*;

/// Whether a line belongs to the integration lane. Malformed notation still
/// counts: it must be refused here rather than fall through to algebra and be
/// judged differently.
pub fn is_integral_claim(input: &str) -> bool {
    let text = input.trim_start();
    text.starts_with('∫')
        || text.starts_with("area under ")
        || text.strip_prefix("int").is_some_and(|rest| {
            rest.is_empty()
                || rest.starts_with(char::is_whitespace)
                || rest.starts_with('_')
                || has_attached_bounds(rest)
        })
}

/// Characters that can appear in an immediately attached numeric bound, as
/// in `∫0^1 f dx`. A letter stops the run, so an integrand such as `2x^2`
/// is never mistaken for bounds.
fn is_bound_char(ch: char) -> bool {
    ch.is_ascii_digit() || matches!(ch, '.' | '+' | '-' | '−' | '/' | '^' | '(' | ')')
}

/// The longest numeric-bound run at the start of `rest`.
fn bound_run(rest: &str) -> &str {
    let end = rest
        .char_indices()
        .find(|(_, ch)| !is_bound_char(*ch))
        .map(|(index, _)| index)
        .unwrap_or(rest.len());
    &rest[..end]
}

/// Whether `rest` starts with an attached bound token containing `^`.
fn has_attached_bounds(rest: &str) -> bool {
    bound_run(rest).contains('^')
}

/// The body before a trailing `dx`.
fn strip_dx(side: &str) -> Option<&str> {
    let body = side.trim().strip_suffix("dx")?.trim_end();
    (!body.is_empty()).then_some(body)
}

/// A definite integral written `int_a^b f dx` or `∫_a^b f dx`, or with
/// immediate attached numeric bounds `∫0^1 f dx` / `int0^1 f dx`. The
/// attached form is accepted only when the bound token is numeric, has
/// exactly one `^`, and is separated from the integrand by whitespace;
/// anything looser is ambiguous and is refused in `integral_claim`.
fn definite_left(side: &str) -> Option<(&str, &str, &str)> {
    let trimmed = side.trim_start();
    if let Some(rest) = trimmed
        .strip_prefix("int_")
        .or_else(|| trimmed.strip_prefix("∫_"))
    {
        let (bounds, body) = rest.split_once(char::is_whitespace)?;
        let (lo, hi) = bounds.split_once('^')?;
        let body = strip_dx(body)?;
        return Some((lo.trim(), hi.trim(), body));
    }
    let rest = trimmed
        .strip_prefix("int")
        .or_else(|| trimmed.strip_prefix('∫'))?;
    let run = bound_run(rest);
    if run.matches('^').count() != 1 {
        return None;
    }
    let (lo, hi) = run.split_once('^')?;
    if lo.is_empty() || hi.is_empty() {
        return None;
    }
    let after = &rest[run.len()..];
    if !after.starts_with(char::is_whitespace) {
        return None;
    }
    let body = strip_dx(after.trim_start())?;
    Some((lo, hi, body))
}

/// Whether the left side starts with an attached bound run that
/// `definite_left` refused: a glued integrand (`∫0^1x^2 dx`), a second
/// `^`, or a non-numeric bound (`∫0^pi x dx`). Such a line must stay grey
/// rather than fall through to the antiderivative lane, where `0^1 x^2`
/// would be read as the zero integrand and any constant would pass.
fn attached_bounds_malformed(side: &str) -> bool {
    let trimmed = side.trim_start();
    let Some(rest) = trimmed
        .strip_prefix("int")
        .or_else(|| trimmed.strip_prefix('∫'))
    else {
        return false;
    };
    if rest.starts_with('_') {
        return false;
    }
    let run = bound_run(rest);
    if !run.contains('^') {
        return false;
    }
    // A clean attached definite was already accepted by `definite_left`, so
    // any remaining bound run is malformed or ambiguous.
    true
}

/// An antiderivative written `int f dx` or `∫ f dx`.
pub(super) fn antiderivative_left(side: &str) -> Option<&str> {
    let rest = side
        .trim_start()
        .strip_prefix("int")
        .or_else(|| side.trim_start().strip_prefix('∫'))?;
    if rest.trim_start().starts_with('_') {
        return None;
    }
    strip_dx(rest)
}

/// An area claim written `area under f from a to b`.
fn area_left(side: &str) -> Option<(&str, &str, &str)> {
    let rest = side.trim_start().strip_prefix("area under ")?;
    let (body, rest) = rest.split_once(" from ")?;
    let (lo, hi) = rest.split_once(" to ")?;
    (!body.trim().is_empty()).then_some((body.trim(), lo.trim(), hi.trim()))
}

/// A rational bound or claimed value. An exact form outside the rationals is
/// grey, not a malformed claim: there is no decimal substitute.
fn rational_value(text: &str) -> Result<Rational, StepError> {
    let expression = parse(text).map_err(|_| StepError::IntegralForm)?;
    if expression.names_x() {
        return Err(StepError::IntegralForm);
    }
    expression.constant().ok_or(StepError::UnsupportedIntegral)
}

/// A rational integrand, with every written exclusion preserved. Special
/// functions are outside this bounded primitive lane.
pub(super) fn rational_integrand(text: &str) -> Result<RationalFunction, StepError> {
    let expression = parse(text).map_err(|_| StepError::IntegralForm)?;
    if expression.has_special() {
        return Err(StepError::UnsupportedIntegral);
    }
    RationalFunction::from_expr(&expression).map_err(|error| match error {
        CanonError::NotPolynomial => StepError::UnsupportedIntegral,
        other => StepError::Canon(other),
    })
}

/// Every real root, but only when all of them are rational. An irrational real
/// root refuses the interval analysis rather than guessing a decimal.
fn rational_real_roots(poly: &Polynomial) -> Result<Vec<Rational>, StepError> {
    if poly.is_zero() || poly.degree().unwrap_or(0) < 1 {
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

fn contains_between(at: Rational, lo: Rational, hi: Rational) -> Result<bool, StepError> {
    Ok(compare(at, lo)? != Ordering::Less && compare(at, hi)? != Ordering::Greater)
}

/// The closed-interval domain check. A pole, a written hole or an interval
/// bound outside the rationals refuses the claim: a cancellation must never
/// erase a singularity from a proper integral.
fn defined_on_interval(
    function: &RationalFunction,
    lo: Rational,
    hi: Rational,
) -> Result<(), StepError> {
    let mut restrictions: Vec<&Polynomial> = Vec::new();
    if function.denominator.degree().unwrap_or(0) > 0 {
        restrictions.push(&function.denominator);
    }
    for exclusion in &function.exclusions {
        if exclusion.degree().unwrap_or(0) > 0 {
            restrictions.push(exclusion);
        }
    }
    for restriction in restrictions {
        for root in rational_real_roots(restriction)? {
            if contains_between(root, lo, hi)? {
                return Err(StepError::ImproperIntegral);
            }
        }
    }
    Ok(())
}

/// One term of an exact primitive: `coefficient * x^power`.
pub(super) struct Primitive {
    terms: Vec<(i32, Rational)>,
}

impl Primitive {
    /// The primitive in input spelling, such as `x^2/2`, for a correction.
    pub(super) fn text(&self) -> String {
        let mut out = String::new();
        for (power, coefficient) in &self.terms {
            let negative = coefficient.numer() < 0;
            let magnitude = if negative {
                coefficient.negated().unwrap_or(*coefficient)
            } else {
                *coefficient
            };
            let variable = match power {
                0 => String::new(),
                1 => "x".to_string(),
                n => format!("x^{n}"),
            };
            let body = if variable.is_empty() {
                if magnitude.denom() == 1 {
                    magnitude.numer().to_string()
                } else {
                    format!("{}/{}", magnitude.numer(), magnitude.denom())
                }
            } else if magnitude.denom() == 1 {
                if magnitude.numer() == 1 {
                    variable.clone()
                } else {
                    format!("{}{variable}", magnitude.numer())
                }
            } else if magnitude.numer() == 1 {
                format!("{variable}/{}", magnitude.denom())
            } else {
                format!("{}{variable}/{}", magnitude.numer(), magnitude.denom())
            };
            if out.is_empty() {
                if negative {
                    out.push('-');
                }
                out.push_str(&body);
            } else if negative {
                out.push_str(" - ");
                out.push_str(&body);
            } else {
                out.push_str(" + ");
                out.push_str(&body);
            }
        }
        if out.is_empty() {
            out.push('0');
        }
        out
    }

    fn at(&self, at: Rational) -> Option<Rational> {
        let mut total = Rational::ZERO;
        for (power, coefficient) in &self.terms {
            total = total.plus(coefficient.times(at.pow(*power)?)?)?;
        }
        Some(total)
    }

    fn difference(&self, lo: Rational, hi: Rational) -> Result<Rational, StepError> {
        let top = self.at(hi).ok_or(StepError::UnsupportedIntegral)?;
        let bottom = self.at(lo).ok_or(StepError::UnsupportedIntegral)?;
        top.minus(bottom).ok_or(StepError::UnsupportedIntegral)
    }
}

/// Integrate a rational function only when its denominator is a monomial and
/// every term is a power with a rational primitive. A `1/x` term would need a
/// logarithm, and a general denominator would need partial fractions; both are
/// refused rather than approximated.
pub(super) fn monomial_primitive(function: &RationalFunction) -> Result<Primitive, StepError> {
    let degree = function.denominator.degree().unwrap_or(0);
    let divisor = function.denominator.coeff(degree);
    if divisor.is_zero() {
        return Err(StepError::UnsupportedIntegral);
    }
    for power in 0..degree {
        if !function.denominator.coeff(power).is_zero() {
            return Err(StepError::UnsupportedIntegral);
        }
    }
    let mut terms = Vec::new();
    for power in 0..=function.numerator.degree().unwrap_or(0) {
        let coefficient = function.numerator.coeff(power);
        if coefficient.is_zero() {
            continue;
        }
        let exponent = i32::try_from(power).map_err(|_| StepError::UnsupportedIntegral)?
            - i32::try_from(degree).map_err(|_| StepError::UnsupportedIntegral)?;
        if exponent == -1 {
            return Err(StepError::UnsupportedIntegral);
        }
        let promoted = exponent + 1;
        let primitive = coefficient
            .over(divisor)
            .and_then(|value| value.over(Rational::from_int(promoted as i128)))
            .ok_or(StepError::UnsupportedIntegral)?;
        terms.push((promoted, primitive));
    }
    Ok(Primitive { terms })
}

/// Whether the polynomial changes sign at a root: an odd multiplicity. An
/// even zero such as `x^2` at 0 touches without changing sign, so it is not a
/// sign change. The count is exact polynomial division, never sampling.
fn changes_sign_at(polynomial: &Polynomial, root: Rational) -> Result<bool, StepError> {
    let factor = Polynomial::variable()
        .sub(&Polynomial::constant(root))
        .map_err(StepError::Canon)?;
    let mut remaining = polynomial.clone();
    let mut multiplicity = 0usize;
    loop {
        let (quotient, remainder) = remaining.div_rem(&factor).map_err(StepError::Canon)?;
        if !remainder.is_zero() {
            break;
        }
        remaining = quotient;
        multiplicity += 1;
        if remaining.degree().unwrap_or(0) < 1 {
            break;
        }
    }
    Ok(multiplicity % 2 == 1)
}

/// The exact sign of the integrand on a closed interval that contains no pole.
/// A numerator that changes sign needs a split this lane does not claim, so it
/// is grey rather than treated as one signed integral. A zero of even
/// multiplicity does not change sign and stays inside the claim.
fn area_sign(
    function: &RationalFunction,
    lo: Rational,
    hi: Rational,
) -> Result<Ordering, StepError> {
    if lo == hi {
        return Ok(Ordering::Equal);
    }
    let roots = rational_real_roots(&function.numerator).map_err(|_| StepError::UnsupportedArea)?;
    let mut first_inside = None;
    for root in roots {
        if compare(root, lo)? == Ordering::Greater && compare(root, hi)? == Ordering::Less {
            if changes_sign_at(&function.numerator, root)? {
                return Err(StepError::UnsupportedArea);
            }
            if first_inside.is_none() {
                first_inside = Some(root);
            }
        }
    }
    // Probe a root-free segment. The plain midpoint can be an even root (for
    // example `x^2` on [-1, 1]), where the value is zero but the sign is not;
    // probing before the first inside root avoids that.
    let probe = match first_inside {
        Some(root) => lo.plus(root),
        None => lo.plus(hi),
    }
    .and_then(|sum| sum.over(Rational::from_int(2)))
    .ok_or(StepError::UnsupportedArea)?;
    let value = exact_value(function, probe).ok_or(StepError::UnsupportedArea)?;
    Ok(if value.is_zero() {
        Ordering::Equal
    } else if value.numer() > 0 {
        Ordering::Greater
    } else {
        Ordering::Less
    })
}

/// A `+ C` suffix is an explicit family claim; it is stripped only after being
/// recorded. A `C` that is not a trailing additive term is left in place, so
/// the derivative lane refuses it instead of silently ignoring it.
pub(super) fn strip_family(input: &str) -> (String, bool) {
    let text = input.trim();
    let Some(rest) = text.strip_suffix('C').or_else(|| text.strip_suffix('c')) else {
        return (text.to_string(), false);
    };
    let rest = rest.trim_end();
    if rest.is_empty() {
        return ("0".to_string(), true);
    }
    if let Some(primitive) = rest.strip_suffix('+').or_else(|| rest.strip_suffix('-')) {
        return (primitive.trim_end().to_string(), true);
    }
    (text.to_string(), false)
}

fn check_antiderivative(body: &str, claimed: &str) -> Result<IntegralCheck, StepError> {
    let integrand = body.trim();
    if integrand.is_empty() {
        return Err(StepError::IntegralForm);
    }
    let (primitive, family) = strip_family(claimed);
    if primitive.is_empty() {
        return Err(StepError::IntegralForm);
    }
    let derivative = format!("d/dx ({primitive}) = {integrand}");
    match derivative_claim(&derivative) {
        Ok(DerivativeCheck::Right { domain }) => {
            // An explicit `+ C` claims one global family. That is only the
            // proven claim when the primitive holds on all reals: on a
            // disconnected domain (`-1/x + C` for `1/x^2`) each interval
            // carries its own constant, and on an unlisted domain (the
            // reciprocal primitive `ln(x) + C`, proven only where `x > 0`)
            // one constant across the integrand's whole domain is not
            // established. The same primitive without `+ C` stays green on
            // its written domain; the overbroad family claim stays grey.
            if family && domain != DerivativeDomain::AllReals {
                return Err(StepError::UnsupportedIntegral);
            }
            Ok(IntegralCheck::Antiderivative { family, domain })
        }
        Ok(DerivativeCheck::Wrong { evidence }) => match evidence {
            // A domain-only mismatch is a branch/domain question, not a false
            // value. Keep it grey instead of calling a partial primitive red.
            DerivativeEvidence::Domain { .. } | DerivativeEvidence::TrigDomain { .. } => {
                Err(StepError::UnsupportedIntegral)
            }
            evidence => Ok(IntegralCheck::Wrong {
                evidence: IntegralEvidence::Antiderivative(evidence),
            }),
        },
        Err(_) => Err(StepError::UnsupportedIntegral),
    }
}

fn check_definite(
    body: &str,
    lo: &str,
    hi: &str,
    claimed: &str,
) -> Result<IntegralCheck, StepError> {
    let lo = rational_value(lo)?;
    let hi = rational_value(hi)?;
    let value = rational_value(claimed)?;
    let function = rational_integrand(body)?;
    let (low, high) = match compare(lo, hi)? {
        Ordering::Greater => (hi, lo),
        _ => (lo, hi),
    };
    defined_on_interval(&function, low, high)?;
    let actual = if lo == hi {
        Rational::ZERO
    } else {
        monomial_primitive(&function)?.difference(lo, hi)?
    };
    if actual == value {
        Ok(IntegralCheck::Definite)
    } else {
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Value {
                actual,
                claimed: value,
            },
        })
    }
}

fn check_area(body: &str, lo: &str, hi: &str, claimed: &str) -> Result<IntegralCheck, StepError> {
    let lo = rational_value(lo)?;
    let hi = rational_value(hi)?;
    let value = rational_value(claimed)?;
    let function = rational_integrand(body)?;
    let (low, high) = match compare(lo, hi)? {
        Ordering::Greater => (hi, lo),
        _ => (lo, hi),
    };
    defined_on_interval(&function, low, high)?;
    let actual = if low == high {
        Rational::ZERO
    } else {
        let sign = area_sign(&function, low, high)?;
        let signed = monomial_primitive(&function)?.difference(low, high)?;
        match sign {
            Ordering::Greater => signed,
            Ordering::Less => signed.negated().ok_or(StepError::UnsupportedArea)?,
            Ordering::Equal => Rational::ZERO,
        }
    };
    if actual == value {
        Ok(IntegralCheck::Area)
    } else {
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Area {
                actual,
                claimed: value,
            },
        })
    }
}

/// Checks one integration claim exactly. An antiderivative is proven by
/// differentiating the claimed primitive; a definite integral uses an exact
/// monomial primitive only when the integrand is defined on the whole closed
/// interval. Every other form is refused, never approximated.
pub fn integral_claim(input: &str) -> Result<IntegralCheck, StepError> {
    let (left, right) = split_exact_equality(input).ok_or(StepError::IntegralForm)?;
    if let Some((body, lo, hi)) = area_left(left) {
        return check_area(body, lo, hi, right);
    }
    if let Some((lo, hi, body)) = definite_left(left) {
        return check_definite(body, lo, hi, right);
    }
    if attached_bounds_malformed(left) {
        return Err(StepError::IntegralForm);
    }
    if let Some(body) = antiderivative_left(left) {
        return check_antiderivative(body, right);
    }
    Err(StepError::IntegralForm)
}
