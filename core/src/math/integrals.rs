use super::*;

/// Whether a line belongs to the integration lane. Malformed notation still
/// counts: it must be refused here rather than fall through to algebra and be
/// judged differently.
pub fn is_integral_claim(input: &str) -> bool {
    let input = &*plain_bounds(input);
    let text = input.trim_start();
    text.starts_with('∫')
        || text.starts_with("area under ")
        || text.starts_with("area between ")
        || input
            .split('=')
            .next()
            .is_some_and(|left| average_left(left).is_some())
        || text.strip_prefix("int").is_some_and(|rest| {
            rest.is_empty()
                || rest.starts_with(char::is_whitespace)
                || rest.starts_with('_')
                || has_attached_bounds(rest)
        })
}

/// An integral with LaTeX's spelling of the sign and its bounds put plainly:
/// `\int_{0}^{1} x dx` as `int_(0)^(1) x dx`.
pub(in crate::math) fn plain_bounds(input: &str) -> Cow<'_, str> {
    if !input.contains("\\int") && !input.contains('{') {
        return Cow::Borrowed(input);
    }
    let mut out = String::with_capacity(input.len());
    let mut rest = input;
    while let Some(at) = [rest.find("int"), rest.find('∫')].into_iter().flatten().min() {
        let (before, sign) = rest.split_at(at);
        out.push_str(before.strip_suffix('\\').unwrap_or(before));
        let width = if sign.starts_with('∫') { '∫'.len_utf8() } else { 3 };
        out.push_str(&sign[..width]);
        rest = &sign[width..];
        for mark in ['_', '^'] {
            let Some(bound) = rest.strip_prefix(mark) else {
                break;
            };
            if let Some((inside, after)) = bound.strip_prefix('{').and_then(|b| b.split_once('}')) {
                out.push_str(&format!("{mark}({inside})"));
                rest = after;
                // A bound closed with a brace needs no space after it.
                if mark == '^' && !rest.starts_with(char::is_whitespace) {
                    out.push(' ');
                }
            } else if let Some(end) = bound.find('^').filter(|_| mark == '_') {
                out.push(mark);
                out.push_str(&bound[..end]);
                rest = &bound[end..];
            }
        }
    }
    out.push_str(rest);
    Cow::Owned(out)
}

/// A definite integral in another letter, `int_0^1 t^2 dt`, put in `x`: the
/// letter is only a place to stand. An antiderivative keeps its letter on both
/// sides of the claim.
fn in_x(input: &str) -> Cow<'_, str> {
    let spelled = || -> Option<String> {
        let (left, right) = split_exact_equality(input)?;
        let side = left.trim_end();
        let var = side.chars().next_back().filter(|c| c.is_ascii_lowercase() && !matches!(c, 'x' | 'e' | 'i'))?;
        let body = side.strip_suffix(var)?.strip_suffix('d')?;
        let at = body.find("int").map(|at| at + 3).or_else(|| body.find('∫').map(|at| at + '∫'.len_utf8()))?;
        let (sign, body) = body.split_at(at);
        // The bounds end at the first space after them.
        let from = if body.starts_with('_') { body.find(char::is_whitespace)? } else { 0 };
        let (bounds, body) = body.split_at(from);
        let alone = |text: &str, letter: char| super::chains::normalize_var(text, letter) != text;
        if super::chains::substitute_var(body, 'x', "0") != body || alone(bounds, var) {
            return None;
        }
        let body = super::chains::normalize_var(body, var);
        let right = if bounds.is_empty() {
            super::chains::normalize_var(right, var)
        } else {
            right.to_string()
        };
        Some(format!("{sign}{bounds}{body}dx = {right}"))
    };
    if input.contains("dx") { Cow::Borrowed(input) } else { spelled().map_or(Cow::Borrowed(input), Cow::Owned) }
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
fn area_left(side: &str) -> Option<(String, String, String)> {
    let side = side.trim_start();
    if let Some(rest) = side.strip_prefix("area under ") {
        let (body, rest) = rest.split_once(" from ")?;
        let (lo, hi) = rest.split_once(" to ")?;
        let body = body.trim();
        return (!body.is_empty())
            .then(|| (body.to_string(), lo.trim().to_string(), hi.trim().to_string()));
    }
    // `area between f and g from a to b` is the integral of the
    // difference; the area lane below refuses it when the difference
    // changes sign inside, where the signed integral is not the area.
    let rest = side.strip_prefix("area between ")?;
    let (body, rest) = rest.split_once(" from ")?;
    let (lo, hi) = rest.split_once(" to ")?;
    let (first, second) = body.split_once(" and ")?;
    let (first, second) = (first.trim(), second.trim());
    (!first.is_empty() && !second.is_empty()).then(|| {
        (
            format!("({first}) - ({second})"),
            lo.trim().to_string(),
            hi.trim().to_string(),
        )
    })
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
pub(super) fn rational_real_roots(poly: &Polynomial) -> Result<Vec<Rational>, StepError> {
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

fn expr_number(value: Rational) -> Expr {
    Expr::Number(value)
}

fn expr_mul_const(coeff: Rational, expr: Expr) -> Expr {
    if coeff == Rational::ONE {
        expr
    } else if coeff == Rational::new(-1, 1).unwrap_or(Rational::ONE) {
        Expr::Neg(Box::new(expr))
    } else {
        Expr::Mul(Box::new(expr_number(coeff)), Box::new(expr))
    }
}

/// A polynomial as an expression: a sum of coefficient times power terms.
pub(super) fn poly_to_expr(poly: &Polynomial) -> Expr {
    let degree = poly.degree().unwrap_or(0);
    let mut out: Option<Expr> = None;
    for power in 0..=degree {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let magnitude = coeff.abs_value().unwrap_or(coeff);
        let term = if power == 0 {
            expr_number(magnitude)
        } else if power == 1 {
            if magnitude == Rational::ONE {
                Expr::X
            } else {
                Expr::Mul(Box::new(expr_number(magnitude)), Box::new(Expr::X))
            }
        } else if magnitude == Rational::ONE {
            Expr::Pow(Box::new(Expr::X), i32::try_from(power).unwrap_or(i32::MAX))
        } else {
            Expr::Mul(
                Box::new(expr_number(magnitude)),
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
    out.unwrap_or_else(|| expr_number(Rational::ZERO))
}

/// `(slope, intercept)` of a degree-at-most-one polynomial expression.
pub(super) fn affine_rational(expr: &Expr) -> Option<(Rational, Rational)> {
    let poly = Polynomial::from_expr(expr).ok()?;
    if poly.degree().unwrap_or(0) > 1 {
        return None;
    }
    Some((poly.coeff(1), poly.coeff(0)))
}

/// A candidate antiderivative expression for an integrand, built by the
/// bounded termwise rules of a first calculus course. Every caller proves
/// the candidate by differentiating it with the derivative lane before it
/// can support any verdict, so a wrong construction is only ever grey.
pub(crate) fn antiderivative_candidate(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Add(a, b) => Some(Expr::Add(
            Box::new(antiderivative_candidate(a)?),
            Box::new(antiderivative_candidate(b)?),
        )),
        Expr::Sub(a, b) => Some(Expr::Sub(
            Box::new(antiderivative_candidate(a)?),
            Box::new(antiderivative_candidate(b)?),
        )),
        Expr::Neg(inner) => Some(Expr::Neg(Box::new(antiderivative_candidate(inner)?))),
        _ => candidate_term(expr),
    }
}

fn candidate_term(expr: &Expr) -> Option<Expr> {
    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);
    let mut coeff = Rational::ONE;
    let mut rest: Vec<Expr> = Vec::new();
    for factor in factors {
        if let Some(value) = factor.constant() {
            coeff = coeff.times(value)?;
        } else {
            rest.push((*factor).clone());
        }
    }
    let inner = candidate_core(&rebuild_mul(&rest))?;
    Some(expr_mul_const(coeff, inner))
}

/// The quotient `rest / g'` when it is one constant rational `c`, as in
/// the chain pattern `c * g' * F(g)`.
fn chain_constant(rest: &Expr, g_prime: &Polynomial) -> Option<Rational> {
    let rest_poly = Polynomial::from_expr(rest).ok()?;
    if g_prime.is_zero() {
        return None;
    }
    let (quotient, remainder) = rest_poly.div_rem(g_prime).ok()?;
    if !remainder.is_zero() || quotient.degree().unwrap_or(0) > 0 {
        return None;
    }
    Some(quotient.coeff(0))
}

fn candidate_core(expr: &Expr) -> Option<Expr> {
    // A single logarithm of an affine argument: x*ln(x) - x generalized.
    if let Expr::Log { base, arg } = expr {
        if matches!(base.as_ref(), Expr::E) {
            let (slope, _) = affine_rational(arg)?;
            if slope.is_zero() {
                return None;
            }
            let log = Expr::Log {
                base: Box::new(Expr::E),
                arg: arg.clone(),
            };
            let product = Expr::Mul(Box::new((**arg).clone()), Box::new(log));
            let difference = Expr::Sub(Box::new(product), arg.clone());
            return Some(Expr::Div(
                Box::new(difference),
                Box::new(expr_number(slope)),
            ));
        }
        return None;
    }
    // One square root of an affine argument.
    if let Expr::Sqrt(arg) = expr {
        let (slope, _) = affine_rational(arg)?;
        if slope.is_zero() {
            return None;
        }
        let coeff = Rational::new(2, 3)?.over(slope)?;
        let power = Expr::Mul(Box::new((**arg).clone()), Box::new(expr.clone()));
        return Some(expr_mul_const(coeff, power));
    }
    // `c/sqrt(affine)`: the root of the affine argument, scaled.
    if let Expr::Div(numerator, denominator) = expr {
        if let (Some(coeff), Expr::Sqrt(arg)) = (numerator.constant(), denominator.as_ref()) {
            if let Some((slope, _)) = affine_rational(arg) {
                if !slope.is_zero() {
                    let scale = Rational::from_int(2).times(coeff).and_then(|value| value.over(slope));
                    if let Some(scale) = scale {
                        return Some(expr_mul_const(scale, Expr::Sqrt(arg.clone())));
                    }
                }
            }
        }
    }
    // `1/sqrt(1 - u^2)` and `1/(1 + u^2)` for an affine `u`.
    if let Expr::Div(numerator, denominator) = expr {
        if numerator.constant() == Some(Rational::ONE) {
            if let Expr::Sqrt(radicand) = denominator.as_ref() {
                if let Ok(q) = Polynomial::from_expr(radicand) {
                    if let Some(out) = asin_candidate(&q) {
                        return Some(out);
                    }
                }
            }
            if let Ok(q) = Polynomial::from_expr(denominator) {
                if let Some(out) = atan_candidate(&q) {
                    return Some(out);
                }
            }
        }
    }

    // The antiderivative of `|a x + b|` is `g|g| / (2a)` for
    // `g = a x + b`, proved below by differentiation like every
    // other candidate; the kink at `g = 0` is continuous, so the
    // fundamental theorem applies across it.
    if let Expr::Abs(inner) = expr {
        if let Some((slope, _)) = affine_rational(inner) {
            if !slope.is_zero() {
                let double_slope = slope.times(Rational::from_int(2))?;
                let body = Expr::Mul(
                    inner.clone(),
                    Box::new(Expr::Abs(inner.clone())),
                );
                return Some(Expr::Div(
                    Box::new(body),
                    Box::new(Expr::Number(double_slope)),
                ));
            }
        }
    }

    let mut factors = Vec::new();
    flatten_mul(expr, &mut factors);

    // Fractional powers of x times a polynomial: sum of monomials.
    if let Some(out) = frac_power_candidate(&factors) {
        return Some(out);
    }
    // Trigonometric chain patterns over one polynomial argument.
    if let Some(out) = trig_chain_candidate(&factors) {
        return Some(out);
    }
    // Exponential patterns.
    if let Some(out) = exp_candidate(&factors, expr) {
        return Some(out);
    }
    // A rational function with a monomial denominator, logarithms included.
    if let Ok(function) = RationalFunction::from_expr(expr) {
        if let Some(out) = monomial_denominator_candidate(&function) {
            return Some(out);
        }
    }
    None
}

/// `Asin(u)/a` when the quadratic is exactly `1 - (a x + b)^2`.
fn asin_candidate(q: &Polynomial) -> Option<Expr> {
    if q.degree().unwrap_or(0) != 2 {
        return None;
    }
    let a = q.coeff(2).negated()?.exact_sqrt()?;
    if a.is_zero() || a.numer() < 0 {
        return None;
    }
    let b = q.coeff(1).over(a.times(Rational::from_int(-2))?)?;
    let constant = Rational::ONE.minus(b.times(b)?)?;
    if constant != q.coeff(0) {
        return None;
    }
    let u = affine_poly_expr(a, b);
    Some(Expr::Div(
        Box::new(Expr::Asin(Box::new(u))),
        Box::new(expr_number(a)),
    ))
}

/// `Atan(u)/a` when the quadratic is exactly `1 + (a x + b)^2`.
fn atan_candidate(q: &Polynomial) -> Option<Expr> {
    if q.degree().unwrap_or(0) != 2 {
        return None;
    }
    let a = q.coeff(2).exact_sqrt()?;
    if a.is_zero() || a.numer() < 0 {
        return None;
    }
    let b = q.coeff(1).over(a.times(Rational::from_int(2))?)?;
    let constant = Rational::ONE.plus(b.times(b)?)?;
    if constant != q.coeff(0) {
        return None;
    }
    let u = affine_poly_expr(a, b);
    Some(Expr::Div(
        Box::new(Expr::Atan(Box::new(u))),
        Box::new(expr_number(a)),
    ))
}

fn affine_poly_expr(slope: Rational, intercept: Rational) -> Expr {
    if slope.is_zero() {
        return Expr::Number(intercept);
    }
    if intercept.is_zero() {
        return Expr::Mul(Box::new(Expr::Number(slope)), Box::new(Expr::X));
    }
    Expr::Add(
        Box::new(Expr::Number(intercept)),
        Box::new(Expr::Mul(Box::new(Expr::Number(slope)), Box::new(Expr::X))),
    )
}

/// The denominator `c * x^m` of a rational function, when it is a monomial.
fn monomial_denominator(function: &RationalFunction) -> Option<(Rational, usize)> {
    let degree = function.denominator.degree().unwrap_or(0);
    let lead = function.denominator.coeff(degree);
    if lead.is_zero() {
        return None;
    }
    for power in 0..degree {
        if !function.denominator.coeff(power).is_zero() {
            return None;
        }
    }
    Some((lead, degree))
}

fn monomial_denominator_candidate(function: &RationalFunction) -> Option<Expr> {
    let (lead, m) = monomial_denominator(function)?;
    let degree = function.numerator.degree().unwrap_or(0);
    let mut out: Option<Expr> = None;
    for power in 0..=degree {
        let coeff = function.numerator.coeff(power).over(lead)?;
        if coeff.is_zero() {
            continue;
        }
        let exponent = i64::try_from(power).ok()?.checked_sub(i64::try_from(m).ok()?)?;
        let term = if exponent == -1 {
            let log = Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(Expr::Abs(Box::new(Expr::X))),
            };
            expr_mul_const(coeff, log)
        } else {
            let scaled = coeff.over(Rational::from_int((exponent + 1) as i128))?;
            let power_expr = if exponent + 1 == 0 {
                Expr::X
            } else {
                Expr::Pow(
                    Box::new(Expr::X),
                    i32::try_from(exponent + 1).ok()?,
                )
            };
            expr_mul_const(scaled, power_expr)
        };
        out = Some(match out {
            None => term,
            Some(acc) => Expr::Add(Box::new(acc), Box::new(term)),
        });
    }
    Some(out.unwrap_or_else(|| expr_number(Rational::ZERO)))
}

/// `P(x) * x^r` integrated termwise, for a fractional `r`.
fn frac_power_candidate(factors: &[&Expr]) -> Option<Expr> {
    let mut power: Option<Rational> = None;
    let mut rest: Vec<Expr> = Vec::new();
    for factor in factors {
        match factor {
            Expr::Exp(base, exponent)
                if matches!(base.as_ref(), Expr::X) && exponent.constant().is_some() =>
            {
                let value = exponent.constant()?;
                if value.denom() == 1 {
                    return None;
                }
                if power.is_some() {
                    return None;
                }
                power = Some(value);
            }
            _ => rest.push((*factor).clone()),
        }
    }
    let power = power?;
    let poly = Polynomial::from_expr(&rebuild_mul(&rest)).ok()?;
    let degree = poly.degree().unwrap_or(0);
    let mut out: Option<Expr> = None;
    for index in 0..=degree {
        let coeff = poly.coeff(index);
        if coeff.is_zero() {
            continue;
        }
        let exponent = power.plus(Rational::from_int(i128::try_from(index).ok()?))?;
        if exponent == Rational::new(-1, 1)? {
            return None;
        }
        let scaled = coeff.over(exponent.plus(Rational::ONE)?)?;
        let power_expr = Expr::Exp(
            Box::new(Expr::X),
            Box::new(expr_number(exponent.plus(Rational::ONE)?)),
        );
        let term = expr_mul_const(scaled, power_expr);
        out = Some(match out {
            None => term,
            Some(acc) => Expr::Add(Box::new(acc), Box::new(term)),
        });
    }
    Some(out.unwrap_or_else(|| expr_number(Rational::ZERO)))
}

/// `ln|sec(g) + tan(g)|`: the antiderivative of `sec(g)` over `g'`.
fn sec_log_sum(arg: &Expr) -> Expr {
    Expr::Log {
        base: Box::new(Expr::E),
        arg: Box::new(Expr::Abs(Box::new(Expr::Add(
            Box::new(Expr::Sec(Box::new(arg.clone()))),
            Box::new(Expr::Tan(Box::new(arg.clone()))),
        )))),
    }
}

/// `ln|csc(g) + cot(g)|`: minus the antiderivative of `csc(g)` over `g'`.
fn csc_log_sum(arg: &Expr) -> Expr {
    Expr::Log {
        base: Box::new(Expr::E),
        arg: Box::new(Expr::Abs(Box::new(Expr::Add(
            Box::new(Expr::Csc(Box::new(arg.clone()))),
            Box::new(Expr::Cot(Box::new(arg.clone()))),
        )))),
    }
}

/// Chain patterns `c*g' * F(g)` for one trigonometric factor (or the
/// secant and cosecant pairs) over a polynomial `g`.
fn trig_chain_candidate(factors: &[&Expr]) -> Option<Expr> {
    // Locate the trigonometric factor and the polynomial argument.
    let shape = |factor: &Expr| -> Option<(u8, Expr)> {
        match factor {
            Expr::Sin(arg) => Some((0, (**arg).clone())),
            Expr::Cos(arg) => Some((1, (**arg).clone())),
            Expr::Tan(arg) => Some((2, (**arg).clone())),
            Expr::Cot(arg) => Some((3, (**arg).clone())),
            Expr::Sec(arg) => Some((6, (**arg).clone())),
            Expr::Csc(arg) => Some((7, (**arg).clone())),
            Expr::Pow(inner, power) => match inner.as_ref() {
                Expr::Sec(arg) if *power == 2 => Some((4, (**arg).clone())),
                Expr::Csc(arg) if *power == 2 => Some((5, (**arg).clone())),
                Expr::Sec(arg) if *power == 3 => Some((8, (**arg).clone())),
                Expr::Csc(arg) if *power == 3 => Some((9, (**arg).clone())),
                _ => None,
            },
            _ => None,
        }
    };
    let mut found: Vec<(usize, u8, Expr)> = Vec::new();
    for (index, factor) in factors.iter().enumerate() {
        if let Some((kind, arg)) = shape(factor) {
            found.push((index, kind, arg));
        }
    }
    // Secant/cosecant pair patterns: Sec(g)*Tan(g) and Csc(g)*Cot(g).
    // With two shaped factors the pair is the only pattern that fits,
    // and a bare `tan(g)` beside `sec(g)` must reach it, not the
    // single-factor chain below.
    if found.len() != 1 {
        return trig_pair_candidate(factors);
    }
    let (at, kind, arg) = found.remove(0);
    let g = Polynomial::from_expr(&arg).ok()?;
    let g_prime = g.derivative().ok()?;
    let rest: Vec<Expr> = factors
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != at)
        .map(|(_, factor)| (*factor).clone())
        .collect();
    let c = chain_constant(&rebuild_mul(&rest), &g_prime)?;
    if c.is_zero() {
        return None;
    }
    let out = match kind {
        0 => expr_mul_const(c.negated()?, Expr::Cos(Box::new(arg))),
        1 => expr_mul_const(c, Expr::Sin(Box::new(arg))),
        2 => {
            let log = Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(Expr::Abs(Box::new(Expr::Cos(Box::new(arg))))),
            };
            expr_mul_const(c.negated()?, log)
        }
        3 => {
            let log = Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(Expr::Abs(Box::new(Expr::Sin(Box::new(arg))))),
            };
            expr_mul_const(c, log)
        }
        4 => expr_mul_const(c, Expr::Tan(Box::new(arg))),
        5 => expr_mul_const(c.negated()?, Expr::Cot(Box::new(arg))),
        // `ln|sec(g) + tan(g)|`, whose derivative is `sec(g)` wherever
        // both sides are defined; the cosecant twin carries a minus.
        6 => expr_mul_const(c, sec_log_sum(&arg)),
        7 => expr_mul_const(c.negated()?, csc_log_sum(&arg)),
        // The reduction formulas for the cubes.
        8 => expr_mul_const(
            c,
            Expr::Div(
                Box::new(Expr::Add(
                    Box::new(Expr::Mul(
                        Box::new(Expr::Sec(Box::new(arg.clone()))),
                        Box::new(Expr::Tan(Box::new(arg.clone()))),
                    )),
                    Box::new(sec_log_sum(&arg)),
                )),
                Box::new(Expr::Number(Rational::from_int(2))),
            ),
        ),
        _ => expr_mul_const(
            c,
            Expr::Div(
                Box::new(Expr::Add(
                    Box::new(Expr::Neg(Box::new(Expr::Mul(
                        Box::new(Expr::Csc(Box::new(arg.clone()))),
                        Box::new(Expr::Cot(Box::new(arg.clone()))),
                    )))),
                    Box::new(Expr::Neg(Box::new(csc_log_sum(&arg)))),
                )),
                Box::new(Expr::Number(Rational::from_int(2))),
            ),
        ),
    };
    Some(out)
}

fn trig_pair_candidate(factors: &[&Expr]) -> Option<Expr> {
    let atom = |factor: &Expr| -> Option<(u8, Expr)> {
        match factor {
            Expr::Sec(arg) => Some((0, (**arg).clone())),
            Expr::Tan(arg) => Some((1, (**arg).clone())),
            Expr::Csc(arg) => Some((2, (**arg).clone())),
            Expr::Cot(arg) => Some((3, (**arg).clone())),
            _ => None,
        }
    };
    let mut pair: Vec<(usize, u8, Expr)> = Vec::new();
    for (index, factor) in factors.iter().enumerate() {
        if let Some((kind, arg)) = atom(factor) {
            pair.push((index, kind, arg));
        }
    }
    if pair.len() != 2 {
        return None;
    }
    let (kind_a, arg_a) = (pair[0].1, pair[0].2.clone());
    let (kind_b, arg_b) = (pair[1].1, pair[1].2.clone());
    if arg_a != arg_b {
        return None;
    }
    let secant_pair = (kind_a == 0 && kind_b == 1) || (kind_a == 1 && kind_b == 0);
    let cosecant_pair = (kind_a == 2 && kind_b == 3) || (kind_a == 3 && kind_b == 2);
    if !secant_pair && !cosecant_pair {
        return None;
    }
    let g = Polynomial::from_expr(&arg_a).ok()?;
    let g_prime = g.derivative().ok()?;
    let rest: Vec<Expr> = factors
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != pair[0].0 && *index != pair[1].0)
        .map(|(_, factor)| (*factor).clone())
        .collect();
    let c = chain_constant(&rebuild_mul(&rest), &g_prime)?;
    if c.is_zero() {
        return None;
    }
    if secant_pair {
        Some(expr_mul_const(c, Expr::Sec(Box::new(arg_a))))
    } else {
        Some(expr_mul_const(c.negated()?, Expr::Csc(Box::new(arg_a))))
    }
}

/// `P(x) * e^(a x + b)` by the repeated-derivative formula, and the plain
/// `c^(a x + b)` pattern.
fn exp_candidate(factors: &[&Expr], whole: &Expr) -> Option<Expr> {
    let mut found: Option<usize> = None;
    for (index, factor) in factors.iter().enumerate() {
        if let Expr::Exp(base, exponent) = factor {
            let is_e = matches!(base.as_ref(), Expr::E);
            let is_number = base.constant().is_some_and(|value| value.numer() > 0 && value != Rational::ONE);
            if (is_e || is_number) && affine_rational(exponent).is_some() {
                if found.is_some() {
                    return None;
                }
                found = Some(index);
            }
        }
    }
    let at = found?;
    let factor = factors[at];
    let Expr::Exp(base, exponent) = factor else {
        return None;
    };
    let (slope, _) = affine_rational(exponent)?;
    if slope.is_zero() {
        return None;
    }
    let rest: Vec<Expr> = factors
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != at)
        .map(|(_, factor)| (*factor).clone())
        .collect();
    if matches!(base.as_ref(), Expr::E) {
        let poly = Polynomial::from_expr(&rebuild_mul(&rest)).ok()?;
        let quotient = exp_quotient(&poly, slope)?;
        let exponential = (*factor).clone();
        return Some(Expr::Mul(
            Box::new(exponential),
            Box::new(poly_to_expr(&quotient)),
        ));
    }
    // A rational base: only the bare exponential, since the quotient
    // would carry a factor of ln(base).
    if !rest.is_empty() && rebuild_mul(&rest) != Expr::Number(Rational::ONE) {
        return None;
    }
    let _ = whole;
    let slope_expr = Expr::Mul(
        Box::new(expr_number(slope)),
        Box::new(Expr::Log {
            base: Box::new(Expr::E),
            arg: base.clone(),
        }),
    );
    Some(Expr::Div(Box::new((*factor).clone()), Box::new(slope_expr)))
}

/// `Q` with `(e^(a x) * Q)' = e^(a x) * P`: the finite sum of signed
/// derivatives of `P` over powers of `a`.
fn exp_quotient(poly: &Polynomial, slope: Rational) -> Option<Polynomial> {
    let mut total = Polynomial::constant(Rational::ZERO);
    let mut term = poly.clone();
    let mut sign = Rational::ONE;
    let mut power = Rational::ONE;
    loop {
        let scale = sign.over(power)?;
        let scaled = term.mul(&Polynomial::constant(scale)).ok()?;
        total = total.add(&scaled).ok()?;
        if term.degree().unwrap_or(0) == 0 {
            break;
        }
        term = term.derivative().ok()?;
        sign = sign.negated()?;
        power = power.times(slope)?;
    }
    Some(total)
}

/// The pieces of a fundamental-theorem body `int_a^b f d<dummy>` or the
/// `∫` spelling, for the derivative lane. Bounds may mention `x`; the
/// integrand is returned without its trailing differential.
pub(super) fn ftc_text_parts(body: &str) -> Option<(&str, &str, &str, char)> {
    let trimmed = body.trim_start();
    let rest = trimmed
        .strip_prefix("int_")
        .or_else(|| trimmed.strip_prefix("∫_"))?;
    let (bounds, rest) = rest.split_once(char::is_whitespace)?;
    let (lo, hi) = bounds.split_once('^')?;
    let text = rest.trim_end();
    let mut chars = text.chars().rev();
    let dummy = chars.next()?;
    if !dummy.is_ascii_alphabetic() {
        return None;
    }
    if chars.next()? != 'd' {
        return None;
    }
    let integrand = text[..text.len() - 1 - dummy.len_utf8()].trim_end();
    if integrand.is_empty() || lo.trim().is_empty() || hi.trim().is_empty() {
        return None;
    }
    Some((lo.trim(), hi.trim(), integrand, dummy))
}

/// The exact value of a constant expression, when every step is exact:
/// the shared `ExactConst` reading first, then trigonometric values at
/// whole and half turns of pi and inverse values at the endpoints, which
/// that reading does not cover.
pub(crate) fn const_value(expr: &Expr) -> Option<ExactConst> {
    if let Some(value) = ExactConst::from_expr(expr) {
        return Some(value);
    }
    // A long sum is folded in a loop, one frame for all its terms.
    if matches!(expr, Expr::Add(..) | Expr::Sub(..)) {
        let mut terms = Vec::new();
        let mut at = expr;
        while let Expr::Add(a, b) | Expr::Sub(a, b) = at {
            terms.push((matches!(at, Expr::Sub(..)), &**b));
            at = a;
        }
        let mut total = const_value(at)?;
        for (minus, term) in terms.into_iter().rev() {
            let value = const_value(term)?;
            total = if minus { total.sub(&value)? } else { total.add(&value)? };
        }
        return Some(total);
    }
    match expr {
        Expr::Neg(inner) => const_value(inner)?.neg(),
        Expr::Add(a, b) => const_value(a)?.add(&const_value(b)?),
        Expr::Sub(a, b) => const_value(a)?.sub(&const_value(b)?),
        Expr::Mul(a, b) => const_value(a)?.mul(&const_value(b)?),
        Expr::Div(a, b) => const_value(a)?.div(&const_value(b)?),
        Expr::Pow(base, by) => const_value(base)?.pow_int(*by),
        Expr::Abs(inner) => {
            let value = const_value(inner)?;
            match value.sign() {
                Some(1) | Some(0) => Some(value),
                Some(-1) => value.neg(),
                _ => None,
            }
        }
        Expr::Sqrt(inner) => {
            let value = const_value(inner)?;
            let rational = value.as_rational()?;
            if rational.numer() < 0 {
                return None;
            }
            ExactConst::pow_of(rational, Rational::new(1, 2)?)
        }
        Expr::Exp(base, by) => {
            if matches!(base.as_ref(), Expr::E) {
                let power = const_value(by)?;
                if let Some(power) = power.as_rational() {
                    return ExactConst::euler_pow(power);
                }
                // `e^(ln A)` is `A`: a lone logarithm atom with a
                // rational coefficient is a rational power of its
                // argument, as in `e^(ln(8)) = 8`.
                if let Some((ExactAtom::Ln(p), coeff)) = power.as_monomial() {
                    return ExactConst::pow_of(Rational::from_int(p), coeff);
                }
                return None;
            }
            let power = const_value(by)?.as_rational()?;
            let base_value = const_value(base)?.as_rational()?;
            if base_value.numer() <= 0 {
                return None;
            }
            ExactConst::pow_of(base_value, power)
        }
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            let value = const_value(arg)?;
            if let Some(rational) = value.as_rational() {
                if rational.numer() <= 0 {
                    return None;
                }
                let num = ExactConst::ln_of_int(rational.numer())?;
                let den = ExactConst::ln_of_int(rational.denom())?;
                return num.sub(&den);
            }
            match value.as_monomial() {
                Some((ExactAtom::Euler(r), coeff)) if coeff == Rational::ONE => {
                    Some(ExactConst::rational(r))
                }
                _ => None,
            }
        }
        Expr::Sin(arg) => trig_turn_value(arg, TrigKind::Sin),
        Expr::Cos(arg) => trig_turn_value(arg, TrigKind::Cos),
        Expr::Tan(arg) => trig_turn_value(arg, TrigKind::Tan),
        Expr::Sec(arg) => trig_turn_value(arg, TrigKind::Sec),
        Expr::Csc(arg) => trig_turn_value(arg, TrigKind::Csc),
        Expr::Cot(arg) => trig_turn_value(arg, TrigKind::Cot),
        Expr::Asin(arg) => {
            let value = const_value(arg)?.as_rational()?;
            let half_pi = ExactConst::pi().scale(Rational::new(1, 2)?)?;
            if value.is_zero() {
                Some(ExactConst::zero())
            } else if value == Rational::ONE {
                Some(half_pi)
            } else if value == Rational::new(-1, 1).unwrap_or(Rational::ONE) {
                half_pi.neg()
            } else {
                None
            }
        }
        Expr::Acos(arg) => {
            let value = const_value(arg)?.as_rational()?;
            if value == Rational::ONE {
                Some(ExactConst::zero())
            } else if value == Rational::new(-1, 1).unwrap_or(Rational::ONE) {
                Some(ExactConst::pi())
            } else if value.is_zero() {
                ExactConst::pi().scale(Rational::new(1, 2)?)
            } else {
                None
            }
        }
        Expr::Atan(arg) => {
            let value = const_value(arg)?.as_rational()?;
            if value.is_zero() {
                Some(ExactConst::zero())
            } else if value == Rational::ONE {
                ExactConst::pi().scale(Rational::new(1, 4)?)
            } else if value == Rational::new(-1, 1).unwrap_or(Rational::ONE) {
                ExactConst::pi().scale(Rational::new(-1, 4)?)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum TrigKind {
    Sin,
    Cos,
    Tan,
    Sec,
    Csc,
    Cot,
}

/// The exact value of a trigonometric function at a whole or half turn:
/// an argument that is an integer or odd-half multiple of pi, read as one
/// pi monomial.
/// An algebraic trig value `(a + b√2 + c√3 + d√6) / q` as an exact
/// constant, for the special-angle evaluations above.
fn algebraic_to_exact(value: Algebraic) -> Option<ExactConst> {
    let mut out = ExactConst::rational(value.c[0]);
    for (index, radical) in [2i128, 3, 6].iter().enumerate() {
        let coeff = value.c[index + 1];
        if coeff.is_zero() {
            continue;
        }
        let term = ExactConst::pow_of(
            Rational::from_int(*radical),
            Rational::new(1, 2)?,
        )?
        .scale(coeff)?;
        out = out.add(&term)?;
    }
    Some(out)
}

/// Whether a polynomial of degree at most two is nonnegative on the
/// whole interval between two rational bounds: endpoints, plus the
/// vertex when it lies inside. Higher degrees stay grey.
fn poly_nonneg_on_interval(poly: &Polynomial, lo: Rational, hi: Rational) -> bool {
    let reversed = matches!(
        compare(lo, hi),
        Ok(std::cmp::Ordering::Greater)
    );
    let (a, b) = if reversed { (hi, lo) } else { (lo, hi) };
    let nonnegative = |point: Rational| match poly.evaluate(point) {
        Some(value) => value.numer() >= 0,
        None => false,
    };
    if !nonnegative(a) || !nonnegative(b) {
        return false;
    }
    if poly.degree() == Some(2) {
        let lead = poly.coeff(2);
        if !lead.is_zero() {
            let vertex = lead
                .times(Rational::from_int(2))
                .and_then(|twice| poly.coeff(1).over(twice))
                .and_then(|v| v.negated());
            if let Some(vertex) = vertex {
                let inside = matches!(
                    compare(vertex, a),
                    Ok(std::cmp::Ordering::Greater)
                ) && matches!(
                    compare(vertex, b),
                    Ok(std::cmp::Ordering::Less)
                );
                if inside && !nonnegative(vertex) {
                    return false;
                }
            }
        }
    }
    true
}

/// Continuity of a single-root integrand `c * sqrt(P)` (or the root
/// alone) on a rational interval, by the radicand's sign there.
fn sqrt_continuous_on(integrand: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    let (Some(lo), Some(hi)) = (lo.as_rational(), hi.as_rational()) else {
        return false;
    };
    let radicand = match integrand {
        Expr::Sqrt(arg) => Some(arg.as_ref()),
        Expr::Mul(a, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::Number(_), Expr::Sqrt(arg)) | (Expr::Sqrt(arg), Expr::Number(_)) => {
                Some(arg.as_ref())
            }
            _ => None,
        },
        Expr::Div(a, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::Sqrt(arg), Expr::Number(_)) => Some(arg.as_ref()),
            _ => None,
        },
        _ => None,
    };
    let Some(arg) = radicand else {
        return false;
    };
    let Ok(poly) = Polynomial::from_expr(arg) else {
        return false;
    };
    if poly.degree().is_some_and(|degree| degree > 2) {
        return false;
    }
    poly_nonneg_on_interval(&poly, lo, hi)
}

fn trig_turn_value(arg: &Expr, kind: TrigKind) -> Option<ExactConst> {
    let value = const_value(arg)?;
    if value.is_zero() {
        return Some(match kind {
            TrigKind::Sin | TrigKind::Tan => ExactConst::zero(),
            TrigKind::Cos | TrigKind::Sec => ExactConst::rational(Rational::ONE),
            TrigKind::Csc | TrigKind::Cot => return None,
        });
    }
    let (atom, coeff) = value.as_monomial()?;
    let ExactAtom::Pi(1) = atom else {
        return None;
    };
    // The turn count in halves: an even count is a whole turn, an odd one
    // the half-turn points.
    let halves = coeff.times(Rational::from_int(2))?;
    let half_num = halves.numer();
    if halves.denom() != 1 {
        // Quarter and sixth turns (`pi/4`, `pi/6`, ...) through the
        // exact algebraic values, so `tan(pi/4) = 1` evaluates.
        if let Some((sin, cos)) = special_sin_cos(coeff) {
            let sin_const = algebraic_to_exact(sin)?;
            let cos_const = algebraic_to_exact(cos)?;
            let one = ExactConst::rational(Rational::ONE);
            return match kind {
                TrigKind::Sin => Some(sin_const),
                TrigKind::Cos => Some(cos_const),
                TrigKind::Tan => {
                    if cos_const.sign() == Some(0) {
                        None
                    } else {
                        sin_const.div(&cos_const)
                    }
                }
                TrigKind::Sec => {
                    if cos_const.sign() == Some(0) {
                        None
                    } else {
                        one.div(&cos_const)
                    }
                }
                TrigKind::Csc => {
                    if sin_const.sign() == Some(0) {
                        None
                    } else {
                        one.div(&sin_const)
                    }
                }
                TrigKind::Cot => {
                    if sin_const.sign() == Some(0) {
                        None
                    } else {
                        cos_const.div(&sin_const)
                    }
                }
            };
        }
        return None;
    }
    let full = half_num.rem_euclid(4);
    let sin: Option<Rational> = match full {
        0 => Some(Rational::ZERO),
        2 => Some(Rational::ZERO),
        1 => Some(Rational::ONE),
        3 => Some(Rational::new(-1, 1)?),
        _ => None,
    };
    let cos: Option<Rational> = match full {
        0 => Some(Rational::ONE),
        2 => Some(Rational::new(-1, 1)?),
        _ => Some(Rational::ZERO),
    };
    let rational = |v: Rational| Some(ExactConst::rational(v));
    match kind {
        TrigKind::Sin => sin.and_then(rational),
        TrigKind::Cos => cos.and_then(rational),
        TrigKind::Tan => {
            let (s, c) = (sin?, cos?);
            if c.is_zero() {
                None
            } else {
                s.over(c).map(ExactConst::rational)
            }
        }
        TrigKind::Sec => {
            let c = cos?;
            if c.is_zero() {
                None
            } else {
                rational(Rational::ONE.over(c)?)
            }
        }
        TrigKind::Csc => {
            let s = sin?;
            if s.is_zero() {
                None
            } else {
                rational(Rational::ONE.over(s)?)
            }
        }
        TrigKind::Cot => {
            let (s, c) = (sin?, cos?);
            if s.is_zero() {
                None
            } else {
                rational(c.over(s)?)
            }
        }
    }
}

/// A bound or claimed value written as text, read as an exact constant.
fn const_text_value(text: &str) -> Option<ExactConst> {
    const_value(&parse(text.trim()).ok()?)
}

/// A candidate antiderivative evaluated at one written bound.
fn eval_candidate_at(candidate: &Expr, bound: &Expr) -> Option<ExactConst> {
    const_value(&subst_x(candidate, bound))
}

/// Every real pole of a rational function: the real roots of its
/// denominator and of each written exclusion. The shared root helper
/// refuses unless every real root is rational, so a returned list is the
/// whole pole set, proved.
fn pole_points(function: &RationalFunction) -> Result<Vec<Rational>, StepError> {
    let mut roots = Vec::new();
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
        roots.extend(rational_real_roots(restriction)?);
    }
    sort_rationals(&mut roots)?;
    roots.dedup();
    Ok(roots)
}

/// Whether no pole lies in the closed interval between two exact bounds.
fn interval_clear_of_poles(
    poles: &[Rational],
    lo: &ExactConst,
    hi: &ExactConst,
) -> bool {
    let span = match hi.sub(lo) {
        Some(diff) => diff,
        None => return false,
    };
    let (low, high) = match span.sign() {
        Some(-1) => (hi, lo),
        Some(_) => (lo, hi),
        None => return false,
    };
    for pole in poles {
        let at = ExactConst::rational(*pole);
        let Some(from_low) = at.sub(low).and_then(|diff| diff.sign()) else {
            return false;
        };
        let Some(to_high) = high.sub(&at).and_then(|diff| diff.sign()) else {
            return false;
        };
        if from_low >= 0 && to_high >= 0 {
            return false;
        }
    }
    true
}

/// The exact value of a definite integral, proved by a candidate
/// antiderivative whose differentiation is verified and whose integrand
/// is continuous on the whole closed interval. A rational monomial value
/// is used first when the bounds are rational. `None` is grey: no proved
/// antiderivative, an unproved continuity, or an endpoint evaluation
/// outside the exact constants.
/// The coefficient of `pi` in an exact constant, when it is a plain
/// multiple of `pi` (zero included).
fn pi_coeff(value: &ExactConst) -> Option<Rational> {
    if value.is_zero() {
        return Some(Rational::ZERO);
    }
    match value.as_monomial()? {
        (ExactAtom::Pi(1), coeff) => Some(coeff),
        _ => None,
    }
}

fn floor_rational(value: Rational) -> i128 {
    value.numer().div_euclid(value.denom())
}

fn ceil_rational(value: Rational) -> i128 {
    let floor = floor_rational(value);
    if value.numer().rem_euclid(value.denom()) == 0 {
        floor
    } else {
        floor + 1
    }
}

fn rational_le(left: Rational, right: Rational) -> bool {
    matches!(
        compare(left, right),
        Ok(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
    )
}

/// A polynomial of degree at most two evaluated at an exact bound.
fn poly_eval_const(poly: &Polynomial, at: &ExactConst) -> Option<ExactConst> {
    let mut out = ExactConst::zero();
    let mut power = ExactConst::rational(Rational::ONE);
    for coeff in &poly.coeffs {
        if !coeff.is_zero() {
            let term = power.scale(*coeff)?;
            out = out.add(&term)?;
        }
        power = power.mul(at)?;
    }
    Some(out)
}

/// Candidate points for a quadratic's signs on an interval: the
/// endpoints, and the vertex (including it outside the interval can
/// only make the checks below stricter, never wrong).
fn poly_candidate_values(poly: &Polynomial, lo: &ExactConst, hi: &ExactConst) -> Option<Vec<i32>> {
    let mut points = vec![*lo, *hi];
    if poly.degree() == Some(2) {
        let lead = poly.coeff(2);
        if !lead.is_zero() {
            let vertex = lead
                .times(Rational::from_int(2))
                .and_then(|twice| poly.coeff(1).over(twice))
                .and_then(|value| value.negated())?;
            points.push(ExactConst::rational(vertex));
        }
    }
    let mut signs = Vec::with_capacity(points.len());
    for point in &points {
        signs.push(poly_eval_const(poly, point)?.sign()?);
    }
    Some(signs)
}

/// Whether `g` is nonzero at every point of the closed interval:
/// a sine or cosine of a pure multiple turns with no zero turn
/// inside, or a quadratic keeping one strict sign at its candidate
/// points. Anything else stays grey.
fn nonzero_on_interval(g: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    let trig = match g {
        Expr::Sin(arg) => Some((arg.as_ref(), false)),
        Expr::Cos(arg) => Some((arg.as_ref(), true)),
        _ => None,
    };
    if let Some((arg, is_cos)) = trig {
        let Some((slope, intercept)) = affine_rational(arg) else {
            return false;
        };
        if !intercept.is_zero() || slope.is_zero() {
            return false;
        }
        let (Some(start), Some(end)) = (
            lo.scale(slope).and_then(|value| pi_coeff(&value)),
            hi.scale(slope).and_then(|value| pi_coeff(&value)),
        ) else {
            return false;
        };
        let (low, high) = if rational_le(start, end) {
            (start, end)
        } else {
            (end, start)
        };
        if is_cos {
            // Zeros at the odd half-turns: no zero exactly when the
            // first odd candidate turn passes the last possible one.
            let (Some(low2), Some(high2)) = (
                low.times(Rational::from_int(2)),
                high.times(Rational::from_int(2)),
            ) else {
                return false;
            };
            let mut turn = ceil_rational(low2);
            if turn % 2 == 0 {
                turn += 1;
            }
            turn > floor_rational(high2)
        } else {
            ceil_rational(low) > floor_rational(high)
        }
    } else if let Ok(poly) = Polynomial::from_expr(g) {
        if poly.degree().is_some_and(|degree| degree > 2) {
            return false;
        }
        let Some(signs) = poly_candidate_values(&poly, lo, hi) else {
            return false;
        };
        signs.iter().all(|sign| *sign > 0) || signs.iter().all(|sign| *sign < 0)
    } else {
        false
    }
}

fn positive_on_interval(g: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    // `|g|` is positive exactly where `g` is nonzero.
    if let Expr::Abs(inner) = g {
        return nonzero_on_interval(inner, lo, hi);
    }
    let Ok(poly) = Polynomial::from_expr(g) else {
        return false;
    };
    if poly.degree().is_some_and(|degree| degree > 2) {
        return false;
    }
    let (Some(at_lo), Some(at_hi)) = (
        poly_eval_const(&poly, lo).and_then(|value| value.sign()),
        poly_eval_const(&poly, hi).and_then(|value| value.sign()),
    ) else {
        return false;
    };
    at_lo > 0 && at_hi > 0 && nonzero_on_interval(g, lo, hi)
}

fn nonnegative_on_interval(g: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    // An absolute value is nonnegative everywhere.
    if matches!(g, Expr::Abs(_)) {
        return true;
    }
    let Ok(poly) = Polynomial::from_expr(g) else {
        return false;
    };
    if poly.degree().is_some_and(|degree| degree > 2) {
        return false;
    }
    match poly_candidate_values(&poly, lo, hi) {
        Some(signs) => signs.iter().all(|sign| *sign >= 0),
        None => false,
    }
}

/// Whether every domain restriction an expression carries holds at
/// every point of the closed interval, by the checks above.
pub(super) fn interval_satisfies(expr: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    let Some(restrictions) = expr_restrictions(expr) else {
        return false;
    };
    restrictions.iter().all(|restriction| match restriction {
        Restrict::Ne(g) => nonzero_on_interval(g, lo, hi),
        Restrict::Pos(g) => positive_on_interval(g, lo, hi),
        Restrict::NonNeg(g) => nonnegative_on_interval(g, lo, hi),
        Restrict::AbsLe(_) => false,
    })
}

/// Whether a polynomial restriction has no root inside the open
/// interval, so an endpoint root is harmless here.
fn open_nonzero(g: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    if nonzero_on_interval(g, lo, hi) {
        return true;
    }
    match g {
        Expr::Sqrt(inner) | Expr::Abs(inner) => open_nonzero(inner, lo, hi),
        _ => {
            let (Some(lo_r), Some(hi_r)) = (lo.as_rational(), hi.as_rational()) else {
                return false;
            };
            let Ok(poly) = Polynomial::from_expr(g) else {
                return false;
            };
            if poly.is_zero() {
                return false;
            }
            let (low, high) = if compare(lo_r, hi_r).is_ok_and(|o| o == Ordering::Greater) {
                (hi_r, lo_r)
            } else {
                (lo_r, hi_r)
            };
            super::applications::roots_between(&poly, low, high).is_ok_and(|n| n == 0)
        }
    }
}

/// Whether `g` is positive at every interior point: the closed check,
/// or nonnegative with no interior root.
fn open_positive(g: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    if positive_on_interval(g, lo, hi) {
        return true;
    }
    match g {
        Expr::Abs(inner) => open_nonzero(inner, lo, hi),
        Expr::Sqrt(inner) => open_positive(inner, lo, hi),
        _ => {
            let Ok(poly) = Polynomial::from_expr(g) else {
                return false;
            };
            !poly.is_zero()
                && nonnegative_on_interval(g, lo, hi)
                && open_nonzero(g, lo, hi)
        }
    }
}

/// Whether every domain restriction holds on the open interval, so the
/// expression is continuous at every interior point even if an end is
/// singular.
fn open_interval_satisfies(expr: &Expr, lo: &ExactConst, hi: &ExactConst) -> bool {
    if entire_everywhere(expr) {
        return true;
    }
    let Some(restrictions) = expr_restrictions(expr) else {
        return false;
    };
    restrictions.iter().all(|restriction| match restriction {
        Restrict::Ne(g) => open_nonzero(g, lo, hi),
        Restrict::Pos(g) => open_positive(g, lo, hi),
        Restrict::NonNeg(g) => nonnegative_on_interval(g, lo, hi),
        Restrict::AbsLe(_) => false,
    })
}

/// A vanishing polynomial times the logarithm of a vanishing argument
/// tends to zero (`x ln x` at `0`): the logarithm grows slower than
/// any positive power of the distance to the end.
fn vanishing_times_log(factor: &Expr, log_side: &Expr, bound: &ExactConst) -> bool {
    let Some(at) = bound.as_rational() else {
        return false;
    };
    let Expr::Log { base, arg } = log_side else {
        return false;
    };
    if !matches!(base.as_ref(), Expr::E) {
        return false;
    }
    let (Ok(poly), Ok(arg_poly)) = (
        Polynomial::from_expr(factor),
        Polynomial::from_expr(arg),
    ) else {
        return false;
    };
    !poly.is_zero()
        && poly.evaluate(at).is_some_and(|value| value.is_zero())
        && arg_poly.evaluate(at).is_some_and(|value| value.is_zero())
}

/// The one-sided limit of a candidate at an end of its interval, for
/// the endpoint-singular fundamental theorem: the value there when the
/// candidate is defined there, else the limit rules for sums and
/// products, with `x ln x`-shaped terms vanishing.
fn candidate_end_limit(expr: &Expr, bound: &ExactConst) -> Option<ExactConst> {
    match expr {
        Expr::Number(value) => Some(ExactConst::rational(*value)),
        Expr::E => Some(ExactConst::euler()),
        Expr::Pi => Some(ExactConst::pi()),
        Expr::X => Some(*bound),
        Expr::Neg(inner) => candidate_end_limit(inner, bound)?.neg(),
        Expr::Add(a, b) => candidate_end_limit(a, bound)?.add(&candidate_end_limit(b, bound)?),
        Expr::Sub(a, b) => candidate_end_limit(a, bound)?.sub(&candidate_end_limit(b, bound)?),
        Expr::Mul(a, b) => {
            match (
                candidate_end_limit(a, bound),
                candidate_end_limit(b, bound),
            ) {
                (Some(left), Some(right)) => left.mul(&right),
                (left, right) => {
                    let vanishing = (left.is_some_and(|value| value.is_zero())
                        && right.is_none()
                        && vanishing_times_log(a, b, bound))
                        || (right.is_some_and(|value| value.is_zero())
                            && left.is_none()
                            && vanishing_times_log(b, a, bound));
                    vanishing.then(ExactConst::zero)
                }
            }
        }
        Expr::Div(a, b) => candidate_end_limit(a, bound)?.div(&candidate_end_limit(b, bound)?),
        Expr::Pow(base, by) if *by >= 0 => {
            candidate_end_limit(base, bound)?.pow_int(*by)
        }
        Expr::Sqrt(inner) => {
            let inside = candidate_end_limit(inner, bound)?.as_rational()?;
            const_value(&Expr::Sqrt(Box::new(Expr::Number(inside))))
        }
        Expr::Abs(inner) => {
            let value = candidate_end_limit(inner, bound)?;
            match value.sign() {
                Some(-1) => value.neg(),
                Some(_) => Some(value),
                None => None,
            }
        }
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            let inside = candidate_end_limit(arg, bound)?;
            if inside.sign() == Some(1) {
                exact_ln_of(inside)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The candidate's limit at one end: its value there when defined
/// (continuity on the interior is checked by the caller), else the
/// limit rules above.
fn candidate_limit_at_end(
    candidate: &Expr,
    bound_expr: &Expr,
    bound: &ExactConst,
) -> Option<ExactConst> {
    const_value(&subst_x(candidate, bound_expr)).or_else(|| candidate_end_limit(candidate, bound))
}

fn definite_value(body: &str, lo_text: &str, hi_text: &str) -> Option<ExactConst> {
    let lo = rational_value(lo_text).ok();
    let hi = rational_value(hi_text).ok();
    if let (Some(lo), Some(hi)) = (lo, hi) {
        if let Ok(function) = rational_integrand(body) {
            let (low, high) = if compare(lo, hi).is_ok_and(|o| o == Ordering::Greater) {
                (hi, lo)
            } else {
                (lo, hi)
            };
            if defined_on_interval(&function, low, high).is_ok() {
                if lo == hi {
                    return Some(ExactConst::zero());
                }
                if let Ok(primitive) = monomial_primitive(&function) {
                    if let Ok(value) = primitive.difference(lo, hi) {
                        return Some(ExactConst::rational(value));
                    }
                }
            }
        }
    }
    let lo_expr = parse(lo_text.trim()).ok()?;
    let hi_expr = parse(hi_text.trim()).ok()?;
    let lo_const = const_value(&lo_expr)?;
    let hi_const = const_value(&hi_expr)?;
    let integrand = parse(body.trim()).ok()?;
    // A zero power at a zero base has no value there, even when the hole is
    // removable: the integral over an interval containing it stays grey.
    if super::definite::zero_power_at(&integrand, &lo_expr)
        || super::definite::zero_power_at(&integrand, &hi_expr)
    {
        return None;
    }
    let candidate = antiderivative_candidate(&integrand)?;
    // Continuity across the interval: a rational integrand is cleared by
    // its proved pole set, and an everywhere-defined integrand by its
    // shape. Anything else stays grey on the closed interval, and may
    // still be judged when only an end is singular (see below).
    let integrand_closed = match RationalFunction::from_expr(&integrand) {
        Ok(function) => pole_points(&function).is_ok_and(|poles| {
            interval_clear_of_poles(&poles, &lo_const, &hi_const)
        }),
        Err(_) => {
            entire_everywhere(&integrand)
                || sqrt_continuous_on(&integrand, &lo_const, &hi_const)
                || interval_satisfies(&integrand, &lo_const, &hi_const)
        }
    };
    match derivative_claim_exprs(&candidate, &integrand) {
        Ok(DerivativeCheck::Right { .. }) => {}
        _ => return None,
    }
    let candidate_closed = entire_everywhere(&candidate)
        || sqrt_continuous_on(&candidate, &lo_const, &hi_const)
        || interval_satisfies(&candidate, &lo_const, &hi_const);
    if integrand_closed && candidate_closed {
        let at_hi = eval_candidate_at(&candidate, &hi_expr)?;
        let at_lo = eval_candidate_at(&candidate, &lo_expr)?;
        return at_hi.sub(&at_lo);
    }
    // Convergent with an infinite integrand at an end (`int_0^4 1/sqrt(x)
    // dx`, `int_0^1 ln(x) dx`): both sides are continuous on the open
    // interval, and the candidate's one-sided limits at the ends are
    // exact, so the improper value is their difference.
    if open_interval_satisfies(&integrand, &lo_const, &hi_const)
        && open_interval_satisfies(&candidate, &lo_const, &hi_const)
    {
        let at_hi = candidate_limit_at_end(&candidate, &hi_expr, &hi_const)?;
        let at_lo = candidate_limit_at_end(&candidate, &lo_expr, &lo_const)?;
        return at_hi.sub(&at_lo);
    }
    None
}

/// Whether two rational functions are the same function, exclusions aside.
fn rational_functions_equal(left: &RationalFunction, right: &RationalFunction) -> bool {
    match (
        left.numerator.mul(&right.denominator),
        right.numerator.mul(&left.denominator),
    ) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}

/// Whether a plain product of factors is the same written product up to
/// factor order, folded numeric factors and `f^1` factors. Every rewrite
/// is an exact identity wherever both sides are defined, and the factor
/// sets match, so the domains match too.
fn product_shape_equal(left: &Expr, right: &Expr) -> bool {
    fn shape(expr: &Expr) -> Option<(Rational, Vec<String>)> {
        let mut factors: Vec<&Expr> = Vec::new();
        flatten_mul(expr, &mut factors);
        let mut scale = Rational::ONE;
        let mut names: Vec<String> = Vec::new();
        for factor in factors {
            match factor {
                Expr::Number(value) => {
                    scale = scale.times(*value)?;
                }
                Expr::Neg(inner) => {
                    scale = scale.times(Rational::new(-1, 1)?)?;
                    names.push(format!("{inner:?}"));
                }
                Expr::Pow(base, 1) => names.push(format!("{base:?}")),
                other => names.push(format!("{other:?}")),
            }
        }
        names.sort();
        Some((scale, names))
    }
    shape(left).is_some_and(|a| shape(right).is_some_and(|b| a == b))
}

/// Whether a claimed primitive and a generated candidate are provably the
/// same expression.
fn primitive_matches_candidate(claimed: &Expr, candidate: &Expr) -> bool {
    if claimed == candidate {
        return true;
    }
    if let (Ok(a), Ok(b)) = (
        RationalFunction::from_expr(claimed),
        RationalFunction::from_expr(candidate),
    ) {
        if rational_functions_equal(&a, &b) {
            return true;
        }
    }
    product_shape_equal(claimed, candidate)
}

fn unnegated(expr: &Expr) -> &Expr {
    match expr {
        Expr::Neg(inner) => inner,
        other => other,
    }
}

/// Whether a primitive proven correct by differentiation is defined at
/// every point where the integrand is, for the specific shapes where the
/// two domains can be read off exactly. This is the condition for an
/// explicit `+ C` family claim to be green: `ln(x) + C` for `1/x` still
/// fails it, because no shape below covers a bare logarithm primitive
/// over a wider integrand domain.
fn family_domain_covers(integrand: &Expr, primitive: &Expr) -> bool {
    if entire_everywhere(integrand) && entire_everywhere(primitive) {
        return true;
    }
    if let (Ok(integrand_rf), Ok(primitive_rf)) = (
        RationalFunction::from_expr(integrand),
        RationalFunction::from_expr(primitive),
    ) {
        if let (Ok(a), Ok(b)) = (pole_points(&integrand_rf), pole_points(&primitive_rf)) {
            if a == b {
                return true;
            }
        }
    }
    let primitive_negated = matches!(primitive, Expr::Neg(_));
    let primitive = unnegated(primitive);
    let integrand = unnegated(integrand);
    // `ln|sec(g) + tan(g)|` and its cosecant twin, alone or as a part of
    // a cube reduction: every part is defined exactly where the secant
    // or cosecant factor is, so one constant serves on each interval.
    if trig_family_covers(integrand, primitive, primitive_negated) {
        return true;
    }
    // `ln|g|` against `c/g`, and the logarithm-of-trigonometric pairs.
    if let Expr::Log { base, arg } = primitive {
        if matches!(base.as_ref(), Expr::E) {
            if let Expr::Abs(inner) = arg.as_ref() {
                if let Expr::Div(num, den) = integrand {
                    if matches!(num.as_ref(), Expr::Number(_)) && **den == **inner {
                        return true;
                    }
                }
                if let Some((head, trig_arg)) = log_abs_trig_head(inner) {
                    if let Some((other_head, other_arg)) = direct_trig_head(integrand) {
                        if other_arg == trig_arg {
                            let sign = if primitive_negated { -1 } else { 1 };
                            let ok = matches!(
                                (head, sign, other_head),
                                (TrigHeadName::Cos, -1, TrigHeadName::Tan)
                                    | (TrigHeadName::Sec, 1, TrigHeadName::Tan)
                                    | (TrigHeadName::Sin, 1, TrigHeadName::Cot)
                                    | (TrigHeadName::Csc, -1, TrigHeadName::Cot)
                            );
                            if ok {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    // `tan(g)` against a `cos(g)^-2` integrand in its written shapes:
    // `sec(g)^2`, `1/cos(g)^2`, or `(1/cos(g))^2`.
    if let Expr::Tan(arg) = primitive {
        let sec_sq = match integrand {
            Expr::Pow(base, 2) => match base.as_ref() {
                Expr::Sec(sec_arg) if sec_arg == arg => true,
                Expr::Div(num, den) => {
                    matches!(num.as_ref(), Expr::Number(_))
                        && matches!(den.as_ref(), Expr::Cos(cos_arg) if cos_arg == arg)
                }
                _ => false,
            },
            Expr::Div(num, den) => {
                matches!(num.as_ref(), Expr::Number(_))
                    && match den.as_ref() {
                        Expr::Pow(base, 2) => {
                            matches!(base.as_ref(), Expr::Cos(cos_arg) if cos_arg == arg)
                        }
                        _ => false,
                    }
            }
            _ => false,
        };
        if sec_sq {
            return true;
        }
    }
    // `asin(g)` or `acos(g)` against `1/sqrt(1 - g^2)`.
    let inverse_arg = match primitive {
        Expr::Asin(arg) | Expr::Acos(arg) => Some(arg.as_ref()),
        _ => None,
    };
    if let Some(arg) = inverse_arg {
        if let Expr::Div(num, den) = integrand {
            if matches!(num.as_ref(), Expr::Number(_)) {
                if let Expr::Sqrt(radicand) = den.as_ref() {
                    if let Expr::Sub(one, square) = radicand.as_ref() {
                        if matches!(one.as_ref(), Expr::Number(v) if *v == Rational::ONE) {
                            if let Expr::Pow(base, 2) = square.as_ref() {
                                if base.as_ref() == arg {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // A square-root integrand and a primitive built from the same root:
    // both live exactly where the radicand is nonnegative.
    let root_arg = match integrand {
        Expr::Sqrt(arg) => Some(arg.as_ref()),
        Expr::Div(_, den) => match den.as_ref() {
            Expr::Sqrt(arg) => Some(arg.as_ref()),
            _ => None,
        },
        _ => None,
    };
    if let Some(arg) = root_arg {
        let mut factors: Vec<&Expr> = Vec::new();
        flatten_mul(primitive, &mut factors);
        let has_root = factors
            .iter()
            .any(|f| matches!(f, Expr::Sqrt(inner) if inner.as_ref() == arg));
        let rest_polynomial = factors.iter().all(|f| {
            matches!(f, Expr::Sqrt(inner) if inner.as_ref() == arg)
                || RationalFunction::from_expr(f).is_ok()
        });
        if has_root && rest_polynomial && !factors.is_empty() {
            return true;
        }
    }
    // A logarithm integrand and a primitive whose every part is defined
    // exactly where the logarithm is.
    if let Expr::Log { base, arg } = integrand {
        if matches!(base.as_ref(), Expr::E) && primitive_covers_log(primitive, arg) {
            return true;
        }
    }
    // The general exact test: every definedness restriction of the
    // primitive is implied by the integrand's own restrictions (or
    // holds wherever anything is defined, as `x^2 + 1 > 0` does).
    // A primitive undefined on part of the integrand's domain, such
    // as `ln(2x + 3)` for `1 / (2x + 3)`, is not covered and the
    // `+ C` claim stays grey, exactly as `ln(x) + C` for `1 / x` does.
    if let (Some(integrand_restrictions), Some(primitive_restrictions)) = (
        expr_restrictions(integrand),
        expr_restrictions(primitive),
    ) {
        if restrictions_all_covered(&integrand_restrictions, &primitive_restrictions) {
            return true;
        }
    }
    false
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TrigHeadName {
    Sin,
    Cos,
    Tan,
    Sec,
    Csc,
    Cot,
}

fn log_abs_trig_head(expr: &Expr) -> Option<(TrigHeadName, &Expr)> {
    direct_trig_head(expr)
}

/// `(secant?, arg)` when the expression is `ln|sec(arg) + tan(arg)|`
/// or `ln|csc(arg) + cot(arg)|`, in either written order.
fn log_sum_head(expr: &Expr) -> Option<(bool, Expr)> {
    let Expr::Log { base, arg } = expr else {
        return None;
    };
    if !matches!(base.as_ref(), Expr::E) {
        return None;
    }
    let Expr::Abs(inner) = arg.as_ref() else {
        return None;
    };
    let Expr::Add(a, b) = inner.as_ref() else {
        return None;
    };
    let pair = |first: &Expr, second: &Expr| -> Option<(bool, Expr)> {
        match (first, second) {
            (Expr::Sec(g), Expr::Tan(h)) if g == h => Some((true, (**g).clone())),
            (Expr::Tan(g), Expr::Sec(h)) if g == h => Some((true, (**g).clone())),
            (Expr::Csc(g), Expr::Cot(h)) if g == h => Some((false, (**g).clone())),
            (Expr::Cot(g), Expr::Csc(h)) if g == h => Some((false, (**g).clone())),
            _ => None,
        }
    };
    pair(a.as_ref(), b.as_ref())
}

/// The expression with numeric constant factors and outer negations
/// removed, and whether an odd number of negations was removed.
fn signed_core(expr: &Expr) -> (bool, Expr) {
    let mut negated = false;
    let mut current = expr.clone();
    loop {
        match &current {
            Expr::Neg(inner) => {
                negated = !negated;
                current = (**inner).clone();
            }
            Expr::Mul(..) => {
                let mut factors: Vec<&Expr> = Vec::new();
                flatten_mul(&current, &mut factors);
                // Nothing to strip: rebuilding the same product would
                // loop here forever.
                if factors.iter().all(|f| f.constant().is_none()) {
                    break;
                }
                let mut sign = Rational::ONE;
                let mut kept: Vec<Expr> = Vec::new();
                for factor in factors {
                    match factor.constant() {
                        Some(value) => {
                            if value.numer() < 0 {
                                sign = sign.negated().unwrap_or(sign);
                            }
                        }
                        None => kept.push(factor.clone()),
                    }
                }
                if sign.numer() < 0 {
                    negated = !negated;
                }
                current = kept
                    .into_iter()
                    .reduce(|acc, f| Expr::Mul(Box::new(acc), Box::new(f)))
                    .unwrap_or(Expr::Number(Rational::ONE));
            }
            Expr::Div(num, den) => match den.constant() {
                Some(value) if !value.is_zero() => {
                    if value.numer() < 0 {
                        negated = !negated;
                    }
                    current = (**num).clone();
                }
                _ => break,
            },
            _ => break,
        }
    }
    (negated, current)
}

/// Whether parts of a cube-reduction primitive are each defined exactly
/// where the secant or cosecant factor is: the product pair and the
/// logarithm sum, under sums, negations and constant scalings.
fn trig_part_covered(secant: bool, arg: &Expr, part: &Expr) -> bool {
    match part {
        Expr::Neg(inner) => trig_part_covered(secant, arg, inner),
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            trig_part_covered(secant, arg, a) && trig_part_covered(secant, arg, b)
        }
        Expr::Div(num, den) if den.constant().is_some_and(|c| !c.is_zero()) => {
            trig_part_covered(secant, arg, num)
        }
        Expr::Mul(..) => {
            let mut factors: Vec<&Expr> = Vec::new();
            flatten_mul(part, &mut factors);
            let kept: Vec<&Expr> = factors
                .into_iter()
                .filter(|f| f.constant().is_none())
                .collect();
            if kept.len() == 1 {
                return trig_part_covered(secant, arg, kept[0]);
            }
            if kept.len() != 2 {
                return false;
            }
            let pair = |first: &Expr, second: &Expr| -> bool {
                match (first, second) {
                    (Expr::Sec(g), Expr::Tan(h)) if g.as_ref() == arg => h.as_ref() == arg,
                    (Expr::Tan(g), Expr::Sec(h)) if g.as_ref() == arg => h.as_ref() == arg,
                    (Expr::Csc(g), Expr::Cot(h)) if g.as_ref() == arg => h.as_ref() == arg,
                    (Expr::Cot(g), Expr::Csc(h)) if g.as_ref() == arg => h.as_ref() == arg,
                    _ => false,
                }
            };
            secant == matches!(kept[0], Expr::Sec(_) | Expr::Tan(_)) && pair(kept[0], kept[1])
        }
        Expr::Log { .. } => log_sum_head(part).is_some_and(|(sec, g)| sec == secant && g == *arg),
        _ => false,
    }
}

/// The secant, cosecant and cube family shapes of
/// `family_domain_covers`: the primitive's every part is defined
/// exactly where its integrand factor is.
fn trig_family_covers(integrand: &Expr, primitive: &Expr, primitive_negated: bool) -> bool {
    let (integrand_negated, integrand_core) = signed_core(integrand);
    let (primitive_scaled_negated, primitive_core) = signed_core(primitive);
    let primitive_negated = primitive_negated ^ primitive_scaled_negated;
    let head = match &integrand_core {
        Expr::Sec(arg) => (true, arg.as_ref().clone(), false),
        Expr::Csc(arg) => (false, arg.as_ref().clone(), false),
        Expr::Pow(inner, 3) => match inner.as_ref() {
            Expr::Sec(arg) => (true, arg.as_ref().clone(), true),
            Expr::Csc(arg) => (false, arg.as_ref().clone(), true),
            _ => return false,
        },
        _ => return false,
    };
    let (secant, arg, cube) = head;
    if cube {
        return trig_part_covered(secant, &arg, &primitive_core);
    }
    // A bare secant wants the logarithm sum with the same sign as the
    // integrand's coefficient; a bare cosecant wants the opposite.
    let sign_matches = if secant {
        integrand_negated == primitive_negated
    } else {
        integrand_negated != primitive_negated
    };
    sign_matches
        && log_sum_head(&primitive_core).is_some_and(|(sec, g)| sec == secant && g == arg)
}

fn direct_trig_head(expr: &Expr) -> Option<(TrigHeadName, &Expr)> {
    match expr {
        Expr::Sin(arg) => Some((TrigHeadName::Sin, arg)),
        Expr::Cos(arg) => Some((TrigHeadName::Cos, arg)),
        Expr::Tan(arg) => Some((TrigHeadName::Tan, arg)),
        Expr::Sec(arg) => Some((TrigHeadName::Sec, arg)),
        Expr::Csc(arg) => Some((TrigHeadName::Csc, arg)),
        Expr::Cot(arg) => Some((TrigHeadName::Cot, arg)),
        _ => None,
    }
}

/// Whether every part of a primitive is a polynomial part or the same
/// logarithm, so the primitive is defined exactly where that logarithm is.
fn primitive_covers_log(primitive: &Expr, arg: &Expr) -> bool {
    match primitive {
        Expr::Log { base, arg: found } => {
            matches!(base.as_ref(), Expr::E) && found.as_ref() == arg
        }
        Expr::Neg(inner) => primitive_covers_log(inner, arg),
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            (primitive_covers_log(a, arg) || polynomial_part(a))
                && (primitive_covers_log(b, arg) || polynomial_part(b))
        }
        Expr::Mul(..) => {
            let mut factors: Vec<&Expr> = Vec::new();
            flatten_mul(primitive, &mut factors);
            factors.iter().all(|f| primitive_covers_log(f, arg) || polynomial_part(f))
        }
        _ => polynomial_part(primitive),
    }
}

fn polynomial_part(expr: &Expr) -> bool {
    RationalFunction::from_expr(expr).is_ok_and(|f| {
        f.denominator.degree().unwrap_or(0) == 0 && f.exclusions.is_empty()
    })
}

/// The candidate-antiderivative theorem for an indefinite claim whose
/// claimed primitive the textual differentiator refused: the generated
/// candidate must match the claim and be proved by differentiation.
fn candidate_antideriv_check(
    body: &str,
    primitive: &str,
    family: bool,
) -> Result<IntegralCheck, StepError> {
    let integrand = parse(body.trim()).map_err(|_| StepError::UnsupportedIntegral)?;
    let claimed = parse(primitive).map_err(|_| StepError::UnsupportedIntegral)?;
    let candidate =
        antiderivative_candidate(&integrand).ok_or(StepError::UnsupportedIntegral)?;
    if !primitive_matches_candidate(&claimed, &candidate) {
        return Err(StepError::UnsupportedIntegral);
    }
    match derivative_claim_exprs(&candidate, &integrand) {
        Ok(DerivativeCheck::Right { domain }) => {
            if family
                && domain != DerivativeDomain::AllReals
                && !family_domain_covers(&integrand, &claimed)
            {
                return Err(StepError::UnsupportedIntegral);
            }
            Ok(IntegralCheck::Antiderivative { family, domain })
        }
        // The textual differentiator may refuse a shape its symbolic
        // counterpart proves by the chain rule and a trigonometric
        // identity (the secant cube). Differentiation into exact
        // equality is the same proof the definite lane accepts.
        _ if super::definite::proves(&candidate, &integrand) => {
            if family && !family_domain_covers(&integrand, &claimed) {
                return Err(StepError::UnsupportedIntegral);
            }
            Ok(IntegralCheck::Antiderivative {
                family,
                domain: DerivativeDomain::Unlisted,
            })
        }
        _ => Err(StepError::UnsupportedIntegral),
    }
}

/// `average value of f on [a, b]`, or `from a to b`.
fn average_words(side: &str) -> Option<(&str, &str, &str)> {
    let rest = side.trim().strip_prefix("average value of ")?;
    let (body, lo, hi) = if let Some((body, ends)) = rest.split_once(" on [") {
        let (lo, hi) = ends.strip_suffix(']')?.split_once(',')?;
        (body, lo, hi)
    } else {
        let (body, ends) = rest.split_once(" from ")?;
        let (lo, hi) = ends.split_once(" to ")?;
        (body, lo, hi)
    };
    Some((body.trim(), lo.trim(), hi.trim()))
}

/// An average-value claim: a constant factor times a definite integral,
/// as in `1/(2-0) int_0^2 x^2 dx`. Returns the factor text and the
/// definite pieces when the left side has that shape.
fn average_left(side: &str) -> Option<(String, String, String, String)> {
    if let Some((body, lo, hi)) = average_words(side) {
        return Some((format!("1/(({hi})-({lo}))"), lo.into(), hi.into(), body.into()));
    }
    let mut search_from = 0;
    while let Some(at) = side[search_from..].find("int") {
        let start = search_from + at;
        let before = &side[..start];
        let boundary = before.is_empty()
            || before.ends_with(char::is_whitespace)
            || before.ends_with(')')
            || before.ends_with('(');
        if boundary {
            if let Some((lo, hi, body)) = definite_left(&side[start..]) {
                let factor = before.trim();
                if !factor.is_empty() {
                    return Some((
                        factor.to_string(),
                        lo.to_string(),
                        hi.to_string(),
                        body.to_string(),
                    ));
                }
            }
        }
        search_from = start + 3;
    }
    None
}

fn check_average(
    factor_text: &str,
    body: &str,
    lo: &str,
    hi: &str,
    claimed: &str,
) -> Result<IntegralCheck, StepError> {
    if let Some(judged) = super::definite::definite_claim(factor_text, body, lo, hi, claimed) {
        return Ok(judged);
    }
    let factor = const_text_value(factor_text).ok_or(StepError::UnsupportedIntegral)?;
    let value = definite_value(body, lo, hi).ok_or(StepError::UnsupportedIntegral)?;
    let actual = factor.mul(&value).ok_or(StepError::UnsupportedIntegral)?;
    let claimed_value =
        const_text_value(claimed).ok_or(StepError::UnsupportedIntegral)?;
    if actual == claimed_value {
        Ok(IntegralCheck::Definite)
    } else if actual.proved_ne(&claimed_value) {
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::ValueConst {
                actual: actual.text(),
                claimed: claimed_value.text(),
            },
        })
    } else {
        Err(StepError::UnsupportedIntegral)
    }
}

/// The definite lane's own exact value, compared through exact
/// constants when its text form cannot be spanned: a disc integral
/// `int_0^3 sqrt(9-x^2) dx` is `9pi/4`, and a claim of `9pi/2` is then
/// proved unequal, not merely unspanned.
fn definite_expr_claim(
    body: &str,
    lo_text: &str,
    hi_text: &str,
    claimed: &str,
) -> Option<Result<IntegralCheck, StepError>> {
    let integrand = parse(body.trim()).ok()?;
    let lo = parse(lo_text.trim()).ok()?;
    let hi = parse(hi_text.trim()).ok()?;
    let value = super::definite::definite_expr(&integrand, &lo, &hi)?;
    let claimed_expr = parse(claimed.trim()).ok()?;
    if calc_exprs_equal(&value, &claimed_expr) {
        return Some(Ok(IntegralCheck::Definite));
    }
    let actual = const_value(&value)?;
    let claimed_value = const_value(&claimed_expr)
        .or_else(|| const_text_value(claimed))?;
    if actual == claimed_value {
        Some(Ok(IntegralCheck::Definite))
    } else if actual.proved_ne(&claimed_value) {
        Some(Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::ValueConst {
                actual: actual.text(),
                claimed: claimed_value.text(),
            },
        }))
    } else {
        None
    }
}

fn check_definite_candidate(
    body: &str,
    lo: &str,
    hi: &str,
    claimed: &str,
) -> Result<IntegralCheck, StepError> {
    let actual = definite_value(body, lo, hi).ok_or(StepError::UnsupportedIntegral)?;
    let claimed_value =
        const_text_value(claimed).ok_or(StepError::UnsupportedIntegral)?;
    if actual == claimed_value {
        Ok(IntegralCheck::Definite)
    } else if actual.proved_ne(&claimed_value) {
        Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::ValueConst {
                actual: actual.text(),
                claimed: claimed_value.text(),
            },
        })
    } else {
        Err(StepError::UnsupportedIntegral)
    }
}


/// Whether the derivative of the primitive and the integrand are the
/// same rational function, by exact cross-multiplication. Exclusions
/// are not compared: the identity is read wherever the integrand is
/// defined, which is exactly the domain the claim then stands on.
fn rational_derivative_matches(integrand: &Expr, primitive: &Expr) -> bool {
    let Some(diff) = diff_expr(primitive) else {
        return false;
    };
    match (
        RationalFunction::from_expr(&diff),
        RationalFunction::from_expr(integrand),
    ) {
        (Ok(a), Ok(b)) => rational_functions_equal(&a, &b),
        _ => false,
    }
}

/// The integrand's own domain, as a `DerivativeDomain`: the rational
/// exclusion points when there are any, else unlisted.
fn integrand_domain(integrand: &Expr) -> DerivativeDomain {
    let Ok(function) = RationalFunction::from_expr(integrand) else {
        return DerivativeDomain::Unlisted;
    };
    match pole_points(&function) {
        Ok(points) if !points.is_empty() => DerivativeDomain::Excludes(points),
        _ => DerivativeDomain::Unlisted,
    }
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
                let covered = match (parse(integrand), parse(&primitive)) {
                    (Ok(integrand_expr), Ok(primitive_expr)) => {
                        family_domain_covers(&integrand_expr, &primitive_expr)
                    }
                    _ => false,
                };
                if !covered {
                    return Err(StepError::UnsupportedIntegral);
                }
            }
            Ok(IntegralCheck::Antiderivative { family, domain })
        }
        // A domain-only mismatch is a branch/domain question, not a false
        // value. Keep it grey instead of calling a partial primitive red.
        // One exception is proved exactly here: when the integrand and
        // the derivative of the primitive are the same rational
        // function, the primitive holds wherever the integrand is
        // defined, even at a removable hole where it is also defined
        // (`x^3/3 + x` for `(x^3+x)/x` at `0`). The claim then stands
        // on the integrand's own domain.
        Ok(DerivativeCheck::DomainOnly(_)
            | DerivativeCheck::Wrong { evidence: DerivativeEvidence::Domain { .. } }) => {
            match (parse(integrand), parse(&primitive)) {
                (Ok(integrand_expr), Ok(primitive_expr))
                    if rational_derivative_matches(&integrand_expr, &primitive_expr) =>
                {
                    let domain = integrand_domain(&integrand_expr);
                    if family
                        && domain != DerivativeDomain::AllReals
                        && !family_domain_covers(&integrand_expr, &primitive_expr)
                    {
                        return Err(StepError::UnsupportedIntegral);
                    }
                    Ok(IntegralCheck::Antiderivative { family, domain })
                }
                // The generated candidate may still prove the claim
                // by differentiation where the textual lane stopped
                // at the domain question.
                _ => candidate_antideriv_check(body, &primitive, family),
            }
        }
        Ok(DerivativeCheck::Wrong { evidence }) => Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::Antiderivative(evidence),
        }),
        Err(_) => candidate_antideriv_check(body, &primitive, family),
    }
}

/// A definite integral with a letter in a bound (`int_0^x t^2 dt`):
/// the fundamental theorem with the bounds left symbolic. Only an
/// integrand and a candidate defined on the whole line are judged, so
/// the interval between the bounds needs no case split; anything else
/// stays with the lanes below.
/// Whether two expressions take different exact values at some
/// rational point where both are defined.
fn differs_at_a_point(left: &Expr, right: &Expr) -> bool {
    [0, 1, -1, 2, -2].iter().any(|at| {
        let point = Expr::Number(Rational::from_int(i128::from(*at)));
        match (
            const_value(&subst_x(left, &point)),
            const_value(&subst_x(right, &point)),
        ) {
            (Some(a), Some(b)) => a != b,
            _ => false,
        }
    })
}

fn symbolic_bound_definite(
    body: &str,
    lo_text: &str,
    hi_text: &str,
    claimed: &str,
) -> Option<Result<IntegralCheck, StepError>> {
    let lo = parse(lo_text).ok()?;
    let hi = parse(hi_text).ok()?;
    if !lo.names_x() && !hi.names_x() {
        return None;
    }
    let integrand = parse(body).ok()?;
    if !entire_everywhere(&integrand) {
        return None;
    }
    let candidate = antiderivative_candidate(&integrand)?;
    if !entire_everywhere(&candidate) {
        return None;
    }
    match derivative_claim_exprs(&candidate, &integrand) {
        Ok(DerivativeCheck::Right { .. }) => {}
        _ => return None,
    }
    let claimed_expr = parse(claimed).ok()?;
    let value = Expr::Sub(
        Box::new(subst_x(&candidate, &hi)),
        Box::new(subst_x(&candidate, &lo)),
    );
    match check_function_expressions(&value, &claimed_expr) {
        Ok(Step::Right) => Some(Ok(IntegralCheck::Definite)),
        Ok(Step::Wrong { .. }) => Some(Ok(IntegralCheck::Wrong {
            evidence: IntegralEvidence::MethodSymbolic {
                expected: crate::insight::render_expr(&value),
                claimed: claimed.trim().to_string(),
            },
        })),
        _ => {
            if calc_exprs_equal(&value, &claimed_expr) {
                Some(Ok(IntegralCheck::Definite))
            } else if entire_everywhere(&value)
                && entire_everywhere(&claimed_expr)
                && differs_at_a_point(&value, &claimed_expr)
            {
                // One exact point where both sides are defined and
                // differ proves the claim false; equality above always
                // needs the symbolic lanes.
                Some(Ok(IntegralCheck::Wrong {
                    evidence: IntegralEvidence::MethodSymbolic {
                        expected: crate::insight::render_expr(&value),
                        claimed: claimed.trim().to_string(),
                    },
                }))
            } else {
                None
            }
        }
    }
}

fn check_definite(
    body: &str,
    lo: &str,
    hi: &str,
    claimed: &str,
) -> Result<IntegralCheck, StepError> {
    if let Some(judged) = symbolic_bound_definite(body, lo, hi, claimed) {
        return judged;
    }
    match definite_rational(body, lo, hi, claimed) {
        Ok(value) => Ok(value),
        Err(StepError::UnsupportedIntegral | StepError::IntegralForm) => {
            match super::definite::definite_claim("1", body, lo, hi, claimed) {
                Some(judged) => Ok(judged),
                None => match definite_expr_claim(body, lo, hi, claimed) {
                    Some(judged) => judged,
                    None => check_definite_candidate(body, lo, hi, claimed),
                },
            }
        }
        // A pole in the interval settles the claim when it is a true one.
        Err(other) => super::definite::definite_claim("1", body, lo, hi, claimed).ok_or(other),
    }
}

fn definite_rational(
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
    let input = &*plain_bounds(input);
    let input = &*in_x(input);
    let (left, right) = split_exact_equality(input).ok_or(StepError::IntegralForm)?;
    if let Some((body, lo, hi)) = area_left(left) {
        return check_area(&body, &lo, &hi, right).or_else(|error| match error {
            StepError::UnsupportedIntegral | StepError::IntegralForm => {
                super::definite::area_claim(&body, &lo, &hi, right).ok_or(error)
            }
            _ => Err(error),
        });
    }
    if let Some((factor, lo, hi, body)) = average_left(left) {
        return check_average(&factor, &body, &lo, &hi, right);
    }
    if let Some((lo, hi, body)) = definite_left(left) {
        return match check_definite(body, lo, hi, right) {
            Ok(IntegralCheck::Wrong {
                evidence:
                    IntegralEvidence::ValueConst { ref actual, .. },
            }) if super::definite::rounds_to(actual, right) => Err(StepError::Rounded),
            Ok(IntegralCheck::Wrong { evidence: IntegralEvidence::Value { actual, .. } })
                if super::definite::rounds_to(&format!("{}/{}", actual.numer(), actual.denom()), right) =>
            {
                Err(StepError::Rounded)
            }
            judged => judged,
        };
    }
    if attached_bounds_malformed(left) {
        return Err(StepError::IntegralForm);
    }
    if let Some(body) = antiderivative_left(left) {
        return check_antiderivative(body, right);
    }
    Err(StepError::IntegralForm)
}
