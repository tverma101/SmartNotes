use super::*;

/// One written endpoint. An improper integral is the only place a bound may
/// be infinite; an irrational finite bound has no exact representation here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bound {
    Finite(Rational),
    NegativeInfinity,
    PositiveInfinity,
}

impl Bound {
    fn is_infinite(self) -> bool {
        matches!(self, Bound::NegativeInfinity | Bound::PositiveInfinity)
    }
}

/// The body before a trailing `dx` (or `dt` and its kin), with the
/// differential letter.
fn strip_dx(side: &str) -> Option<(&str, char)> {
    let body = side.trim();
    if let Some(body) = body.strip_suffix("dx") {
        let body = body.trim_end();
        return (!body.is_empty()).then_some((body, 'x'));
    }
    let var = body.chars().next_back()?;
    if !var.is_ascii_alphabetic() || var == 'd' {
        return None;
    }
    let rest = &body[..body.len() - var.len_utf8()];
    let body = rest.strip_suffix('d')?.trim_end();
    (!body.is_empty()).then_some((body, var))
}

/// A definite integral written `int_a^b f dx` or `∫_a^b f dx`. This is the
/// same syntax the proper lane reads; only the bounds decide the lane.
/// The body comes back in `x`, ready for the parsers here.
fn definite_left(side: &str) -> Option<(&str, &str, String)> {
    let rest = side
        .trim_start()
        .strip_prefix("int_")
        .or_else(|| side.trim_start().strip_prefix("∫_"))?;
    let (bounds, body) = rest.split_once(char::is_whitespace)?;
    let (lo, hi) = bounds.split_once('^')?;
    let (body, var) = strip_dx(body)?;
    let body = if var == 'x' {
        body.to_string()
    } else {
        substitute_var(body, var, "x")
    };
    Some((lo.trim(), hi.trim(), body))
}

/// Splits an improper claim at its written equality, or at a trailing
/// `converges`/`diverges` word. The trailing form is how series claims are
/// written too; it never supplies a guessed value.
fn split_claim(input: &str) -> Option<(&str, &str)> {
    if let Some((left, right)) = split_exact_equality(input) {
        return Some((left, right));
    }
    let text = input.trim();
    for word in ["converges", "convergent", "diverges", "divergent"] {
        if let Some(left) = text.strip_suffix(word) {
            let left = left.trim_end();
            if strip_dx(left).is_some() {
                return Some((left, word));
            }
        }
    }
    None
}

fn looks_infinite(text: &str) -> bool {
    let word = text
        .trim()
        .to_ascii_lowercase()
        .replace('∞', "inf")
        .replace('−', "-");
    word.contains("inf") || word == "oo" || word == "+oo" || word == "-oo"
}

fn parse_bound(text: &str) -> Result<Bound, StepError> {
    let word = text
        .trim()
        .to_ascii_lowercase()
        .replace('∞', "inf")
        .replace('−', "-");
    match word.as_str() {
        "inf" | "+inf" | "infinity" | "+infinity" | "oo" | "+oo" => Ok(Bound::PositiveInfinity),
        "-inf" | "-infinity" | "-oo" => Ok(Bound::NegativeInfinity),
        _ => {
            let expression = parse(text).map_err(|_| StepError::ImproperForm)?;
            if expression.names_x() {
                return Err(StepError::ImproperForm);
            }
            expression
                .constant()
                .map(Bound::Finite)
                .ok_or(StepError::UnsupportedImproper)
        }
    }
}

fn parse_claim(text: &str) -> Result<ImproperClaim, StepError> {
    let word = text.trim().to_ascii_lowercase();
    // A signed infinity written as the value (`= inf`, `= ∞`) claims the
    // direction of divergence, judged against the primitive's dominant
    // term in `improper_claim`, never as a finite number.
    let infinity: String = word
        .chars()
        .map(|c| match c {
            '∞' => "inf".to_string(),
            '−' => "-".to_string(),
            other => other.to_string(),
        })
        .collect();
    match infinity.as_str().replace(' ', "") {
        text if matches!(text.as_str(), "inf" | "+inf" | "infinity" | "+infinity") => {
            return Ok(ImproperClaim::PositiveInfinity);
        }
        text if matches!(text.as_str(), "-inf" | "-infinity") => {
            return Ok(ImproperClaim::NegativeInfinity);
        }
        _ => {}
    }
    if matches!(word.as_str(), "diverges" | "divergent") {
        return Ok(ImproperClaim::Diverges);
    }
    if matches!(word.as_str(), "converges" | "convergent") {
        return Ok(ImproperClaim::Converges);
    }
    let expression = parse(text).map_err(|_| StepError::ImproperForm)?;
    if expression.names_x() {
        return Err(StepError::ImproperForm);
    }
    expression
        .constant()
        .map(ImproperClaim::Value)
        .ok_or(StepError::UnsupportedImproper)
}

/// A rational integrand with every written exclusion preserved.
fn rational_integrand(text: &str) -> Result<RationalFunction, StepError> {
    let expression = parse(text).map_err(|_| StepError::ImproperForm)?;
    if expression.has_special() {
        return Err(StepError::UnsupportedImproper);
    }
    RationalFunction::from_expr(&expression).map_err(|error| match error {
        CanonError::NotPolynomial => StepError::UnsupportedImproper,
        other => StepError::Canon(other),
    })
}

/// A monomial denominator. Only `x = 0` can be a pole; any other written
/// exclusion would need a split this bounded lane does not claim.
struct Monomial {
    degree: usize,
    divisor: Rational,
    pole: bool,
}

fn monomial(function: &RationalFunction) -> Result<Monomial, StepError> {
    let degree = function.denominator.degree().unwrap_or(0);
    let divisor = function.denominator.coeff(degree);
    if divisor.is_zero() {
        return Err(StepError::Undefined);
    }
    for power in 0..degree {
        if !function.denominator.coeff(power).is_zero() {
            return Err(StepError::UnsupportedImproper);
        }
    }
    let mut pole = degree > 0;
    for exclusion in &function.exclusions {
        if exclusion.degree().unwrap_or(0) == 0 {
            continue;
        }
        if *exclusion == Polynomial::variable() {
            pole = true;
        } else {
            return Err(StepError::UnsupportedImproper);
        }
    }
    Ok(Monomial {
        degree,
        divisor,
        pole,
    })
}

/// One term of a primitive: `coefficient * x^power`. A `1/x` term is kept
/// separately because its primitive is a logarithm, which is never replaced
/// by a decimal.
struct Primitive {
    terms: Vec<(i32, Rational)>,
    log: Option<Rational>,
}

fn primitive(function: &RationalFunction, monomial: &Monomial) -> Result<Primitive, StepError> {
    let mut terms = Vec::new();
    let mut log = None;
    for power in 0..=function.numerator.degree().unwrap_or(0) {
        let coefficient = function.numerator.coeff(power);
        if coefficient.is_zero() {
            continue;
        }
        let coefficient = coefficient
            .over(monomial.divisor)
            .ok_or(StepError::Overflow)?;
        let exponent = i32::try_from(power).map_err(|_| StepError::UnsupportedImproper)?
            - i32::try_from(monomial.degree).map_err(|_| StepError::UnsupportedImproper)?;
        if exponent == -1 {
            if log.is_some() {
                return Err(StepError::UnsupportedImproper);
            }
            log = Some(coefficient);
            continue;
        }
        let promoted = exponent.checked_add(1).ok_or(StepError::Overflow)?;
        let primitive = coefficient
            .over(Rational::from_int(i128::from(promoted)))
            .ok_or(StepError::Overflow)?;
        terms.push((promoted, primitive));
    }
    Ok(Primitive { terms, log })
}

/// The exact one-sided limit of one primitive power at one endpoint. `None`
/// means the limit is infinite; `Err` means this tree cannot name it.
fn power_limit(power: i32, at: Bound) -> Result<Option<Rational>, StepError> {
    match at {
        Bound::Finite(value) => {
            if value.is_zero() {
                return Ok(match power.cmp(&0) {
                    Ordering::Greater => Some(Rational::ZERO),
                    Ordering::Equal => Some(Rational::ONE),
                    Ordering::Less => None,
                });
            }
            value.pow(power).map(Some).ok_or(StepError::Overflow)
        }
        Bound::NegativeInfinity | Bound::PositiveInfinity => Ok(match power.cmp(&0) {
            Ordering::Less => Some(Rational::ZERO),
            Ordering::Equal => Some(Rational::ONE),
            Ordering::Greater => None,
        }),
    }
}

fn primitive_limit(primitive: &Primitive, at: Bound) -> Result<Option<Rational>, StepError> {
    let mut total = Rational::ZERO;
    let mut infinite = false;
    let mut unsupported = false;
    for (power, coefficient) in &primitive.terms {
        match power_limit(*power, at) {
            Ok(Some(value)) => {
                let term = coefficient.times(value).ok_or(StepError::Overflow)?;
                total = total.plus(term).ok_or(StepError::Overflow)?;
            }
            Ok(None) => infinite = true,
            Err(_) => unsupported = true,
        }
    }
    if primitive
        .log
        .is_some_and(|coefficient| !coefficient.is_zero())
    {
        match at {
            Bound::Finite(value) if !value.is_zero() => unsupported = true,
            _ => infinite = true,
        }
    }
    if infinite {
        Ok(None)
    } else if unsupported {
        Err(StepError::UnsupportedImproper)
    } else {
        Ok(Some(total))
    }
}

fn compare_bounds(a: Bound, b: Bound) -> Result<Ordering, StepError> {
    match (a, b) {
        (Bound::NegativeInfinity, Bound::NegativeInfinity)
        | (Bound::PositiveInfinity, Bound::PositiveInfinity) => Ok(Ordering::Equal),
        (Bound::NegativeInfinity, _) | (_, Bound::PositiveInfinity) => Ok(Ordering::Less),
        (Bound::PositiveInfinity, _) | (_, Bound::NegativeInfinity) => Ok(Ordering::Greater),
        (Bound::Finite(a), Bound::Finite(b)) => compare(a, b),
    }
}

fn contains_zero(lo: Bound, hi: Bound) -> Result<bool, StepError> {
    let zero = Bound::Finite(Rational::ZERO);
    Ok(compare_bounds(lo, zero)? != Ordering::Greater
        && compare_bounds(zero, hi)? != Ordering::Greater)
}

fn strictly_contains_zero(lo: Bound, hi: Bound) -> Result<bool, StepError> {
    let zero = Bound::Finite(Rational::ZERO);
    Ok(compare_bounds(lo, zero)? == Ordering::Less && compare_bounds(zero, hi)? == Ordering::Less)
}

fn coefficient_sign(value: Rational) -> i32 {
    match value.numer().cmp(&0) {
        Ordering::Less => -1,
        Ordering::Greater => 1,
        Ordering::Equal => 0,
    }
}

/// The sign of a primitive's infinite limit at one endpoint, when one
/// exists. The dominant term decides exactly: the most singular power
/// at a finite zero, the highest power at infinity, and a logarithm
/// below every power but above every finite term. `None` inside means
/// the limit there is finite. Approaching zero from below flips an odd
/// power, as does running to negative infinity.
fn end_infinite_sign(
    primitive: &Primitive,
    at: Bound,
    from_below: bool,
) -> Option<Option<i32>> {
    fn consider(best: &mut Option<(i32, i32)>, rank: i32, value: i32) {
        if best.is_none_or(|(held, _)| rank > held) {
            *best = Some((rank, value));
        }
    }
    let mut best: Option<(i32, i32)> = None;
    for (power, coefficient) in &primitive.terms {
        let sign = coefficient_sign(*coefficient);
        if sign == 0 {
            continue;
        }
        match at {
            Bound::Finite(value) if value.is_zero() => {
                if *power < 0 {
                    let side = if from_below && power % 2 != 0 { -1 } else { 1 };
                    consider(&mut best, -power, sign * side);
                }
            }
            Bound::Finite(_) => {}
            Bound::PositiveInfinity => {
                if *power > 0 {
                    consider(&mut best, *power, sign);
                }
            }
            Bound::NegativeInfinity => {
                if *power > 0 {
                    let side = if power % 2 != 0 { -1 } else { 1 };
                    consider(&mut best, *power, sign * side);
                }
            }
        }
    }
    if let Some(coefficient) = primitive.log {
        let sign = coefficient_sign(coefficient);
        if sign != 0 {
            match at {
                Bound::Finite(value) if value.is_zero() => consider(&mut best, 0, -sign),
                Bound::Finite(_) => {}
                _ => consider(&mut best, 0, sign),
            }
        }
    }
    Some(best.map(|(_, value)| value))
}

/// The direction a divergent segment runs off to: the infinite end's
/// sign, negated when the divergence is at the low end. Both ends
/// infinite would need a comparison this lane does not make, so the
/// direction stays undecided there.
fn segment_divergence_sign(primitive: &Primitive, lo: Bound, hi: Bound) -> Option<i32> {
    match (
        end_infinite_sign(primitive, lo, false)?,
        end_infinite_sign(primitive, hi, true)?,
    ) {
        (None, Some(high)) => Some(high),
        (Some(low), None) => Some(-low),
        _ => None,
    }
}

fn segment_value(
    primitive: &Primitive,
    lo: Bound,
    hi: Bound,
) -> Result<Option<Rational>, StepError> {
    let low = primitive_limit(primitive, lo);
    let high = primitive_limit(primitive, hi);
    if matches!(low, Ok(None)) || matches!(high, Ok(None)) {
        return Ok(None);
    }
    let low = low?;
    let high = high?;
    let low = low.ok_or(StepError::UnsupportedImproper)?;
    let high = high.ok_or(StepError::UnsupportedImproper)?;
    high.minus(low).map(Some).ok_or(StepError::Overflow)
}

fn evaluate(
    function: &RationalFunction,
    lo: Bound,
    hi: Bound,
) -> Result<(ImproperVerdict, Option<i32>), StepError> {
    let monomial = monomial(function)?;
    let (low, high, sign) = match compare_bounds(lo, hi)? {
        Ordering::Greater => (hi, lo, Rational::from_int(-1)),
        _ => (lo, hi, Rational::ONE),
    };
    if low == high {
        if monomial.pole && contains_zero(low, high)? {
            // A zero-width integral at a pole would erase the singularity.
            return Err(StepError::UnsupportedImproper);
        }
        return Err(StepError::NotImproper);
    }
    let has_infinite = low.is_infinite() || high.is_infinite();
    let pole_inside = monomial.pole && contains_zero(low, high)?;
    if !has_infinite && !pole_inside {
        return Err(StepError::NotImproper);
    }
    let primitive = primitive(function, &monomial)?;
    let mut cuts = vec![low];
    if monomial.pole && strictly_contains_zero(low, high)? {
        cuts.push(Bound::Finite(Rational::ZERO));
    }
    cuts.push(high);
    let mut total = Rational::ZERO;
    for pair in cuts.windows(2) {
        match segment_value(&primitive, pair[0], pair[1])? {
            Some(value) => total = total.plus(value).ok_or(StepError::Overflow)?,
            // One divergent piece makes the whole improper integral divergent.
            // Two divergent pieces are never cancelled into a principal value.
            None => {
                let flip = if sign.numer() < 0 { -1 } else { 1 };
                let direction = segment_divergence_sign(&primitive, pair[0], pair[1])
                    .map(|value| value * flip);
                return Ok((ImproperVerdict::Diverges, direction));
            }
        }
    }
    total = total.times(sign).ok_or(StepError::Overflow)?;
    Ok((ImproperVerdict::Converges { value: total }, None))
}

/// `coeff * e^(rate * x)` with the exponential's intercept zero, so the
/// coefficient stays rational.
fn exponential_form(expr: &Expr) -> Option<(Rational, Rational)> {
    match expr {
        Expr::Number(c) => Some((*c, Rational::ZERO)),
        Expr::Neg(a) => {
            let (coeff, rate) = exponential_form(a)?;
            Some((coeff.negated()?, rate))
        }
        Expr::Exp(base, arg) if matches!(base.as_ref(), Expr::E) => {
            let (rate, intercept) = super::integrals::affine_rational(arg)?;
            intercept.is_zero().then_some((Rational::ONE, rate))
        }
        Expr::Mul(a, b) => {
            let (ca, ka) = exponential_form(a)?;
            let (cb, kb) = exponential_form(b)?;
            let rate = if ka == kb {
                ka
            } else if ka.is_zero() {
                kb
            } else if kb.is_zero() {
                ka
            } else {
                return None;
            };
            Some((ca.times(cb)?, rate))
        }
        Expr::Div(a, b) => {
            let (ca, ka) = exponential_form(a)?;
            let (cb, kb) = exponential_form(b)?;
            if ka != kb || cb.is_zero() {
                return None;
            }
            Some((ca.over(cb)?, ka))
        }
        _ => None,
    }
}

/// One primitive endpoint: an exact value, or an infinity with its sign.
enum End {
    Finite(Expr),
    Infinite(bool),
}

fn exp_end(coeff: Rational, rate: Rational, at: Bound) -> Result<End, StepError> {
    if coeff.is_zero() {
        return Ok(End::Finite(Expr::Number(Rational::ZERO)));
    }
    if rate.is_zero() {
        // A constant integrand: its primitive is `coeff * x`.
        return Ok(match at {
            Bound::Finite(value) => End::Finite(Expr::Mul(
                Box::new(Expr::Number(coeff)),
                Box::new(Expr::Number(value)),
            )),
            Bound::PositiveInfinity => End::Infinite(coeff.numer() > 0),
            Bound::NegativeInfinity => End::Infinite(coeff.numer() < 0),
        });
    }
    let positive = (coeff.numer() < 0) == (rate.numer() < 0);
    match at {
        Bound::Finite(value) => {
            let scaled = rate.times(value).ok_or(StepError::Overflow)?;
            if scaled.is_zero() {
                return Ok(End::Finite(Expr::Number(
                    coeff.over(rate).ok_or(StepError::Overflow)?,
                )));
            }
            Ok(End::Finite(Expr::Div(
                Box::new(Expr::Mul(
                    Box::new(Expr::Number(coeff)),
                    Box::new(Expr::Exp(Box::new(Expr::E), Box::new(Expr::Number(scaled)))),
                )),
                Box::new(Expr::Number(rate)),
            )))
        }
        Bound::PositiveInfinity => Ok(if rate.numer() < 0 {
            End::Finite(Expr::Number(Rational::ZERO))
        } else {
            End::Infinite(positive)
        }),
        Bound::NegativeInfinity => Ok(if rate.numer() > 0 {
            End::Finite(Expr::Number(Rational::ZERO))
        } else {
            End::Infinite(positive)
        }),
    }
}

/// The verdict for a `coeff * x^power` or `coeff * e^(rate * x)` body,
/// each endpoint read by its own one-sided limit. An interior
/// singularity, an indeterminate end pair and a non-rational value
/// stay unsupported rather than guessed.
fn elementary_verdict(body: &str, lo: Bound, hi: Bound) -> Result<ImproperVerdict, StepError> {
    let expr = parse(body).map_err(|_| StepError::ImproperForm)?;
    // Only a plain exponential is read here: fractional endpoint
    // powers stay grey, as the proper lane refuses them too.
    let Some((coeff, rate)) = exponential_form(&expr) else {
        return Err(StepError::ImproperForm);
    };
    let (low, high, reversed) = match compare_bounds(lo, hi)? {
        Ordering::Greater => (hi, lo, true),
        _ => (lo, hi, false),
    };
    if low == high {
        return Err(StepError::NotImproper);
    }
    if !low.is_infinite() && !high.is_infinite() {
        return Err(StepError::NotImproper);
    }
    match (exp_end(coeff, rate, low)?, exp_end(coeff, rate, high)?) {
        (End::Finite(low_value), End::Finite(high_value)) => {
            let diff = if reversed {
                Expr::Sub(Box::new(low_value), Box::new(high_value))
            } else {
                Expr::Sub(Box::new(high_value), Box::new(low_value))
            };
            match const_value(&diff).and_then(|value| value.as_rational()) {
                Some(value) => Ok(ImproperVerdict::Converges { value }),
                None => Err(StepError::UnsupportedImproper),
            }
        }
        (End::Infinite(_), End::Finite(_)) | (End::Finite(_), End::Infinite(_)) => {
            Ok(ImproperVerdict::Diverges)
        }
        (End::Infinite(low_sign), End::Infinite(high_sign)) => {
            if low_sign != high_sign {
                Ok(ImproperVerdict::Diverges)
            } else {
                Err(StepError::UnsupportedImproper)
            }
        }
    }
}

fn claim_holds(actual: ImproperVerdict, claimed: ImproperClaim) -> bool {
    match claimed {
        ImproperClaim::Value(value) => {
            matches!(actual, ImproperVerdict::Converges { value: actual } if actual == value)
        }
        ImproperClaim::Converges => matches!(actual, ImproperVerdict::Converges { .. }),
        ImproperClaim::Diverges
        | ImproperClaim::PositiveInfinity
        | ImproperClaim::NegativeInfinity => {
            matches!(actual, ImproperVerdict::Diverges)
        }
    }
}

/// Whether a line belongs to the improper-integral lane. Malformed notation
/// with an infinite bound still counts so it is refused here rather than
/// judged as a proper integral. A finite interval without a pole is proper and
/// is left to the integration lane.
pub fn is_improper_claim(input: &str) -> bool {
    let Some((left, _)) = split_claim(input) else {
        return false;
    };
    let Some((lo, hi, body)) = definite_left(left) else {
        return false;
    };
    if looks_infinite(lo) || looks_infinite(hi) {
        return true;
    }
    let (Ok(lo), Ok(hi)) = (parse_bound(lo), parse_bound(hi)) else {
        return false;
    };
    let (Bound::Finite(lo), Bound::Finite(hi)) = (lo, hi) else {
        return false;
    };
    let (low, high) = if compare(lo, hi).is_ok_and(|order| order == Ordering::Greater) {
        (hi, lo)
    } else {
        (lo, hi)
    };
    match rational_integrand(&body) {
        Ok(function) => {
            let Ok(monomial) = monomial(&function) else {
                return false;
            };
            monomial.pole
                && contains_zero(Bound::Finite(low), Bound::Finite(high)).unwrap_or(false)
        }
        // Off the rational path nothing here is a pole of a
        // rational function; fractional endpoint powers belong to
        // the proper lane, which refuses or settles them itself.
        Err(_) => false,
    }
}

/// Renders an expression back to fully parenthesised text the parser reads
/// as the same tree, for the shapes a candidate antiderivative takes.
/// `None` on any shape outside the whitelist.
fn render_expr(expr: &Expr) -> Option<String> {
    fn number(value: Rational) -> String {
        if value.denom() == 1 {
            value.numer().to_string()
        } else {
            format!("({}/{})", value.numer(), value.denom())
        }
    }
    Some(match expr {
        Expr::Number(value) => number(*value),
        Expr::X => "x".to_string(),
        Expr::E => "e".to_string(),
        Expr::Pi => "pi".to_string(),
        Expr::Neg(a) => format!("(-{})", render_expr(a)?),
        Expr::Add(a, b) => format!("({}+{})", render_expr(a)?, render_expr(b)?),
        Expr::Sub(a, b) => format!("({}-{})", render_expr(a)?, render_expr(b)?),
        Expr::Mul(a, b) => format!("({}*{})", render_expr(a)?, render_expr(b)?),
        Expr::Div(a, b) => format!("({}/{})", render_expr(a)?, render_expr(b)?),
        Expr::Pow(base, by) => format!("({})^({})", render_expr(base)?, by),
        Expr::Exp(base, by) => format!("({})^({})", render_expr(base)?, render_expr(by)?),
        Expr::Sqrt(a) => format!("sqrt({})", render_expr(a)?),
        Expr::Abs(a) => format!("abs({})", render_expr(a)?),
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            format!("ln({})", render_expr(arg)?)
        }
        Expr::Sin(a) => format!("sin({})", render_expr(a)?),
        Expr::Cos(a) => format!("cos({})", render_expr(a)?),
        Expr::Tan(a) => format!("tan({})", render_expr(a)?),
        Expr::Asin(a) => format!("asin({})", render_expr(a)?),
        Expr::Acos(a) => format!("acos({})", render_expr(a)?),
        Expr::Atan(a) => format!("atan({})", render_expr(a)?),
        _ => return None,
    })
}

/// The exact rational limit of the rendered candidate at one end, through
/// the limit lane. Infinite ends are limits at infinity; a finite end of an
/// everywhere-defined candidate is its value. `None` refuses: an
/// oscillation, an irrational limit, or anything the limit lane leaves grey.
fn candidate_end_value(candidate: &Expr, at: Bound) -> Option<Option<Rational>> {
    let text = render_expr(candidate)?;
    let point = match at {
        Bound::PositiveInfinity => "inf".to_string(),
        Bound::NegativeInfinity => "-inf".to_string(),
        Bound::Finite(value) => {
            if value.denom() == 1 {
                value.numer().to_string()
            } else {
                format!("({}/{})", value.numer(), value.denom())
            }
        }
    };
    let claim = format!("lim_{{x->{point}}} {text} = 0");
    let actual = limit_claim(&claim).ok()?.actual;
    Some(match actual {
        LimitValue::Finite(value) => Some(value),
        LimitValue::PositiveInfinity | LimitValue::NegativeInfinity => None,
        _ => return None,
    })
}

/// An improper integral with a non-rational integrand (`e^-x` and kin):
/// the candidate antiderivative is proved by exact differentiation, both
/// sides must be defined at every finite point, and each end is measured
/// by its exact limit. One infinite end only; an oscillation at infinity
/// or an irrational value stays grey.
fn transcendental_evaluate(body: &str, lo: Bound, hi: Bound) -> Option<ImproperVerdict> {
    let infinite = [lo, hi]
        .iter()
        .filter(|bound| bound.is_infinite())
        .count();
    if infinite != 1 {
        return None;
    }
    let integrand = parse(body).ok()?;
    if !entire_everywhere(&integrand) {
        return None;
    }
    let candidate = antiderivative_candidate(&integrand)?;
    // The candidate search may miss a constant factor (`e^-x` for
    // `e^-x`'s own integral). The derivative evidence at one exact point
    // names the missing scale; the scaled candidate is then proved by
    // differentiation again, so a wrong guess only ever stays grey.
    let mut tries = vec![candidate.clone()];
    if let Ok(DerivativeCheck::Wrong {
        evidence: DerivativeEvidence::Value { actual, claimed, .. },
    }) = derivative_claim_exprs(&candidate, &integrand)
    {
        if let Some(scale) = claimed.over(actual) {
            if scale != Rational::ONE {
                tries.push(Expr::Mul(
                    Box::new(candidate),
                    Box::new(Expr::Number(scale)),
                ));
            }
        }
    }
    let candidate = tries.into_iter().find(|candidate| {
        entire_everywhere(candidate)
            && matches!(
                derivative_claim_exprs(candidate, &integrand),
                Ok(DerivativeCheck::Right { .. })
            )
    })?;
    let (low, high, sign) = match compare_bounds(lo, hi).ok()? {
        Ordering::Greater => (hi, lo, Rational::from_int(-1)),
        _ => (lo, hi, Rational::ONE),
    };
    if low == high {
        return None;
    }
    let at_low = candidate_end_value(&candidate, low)?;
    let at_high = candidate_end_value(&candidate, high)?;
    let (Some(at_low), Some(at_high)) = (at_low, at_high) else {
        return Some(ImproperVerdict::Diverges);
    };
    let value = at_high.minus(at_low)?.times(sign)?;
    Some(ImproperVerdict::Converges { value })
}

/// Checks one improper-integral claim exactly. The interval is split at every
/// endpoint that can make a primitive unbounded, and each piece is measured by
/// its own one-sided limit. A proper integral is refused with `NotImproper`,
/// never silently judged here.
pub fn improper_claim(input: &str) -> Result<ImproperCheck, StepError> {
    let (left, right) = split_claim(input).ok_or(StepError::ImproperForm)?;
    let (lo, hi, body) = definite_left(left).ok_or(StepError::ImproperForm)?;
    let claimed = parse_claim(right)?;
    let lo = parse_bound(lo)?;
    let hi = parse_bound(hi)?;
    let (actual, direction) = match rational_integrand(&body) {
        Ok(function) => evaluate(&function, lo, hi)?,
        // A plain exponential is read by its own endpoint limits, and
        // anything else by the limits of its proved antiderivative.
        Err(_) => (
            elementary_verdict(&body, lo, hi)
                .ok()
                .or_else(|| transcendental_evaluate(&body, lo, hi))
                .ok_or(StepError::UnsupportedImproper)?,
            None,
        ),
    };
    // A signed infinity claim needs the direction itself: a proved
    // opposite direction is wrong, and an unproved direction (a
    // transcendental primitive, or divergence at both ends) stays grey
    // rather than borrowing the unsigned divergence verdict.
    if matches!(claimed, ImproperClaim::PositiveInfinity | ImproperClaim::NegativeInfinity) {
        let want = if claimed == ImproperClaim::PositiveInfinity {
            1
        } else {
            -1
        };
        return match (actual, direction) {
            (ImproperVerdict::Diverges, Some(found)) if found == want => {
                Ok(ImproperCheck::Right(actual))
            }
            (ImproperVerdict::Diverges, Some(_)) | (ImproperVerdict::Converges { .. }, _) => {
                Ok(ImproperCheck::Wrong {
                    evidence: ImproperEvidence::Verdict { actual, claimed },
                })
            }
            _ => Err(StepError::UnsupportedImproper),
        };
    }
    if claim_holds(actual, claimed) {
        Ok(ImproperCheck::Right(actual))
    } else {
        Ok(ImproperCheck::Wrong {
            evidence: ImproperEvidence::Verdict { actual, claimed },
        })
    }
}
