use super::exp_log::Symbolic;
use super::mixed_trig::MixedCanon;
use super::*;

/// Whether a line starts with limit notation. Malformed limit lines still
/// count: they must be refused by the limit lane rather than fall through to
/// an algebra or numeric lane that could judge them differently.
pub fn is_limit(input: &str) -> bool {
    limit_rest(input).is_some()
}

pub(super) fn limit_rest(input: &str) -> Option<&str> {
    let text = input.trim_start();
    let rest = if let Some(rest) = text.strip_prefix("\\lim") {
        rest
    } else if text
        .get(..3)
        .is_some_and(|word| word.eq_ignore_ascii_case("lim"))
    {
        &text[3..]
    } else {
        return None;
    };
    match rest.chars().next() {
        None => Some(rest),
        Some(c) if c.is_whitespace() || c == '_' || c == '{' => Some(rest),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LimitPoint {
    Finite(Rational),
    PositiveInfinity,
    NegativeInfinity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LimitSide {
    Both,
    Left,
    Right,
}

/// Checks one written limit against the exact value. Two values in different
/// forms are only called different when that is proved.
pub fn limit_claim(input: &str) -> Result<LimitClaim, StepError> {
    let claim = read_limit_claim(input)?;
    if claim.holds() {
        return Ok(claim);
    }
    let constant = |value| match value {
        LimitValue::Finite(value) => Some(ExactConst::rational(value)),
        LimitValue::Constant(value) => Some(value),
        _ => None,
    };
    match (constant(claim.actual), constant(claim.claimed)) {
        (Some(actual), Some(claimed)) if !actual.proved_ne(&claimed) => Err(StepError::UnsupportedLimit),
        // The value rounded is not equal to it, but it is no mistake either.
        (Some(actual), Some(_))
            if split_exact_equality(input)
                .is_some_and(|(_, written)| super::definite::rounds_to(&actual.text(), written)) =>
        {
            Err(StepError::Rounded)
        }
        _ => Ok(claim),
    }
}

/// Checks one written limit claim exactly. The supported forms are deliberate:
/// a leading `lim_{x->a}` (or `lim x->a`) with an exact rational or signed
/// infinite approach point, an optional one-sided suffix, and one expression
/// compared with an exact rational, signed infinity or DNE. Rational bodies
/// are decided by the rational-function machinery. A finite-point body built
/// from rational expressions and one square root of a linear polynomial is
/// decided by exact rationalization in `Q[x][sqrt(L)]`. A finite-point
/// quotient of forms the derivative lane differentiates exactly is decided
/// by at most three exact L'Hôpital steps, each with its preconditions
/// proved. The one admitted special limit is `lim_{x->0} sin(x)/x = 1` in
/// radians; every other unsupported form is refused rather than approximated.
fn read_limit_claim(input: &str) -> Result<LimitClaim, StepError> {
    let rest = limit_rest(input).ok_or(StepError::LimitForm)?;
    let mut rest = rest.trim_start();
    if let Some(after) = rest.strip_prefix('_') {
        rest = after.trim_start();
    }
    let (target, tail) = if let Some(after) = rest.strip_prefix('{') {
        let end = after.find('}').ok_or(StepError::LimitForm)?;
        (&after[..end], &after[end + 1..])
    } else {
        let end = rest.find(char::is_whitespace).ok_or(StepError::LimitForm)?;
        (&rest[..end], &rest[end..])
    };
    let target_result = parse_limit_target(target);
    let claim = tail.trim();
    if calls_unknown(claim, target_result.as_ref().map_or('x', |(variable, ..)| *variable)) {
        return Err(StepError::UnsupportedLimit);
    }
    if claim.is_empty() {
        return Err(StepError::LimitForm);
    }
    let (body, written) = split_exact_equality(claim).ok_or(StepError::LimitForm)?;
    // An approach point that is exact but not rational (`pi/2`, `e`)
    // takes the constant-point lane; a point that is not exact at
    // all keeps the historical refusal.
    let (variable, point, side) = match target_result {
        Ok(parts) => parts,
        Err(StepError::LimitPoint) => {
            if let Some(result) = symbolic_parameter_limit(target, body, written) {
                return result;
            }
            return constant_point_limit_claim(target, body, written);
        }
        Err(error) => return Err(error),
    };
    if matches!(
        point,
        LimitPoint::PositiveInfinity | LimitPoint::NegativeInfinity
    ) && side != LimitSide::Both
    {
        return Err(StepError::LimitForm);
    }
    // A difference quotient is the one form whose answer may name a free
    // letter, under any approach letter. Every other form now reads
    // the approach letter through `parse_var`, so `n` or `t` limits
    // take the same lanes as `x` limits.
    if let Some(result) = difference_quotient_limit(body, written, variable, point) {
        return result;
    }
    if let Some(result) = point_difference_quotient_limit(body, written, variable, point, side) {
        return result;
    }
    // Past the difference quotients, `x` names the page's own variable: a
    // limit taken through another letter whose body still names `x` is
    // left grey rather than read with `x` as a constant.
    if variable != 'x' && parse(body).is_ok_and(|expr| expr.names_x()) {
        return Err(StepError::UnsupportedLimit);
    }
    if let Some(result) = parameter_limit(body, written, variable, point, side) {
        return result;
    }
    if let Some(result) = oscillation_limit(body, written, variable, point) {
        return result;
    }
    let claimed_result = parse_limit_value(written);
    let actual_result: Result<(LimitValue, Continuity), StepError> = (|| {
        if let Some(value) =
            special_limit(body, point).or_else(|| special_sin_over_var(body, variable, point))
        {
            return Ok((value, Continuity::NotContinuousAt(Rational::ZERO)));
        }
        let expression = parse_var(body, variable).map_err(|_| StepError::UnsupportedLimit)?;
        if !expression.has_special() {
            return match RationalFunction::from_expr(&expression) {
                Ok(function) => evaluate_limit(&function, point, side),
                Err(CanonError::NotPolynomial) => match widened_limit(&expression, point, side)
                    .or_else(|| exp_limit(&expression, point, side, 0))
                {
                    Some(pair) => Ok(pair),
                    None => Err(StepError::UnsupportedLimit),
                },
                Err(other) => Err(StepError::Canon(other)),
            };
        }
        if let LimitPoint::Finite(at) = point {
            if let Some(pair) = radical_limit(&expression, at, side) {
                return Ok(pair);
            }
            if let Some(pair) = lhopital_limit(&expression, at, side) {
                return Ok(pair);
            }
            if let Some(pair) = symbolic_lhopital_limit(&expression, at, side, 0) {
                return Ok(pair);
            }
            return match widened_finite_limit(&expression, at, side)
                .or_else(|| exp_limit(&expression, point, side, 0))
            {
                Some(pair) => Ok(pair),
                None => Err(StepError::UnsupportedLimit),
            };
        }
        match widened_limit(&expression, point, side)
            .or_else(|| exp_limit(&expression, point, side, 0))
        {
            Some(pair) => Ok(pair),
            None => Err(StepError::UnsupportedLimit),
        }
    })();
    if let (Ok(claimed), Ok((actual, continuity))) = (&claimed_result, &actual_result) {
        return Ok(LimitClaim {
            actual: *actual,
            claimed: *claimed,
            continuity: *continuity,
        });
    }
    // Plain continuity at a rational point decides the claims the
    // lanes above could not even read, and the poles they missed.
    if let LimitPoint::Finite(at) = point {
        if let Ok(expression) = parse_var(body, variable) {
            if let Some(claim) = continuity_limit_claim(
                &expression,
                &Expr::Number(at),
                side,
                written,
                variable,
                claimed_result.ok(),
                Some(at),
            ) {
                return Ok(claim);
            }
        }
    }
    if let Err(error) = claimed_result {
        if let Ok((actual, continuity)) = &actual_result {
            if let Some(claim) =
                interval_red_claim(*actual, *continuity, written, variable)
            {
                return Ok(claim);
            }
        }
        return Err(error);
    }
    match actual_result {
        Ok(_) => Err(StepError::UnsupportedLimit),
        Err(error) => Err(error),
    }
}

/// The variable letter, the point text, and the side of a written
/// approach target, before the point text is read as a value. A
/// bare trailing sign is read as a side only when what remains is
/// an exact constant, so `pi/2+` is one-sided but `inf+` is not.
fn limit_target_parts(target: &str) -> Option<(char, String, LimitSide)> {
    let target = target.trim();
    let (at, arrow) = target
        .find("\\rightarrow")
        .map(|at| (at, "\\rightarrow".len()))
        .or_else(|| target.find("\\to").map(|at| (at, "\\to".len())))
        .or_else(|| target.find("->").map(|at| (at, "->".len())))
        .or_else(|| target.find('→').map(|at| (at, '→'.len_utf8())))?;
    let variable = target[..at].trim();
    let mut name = variable.chars();
    let variable = name.next()?;
    if name.next().is_some() {
        return None;
    }
    let mut point_text = target[at + arrow..].trim();
    let mut side = LimitSide::Both;
    for (suffix, direction) in [
        ("^{+}", LimitSide::Right),
        ("^{-}", LimitSide::Left),
        ("^+", LimitSide::Right),
        ("^-", LimitSide::Left),
    ] {
        if let Some(base) = point_text.strip_suffix(suffix) {
            point_text = base.trim();
            side = direction;
            break;
        }
    }
    if side == LimitSide::Both {
        let exact_base = |base: &str| {
            parse(base.trim())
                .ok()
                .and_then(|expr| const_value(&expr).map(|_| ()))
                .is_some()
        };
        if let Some(base) = point_text.strip_suffix('+') {
            if exact_base(base) {
                point_text = base.trim();
                side = LimitSide::Right;
            }
        } else if let Some(base) = point_text.strip_suffix('-') {
            if exact_base(base) {
                point_text = base.trim();
                side = LimitSide::Left;
            }
        }
    }
    Some((variable, point_text.to_string(), side))
}

pub(crate) fn parse_limit_target(target: &str) -> Result<(char, LimitPoint, LimitSide), StepError> {
    let (variable, point_text, side) =
        limit_target_parts(target).ok_or(StepError::LimitForm)?;
    Ok((variable, parse_limit_point(&point_text)?, side))
}

/// A limit at an exact but irrational approach point (`pi/2`, `e`):
/// the value is the body's exact value there, but only when the
/// body evaluates exactly there. Evaluation success means every
/// denominator is nonzero, every logarithm argument positive and
/// every root argument nonnegative at the point, so each operation
/// is continuous there and the limit is the value. Anything that
/// does not evaluate stays grey.
fn constant_point_limit_claim(
    target: &str,
    body: &str,
    written: &str,
) -> Result<LimitClaim, StepError> {
    let (variable, point_text, side) =
        limit_target_parts(target).ok_or(StepError::LimitPoint)?;
    let point_expr = parse(point_text.trim()).map_err(|_| StepError::LimitPoint)?;
    const_value(&point_expr).ok_or(StepError::LimitPoint)?;
    let claimed_result = parse_limit_value(written);
    let expression = parse_var(body, variable).map_err(|_| StepError::UnsupportedLimit)?;
    if let (Ok(claimed), Some(value)) = (
        &claimed_result,
        const_value(&subst_x(&expression, &point_expr)),
    ) {
        return Ok(LimitClaim {
            actual: constant_limit_value(value),
            claimed: *claimed,
            continuity: Continuity::AtInfinity,
        });
    }
    // Plain continuity read through intervals reaches the values an
    // exact constant cannot name, at one-sided points included.
    if let Some(claim) = continuity_limit_claim(
        &expression,
        &point_expr,
        side,
        written,
        variable,
        claimed_result.ok(),
        None,
    ) {
        return Ok(claim);
    }
    if let Err(error) = claimed_result {
        if let Some(value) = const_value(&subst_x(&expression, &point_expr)) {
            let actual = constant_limit_value(value);
            if let Some(claim) =
                interval_red_claim(actual, Continuity::AtInfinity, written, variable)
            {
                return Ok(claim);
            }
        }
        return Err(error);
    }
    Err(StepError::UnsupportedLimit)
}

/// The `sin(t)/t` special limit under any approach letter, read on
/// the parsed body so no letter rewriting is needed.
fn special_sin_over_var(body: &str, variable: char, point: LimitPoint) -> Option<LimitValue> {
    if point != LimitPoint::Finite(Rational::ZERO) {
        return None;
    }
    let expression = parse_var(body, variable).ok()?;
    match &expression {
        Expr::Div(numerator, denominator)
            if matches!(denominator.as_ref(), Expr::X)
                && matches!(numerator.as_ref(), Expr::Sin(inner) if matches!(inner.as_ref(), Expr::X)) =>
        {
            Some(LimitValue::Finite(Rational::ONE))
        }
        _ => None,
    }
}

pub(super) fn parse_limit_point(text: &str) -> Result<LimitPoint, StepError> {
    let word = text
        .trim()
        .to_ascii_lowercase()
        .replace("\\infty", "inf")
        .replace('∞', "inf");
    match word.as_str() {
        "inf" | "+inf" | "infinity" | "+infinity" | "oo" | "+oo" => {
            Ok(LimitPoint::PositiveInfinity)
        }
        "-inf" | "-infinity" | "-oo" => Ok(LimitPoint::NegativeInfinity),
        _ => {
            let expression = parse(text).map_err(|_| StepError::LimitPoint)?;
            let value = expression.constant().ok_or(StepError::LimitPoint)?;
            Ok(LimitPoint::Finite(value))
        }
    }
}

pub(super) fn parse_limit_value(text: &str) -> Result<LimitValue, StepError> {
    let word = text
        .trim()
        .to_ascii_lowercase()
        .replace("\\infty", "inf")
        .replace('∞', "inf");
    match word.as_str() {
        "dne" | "does not exist" | "doesn't exist" | "doesnt exist" => Ok(LimitValue::DoesNotExist),
        "inf" | "+inf" | "infinity" | "+infinity" | "oo" | "+oo" => {
            Ok(LimitValue::PositiveInfinity)
        }
        "-inf" | "-infinity" | "-oo" => Ok(LimitValue::NegativeInfinity),
        _ => {
            let expression = parse(text).map_err(|_| StepError::LimitValue)?;
            if let Some(value) = expression.constant() {
                return Ok(LimitValue::Finite(value));
            }
            // An exact irrational constant (`e`, `pi/4`, `ln(2)`, a root)
            // as the claimed answer, in canonical atom form.
            if let Some(value) = ExactConst::from_expr(&expression) {
                return Ok(constant_limit_value(value));
            }
            Err(StepError::LimitValue)
        }
    }
}

/// One documented exact special limit. Its preconditions are exact: the
/// approach point is 0, the body is exactly `sin(x)/x` (or `sin x/x`), and the
/// angle is in radians, the checker's only angle unit. Anything else is
/// refused rather than inferred from a plot or a sample.
pub(super) fn special_limit(body: &str, point: LimitPoint) -> Option<LimitValue> {
    if point != LimitPoint::Finite(Rational::ZERO) {
        return None;
    }
    let compact: String = body
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>()
        .to_ascii_lowercase();
    matches!(compact.as_str(), "sin(x)/x" | "sinx/x").then_some(LimitValue::Finite(Rational::ONE))
}

pub(super) fn evaluate_limit(
    function: &RationalFunction,
    point: LimitPoint,
    side: LimitSide,
) -> Result<(LimitValue, Continuity), StepError> {
    match point {
        LimitPoint::PositiveInfinity => {
            Ok((limit_at_infinity(function, true)?, Continuity::AtInfinity))
        }
        LimitPoint::NegativeInfinity => {
            Ok((limit_at_infinity(function, false)?, Continuity::AtInfinity))
        }
        LimitPoint::Finite(at) => {
            let defined = function
                .denominator
                .evaluate(at)
                .is_some_and(|value| !value.is_zero())
                && function
                    .exclusions
                    .iter()
                    .all(|poly| poly.evaluate(at).is_some_and(|value| !value.is_zero()));
            let continuity = if defined {
                Continuity::ContinuousAt(at)
            } else {
                Continuity::NotContinuousAt(at)
            };
            let value = match side {
                LimitSide::Both => {
                    let left = one_sided_limit(function, at, false)?;
                    let right = one_sided_limit(function, at, true)?;
                    if left == right {
                        left
                    } else {
                        LimitValue::DoesNotExist
                    }
                }
                LimitSide::Left => one_sided_limit(function, at, false)?,
                LimitSide::Right => one_sided_limit(function, at, true)?,
            };
            Ok((value, continuity))
        }
    }
}

pub(super) fn limit_at_infinity(
    function: &RationalFunction,
    positive: bool,
) -> Result<LimitValue, StepError> {
    if function.denominator.is_zero() {
        return Err(StepError::Undefined);
    }
    if function.numerator.is_zero() {
        return Ok(LimitValue::Finite(Rational::ZERO));
    }
    let numerator = function.numerator.degree().unwrap_or(0);
    let denominator = function.denominator.degree().unwrap_or(0);
    if numerator < denominator {
        return Ok(LimitValue::Finite(Rational::ZERO));
    }
    let ratio = function
        .numerator
        .leading()
        .over(function.denominator.leading())
        .ok_or(StepError::Overflow)?;
    if numerator == denominator {
        return Ok(LimitValue::Finite(ratio));
    }
    let odd = (numerator - denominator) % 2 == 1;
    let sign = if ratio.numer() > 0 { 1 } else { -1 };
    let sign = if !positive && odd { -sign } else { sign };
    Ok(if sign > 0 {
        LimitValue::PositiveInfinity
    } else {
        LimitValue::NegativeInfinity
    })
}

pub(super) fn one_sided_limit(
    function: &RationalFunction,
    at: Rational,
    from_right: bool,
) -> Result<LimitValue, StepError> {
    if function.numerator.is_zero() {
        return Ok(LimitValue::Finite(Rational::ZERO));
    }
    let numerator_power = multiplicity(&function.numerator, at)?;
    let denominator_power = multiplicity(&function.denominator, at)?;
    let linear = linear_factor(at)?;
    if denominator_power <= numerator_power {
        // Cancel only the denominator's factors, so a leftover numerator
        // factor still evaluates to zero at the point.
        let numerator = divide_repeatedly(&function.numerator, &linear, denominator_power)?;
        let denominator = divide_repeatedly(&function.denominator, &linear, denominator_power)?;
        let value = numerator
            .evaluate(at)
            .ok_or(StepError::Overflow)?
            .over(denominator.evaluate(at).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Undefined)?;
        return Ok(LimitValue::Finite(value));
    }
    // Remove every written factor from each side. Both remaining values at
    // `a` are then nonzero, so the pole's sign and order are exact.
    let numerator = divide_repeatedly(&function.numerator, &linear, numerator_power)?;
    let denominator = divide_repeatedly(&function.denominator, &linear, denominator_power)?;
    let ratio = numerator
        .evaluate(at)
        .ok_or(StepError::Overflow)?
        .over(denominator.evaluate(at).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Undefined)?;
    let power = denominator_power - numerator_power;
    let positive = ratio.numer() > 0;
    if power % 2 == 0 {
        Ok(if positive {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        })
    } else if from_right == positive {
        Ok(LimitValue::PositiveInfinity)
    } else {
        Ok(LimitValue::NegativeInfinity)
    }
}

pub(super) fn linear_factor(at: Rational) -> Result<Polynomial, StepError> {
    Ok(Polynomial {
        coeffs: vec![at.negated().ok_or(StepError::Overflow)?, Rational::ONE],
    })
}

pub(super) fn multiplicity(poly: &Polynomial, at: Rational) -> Result<usize, StepError> {
    if poly.is_zero() {
        return Err(StepError::Undefined);
    }
    let linear = linear_factor(at)?;
    let mut current = poly.clone();
    let mut count = 0;
    while current.degree().unwrap_or(0) >= 1 {
        let (quotient, remainder) = current.div_rem(&linear).map_err(StepError::Canon)?;
        if !remainder.is_zero() {
            break;
        }
        current = quotient;
        count += 1;
    }
    Ok(count)
}

pub(super) fn divide_repeatedly(
    poly: &Polynomial,
    by: &Polynomial,
    times: usize,
) -> Result<Polynomial, StepError> {
    let mut current = poly.clone();
    for _ in 0..times {
        let (quotient, remainder) = current.div_rem(by).map_err(StepError::Canon)?;
        if !remainder.is_zero() {
            return Err(StepError::Canon(CanonError::NotDivisible));
        }
        current = quotient;
    }
    Ok(current)
}

// ---------------------------------------------------------------------------
// Radical limits (CHK-36)
//
// A body built from rational expressions in `x` and one square root
// `s = sqrt(L)`, `L` a nonconstant linear polynomial with rational
// coefficients, is an element of the quadratic field `Q(x)(s)`. The builder
// below puts it in the exact form `(re + s·im) / den` with polynomial parts.
// Multiplying by the conjugate of a denominator is the inverse operation
// here, so rationalization is exact field arithmetic, never a sampled step.
//
// The limit at a finite rational point `a` needs the radicand positive on
// the required side of a punctured neighborhood: `L(a) > 0` anywhere, or
// `L(a) = 0` only from the side where the linear `L` is positive. Every
// written denominator is a nonzero element of the field (its inverse is
// refused otherwise), so its zeros lie among the finitely many roots of its
// nonzero norm polynomial and a punctured neighborhood avoiding them all
// exists; the written body equals the built element there. The limit is
// then the valuation at `a`, computed by repeatedly factoring out `x - a`
// in `Q[x][s]`: when `sqrt(L(a))` is rational and nonzero, `s - r` is a
// rational multiple of `x - a` over the unit `s + r`; when it is irrational,
// `re(a) + s·im(a) = 0` forces both parts to vanish at `a`; when `L(a) = 0`,
// `x - a` is a constant multiple of `s^2`, so the order is read off the
// Taylor coefficients in `s`. A finite limit that is irrational in
// `Q(sqrt(L(a)))` has no exact rational claim to compare with and stays
// grey. Limits at infinity with radicals stay grey in this slice.
// ---------------------------------------------------------------------------

/// One polynomial element `re + s·im` of `Q[x][s]/(s^2 - L)`.
#[derive(Clone, Debug)]
struct RadElem {
    re: Polynomial,
    im: Polynomial,
}

impl RadElem {
    fn one() -> Self {
        RadElem {
            re: Polynomial::constant(Rational::ONE),
            im: Polynomial::constant(Rational::ZERO),
        }
    }

    fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    fn neg(&self) -> Option<Self> {
        Some(RadElem {
            re: self.re.neg().ok()?,
            im: self.im.neg().ok()?,
        })
    }

    /// `(a + s·b)(c + s·d) = (ac + L·bd) + s·(ad + bc)`.
    fn mul(&self, o: &Self, lin: &Polynomial) -> Option<Self> {
        Some(RadElem {
            re: self
                .re
                .mul(&o.re)
                .ok()?
                .add(&lin.mul(&self.im).ok()?.mul(&o.im).ok()?)
                .ok()?,
            im: self
                .re
                .mul(&o.im)
                .ok()?
                .add(&self.im.mul(&o.re).ok()?)
                .ok()?,
        })
    }

    /// The norm `re^2 - L·im^2`. It is the zero polynomial exactly when the
    /// element is zero: for nonzero parts its two sides have even degree
    /// unless `L` contributes its odd degree one, so they cannot cancel,
    /// and the remaining cases are immediate.
    fn norm(&self, lin: &Polynomial) -> Option<Polynomial> {
        self.re
            .mul(&self.re)
            .ok()?
            .sub(&lin.mul(&self.im).ok()?.mul(&self.im).ok()?)
            .ok()
    }
}

/// One element `(re + s·im) / den` of the field, with polynomial parts.
#[derive(Clone, Debug)]
struct RadFrac {
    num: RadElem,
    den: Polynomial,
}

impl RadFrac {
    fn constant(value: Rational) -> Self {
        RadFrac {
            num: RadElem {
                re: Polynomial::constant(value),
                im: Polynomial::constant(Rational::ZERO),
            },
            den: Polynomial::constant(Rational::ONE),
        }
    }

    fn neg(&self) -> Option<Self> {
        Some(RadFrac {
            num: self.num.neg()?,
            den: self.den.clone(),
        })
    }

    fn add(&self, o: &Self, subtract: bool) -> Option<Self> {
        let left_re = self.num.re.mul(&o.den).ok()?;
        let left_im = self.num.im.mul(&o.den).ok()?;
        let right_re = o.num.re.mul(&self.den).ok()?;
        let right_im = o.num.im.mul(&self.den).ok()?;
        let (re, im) = if subtract {
            (left_re.sub(&right_re).ok()?, left_im.sub(&right_im).ok()?)
        } else {
            (left_re.add(&right_re).ok()?, left_im.add(&right_im).ok()?)
        };
        Some(RadFrac {
            num: RadElem { re, im },
            den: self.den.mul(&o.den).ok()?,
        })
    }

    fn mul(&self, o: &Self, lin: &Polynomial) -> Option<Self> {
        Some(RadFrac {
            num: self.num.mul(&o.num, lin)?,
            den: self.den.mul(&o.den).ok()?,
        })
    }

    /// The exact inverse `den·conj(num) / norm(num)`. A zero numerator is
    /// the zero function, whose inverse does not exist; refusing here is
    /// what proves every written denominator stays nonzero on some
    /// punctured neighborhood of the approach point.
    fn inverse(&self, lin: &Polynomial) -> Option<Self> {
        let norm = self.num.norm(lin)?;
        if norm.is_zero() {
            return None;
        }
        Some(RadFrac {
            num: RadElem {
                re: self.num.re.mul(&self.den).ok()?,
                im: self.num.im.neg().ok()?.mul(&self.den).ok()?,
            },
            den: norm,
        })
    }

    fn pow(&self, by: i32, lin: &Polynomial) -> Option<Self> {
        if by.unsigned_abs() > 64 {
            return None;
        }
        if by == 0 {
            // `0^0` has no value; a nonzero base raised to zero is one.
            return (!self.num.is_zero()).then(|| RadFrac::constant(Rational::ONE));
        }
        let base = if by < 0 {
            self.inverse(lin)?
        } else {
            self.clone()
        };
        let mut out = RadFrac::constant(Rational::ONE);
        for _ in 0..by.unsigned_abs() {
            out = out.mul(&base, lin)?;
        }
        Some(out)
    }
}

/// The one linear radicand of a radical body, when every square root in it
/// has exactly that radicand and nothing else special appears. A nested or
/// multiple or quadratic radicand, and any other special form, is refused.
/// A finite exact constant as a limit value: a rational result stays in
/// the rational form so older comparisons are unchanged.
fn constant_limit_value(value: ExactConst) -> LimitValue {
    match value.as_rational() {
        Some(rational) => LimitValue::Finite(rational),
        None => LimitValue::Constant(value),
    }
}

fn rat_text(value: Rational) -> String {
    ExactConst::rational(value).text()
}

/// The canonical text of a polynomial in the free letter, for symbolic
/// limit answers such as a difference quotient's `2*x`.
fn limit_poly_text(poly: &Polynomial) -> String {
    if poly.is_zero() {
        return "0".to_string();
    }
    let mut out = String::new();
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        let coeff = poly.coeff(power);
        if coeff.is_zero() {
            continue;
        }
        let negative = coeff.numer() < 0;
        let magnitude = if negative {
            coeff.negated().unwrap_or(coeff)
        } else {
            coeff
        };
        let body = if power == 0 {
            rat_text(magnitude)
        } else {
            let variable = if power == 1 {
                "x".to_string()
            } else {
                format!("x^{power}")
            };
            if magnitude == Rational::ONE {
                variable
            } else {
                format!("{}*{variable}", rat_text(magnitude))
            }
        };
        if out.is_empty() {
            if negative {
                out.push('-');
            }
        } else if negative {
            out.push_str(" - ");
        } else {
            out.push_str(" + ");
        }
        out.push_str(&body);
    }
    out
}

fn limit_rational_text(function: &RationalFunction) -> String {
    if function.numerator.is_zero() {
        return "0".to_string();
    }
    if function.denominator.degree().unwrap_or(0) == 0 {
        let scale = Rational::ONE
            .over(function.denominator.coeff(0))
            .unwrap_or(Rational::ONE);
        if let Ok(scaled) = function
            .numerator
            .mul(&Polynomial::constant(scale))
        {
            return limit_poly_text(&scaled);
        }
    }
    format!(
        "{}/({})",
        limit_poly_text(&function.numerator),
        limit_poly_text(&function.denominator)
    )
}

/// A structural atom name for canonical symbolic texts. Nested additions
/// keep their written order, so this is used only inside products, where
/// the difference quotient lane re-proves equality before trusting it.
fn limit_atom_text(expr: &Expr) -> Option<String> {
    Some(match expr {
        Expr::X => "x".to_string(),
        Expr::Number(value) => rat_text(*value),
        Expr::Pi => "pi".to_string(),
        Expr::E => "e".to_string(),
        Expr::Neg(inner) => format!("-{}", limit_atom_text(inner)?),
        Expr::Add(a, b) => format!("({} + {})", limit_atom_text(a)?, limit_atom_text(b)?),
        Expr::Sub(a, b) => format!("({} - {})", limit_atom_text(a)?, limit_atom_text(b)?),
        Expr::Mul(..) | Expr::Div(..) => {
            symbolic_limit_text(expr).unwrap_or_else(|| "?".to_string())
        }
        Expr::Pow(base, by) => format!("{}^{}", limit_atom_text(base)?, by),
        Expr::Sqrt(inner) => format!("sqrt({})", limit_atom_text(inner)?),
        Expr::Abs(inner) => format!("abs({})", limit_atom_text(inner)?),
        Expr::Sin(arg) => format!("sin({})", limit_atom_text(arg)?),
        Expr::Cos(arg) => format!("cos({})", limit_atom_text(arg)?),
        Expr::Tan(arg) => format!("tan({})", limit_atom_text(arg)?),
        Expr::Sec(arg) => format!("sec({})", limit_atom_text(arg)?),
        Expr::Csc(arg) => format!("csc({})", limit_atom_text(arg)?),
        Expr::Cot(arg) => format!("cot({})", limit_atom_text(arg)?),
        Expr::Exp(base, by) => {
            format!("{}^({})", limit_atom_text(base)?, limit_atom_text(by)?)
        }
        Expr::Log { base, arg } => {
            if matches!(base.as_ref(), Expr::E) {
                format!("ln({})", limit_atom_text(arg)?)
            } else {
                format!(
                    "log{}({})",
                    limit_atom_text(base)?,
                    limit_atom_text(arg)?
                )
            }
        }
        Expr::Asin(arg) => format!("asin({})", limit_atom_text(arg)?),
        Expr::Acos(arg) => format!("acos({})", limit_atom_text(arg)?),
        Expr::Atan(arg) => format!("atan({})", limit_atom_text(arg)?),
        Expr::Angle(inner, _) => limit_atom_text(inner)?,
    })
}

/// Collects a product form into a folded scale and integer factor
/// exponents keyed by atom text, for canonical symbolic texts.
fn collect_symbolic_factors(
    expr: &Expr,
    mult: i64,
    scale: &mut Rational,
    factors: &mut std::collections::BTreeMap<String, i64>,
) -> bool {
    match expr {
        Expr::Number(value) => {
            let Ok(by) = i32::try_from(mult) else { return false };
            match value.pow(by) {
                Some(part) => {
                    *scale = match scale.times(part) {
                        Some(next) => next,
                        None => return false,
                    };
                    true
                }
                None => false,
            }
        }
        Expr::Neg(inner) => {
            if mult % 2 != 0 {
                *scale = match scale.times(Rational::new(-1, 1).unwrap_or(Rational::ONE)) {
                    Some(next) => next,
                    None => return false,
                };
            }
            collect_symbolic_factors(inner, mult, scale, factors)
        }
        Expr::Mul(a, b) => {
            collect_symbolic_factors(a, mult, scale, factors)
                && collect_symbolic_factors(b, mult, scale, factors)
        }
        Expr::Div(a, b) => {
            collect_symbolic_factors(a, mult, scale, factors)
                && collect_symbolic_factors(b, -mult, scale, factors)
        }
        Expr::Pow(base, by) => {
            let Some(total) = mult.checked_mul(i64::from(*by)) else {
                return false;
            };
            collect_symbolic_factors(base, total, scale, factors)
        }
        _ => {
            let Some(key) = limit_atom_text(expr) else {
                return false;
            };
            let entry = factors.entry(key).or_insert(0);
            let Some(next) = entry.checked_add(mult) else {
                return false;
            };
            *entry = next;
            true
        }
    }
}

/// The canonical text of an expression in one free letter, used for
/// difference quotient answers. Rational forms go through the rational
/// normal form; anything else goes through the folded product form, so
/// `1/(2*sqrt(x))` and `(1/2)/sqrt(x)` share one text.
fn symbolic_limit_text(expr: &Expr) -> Option<String> {
    if let Ok(function) = RationalFunction::from_expr(expr) {
        return Some(limit_rational_text(&function));
    }
    let mut scale = Rational::ONE;
    let mut factors: std::collections::BTreeMap<String, i64> = std::collections::BTreeMap::new();
    if !collect_symbolic_factors(expr, 1, &mut scale, &mut factors) {
        return None;
    }
    if scale.is_zero() {
        return Some("0".to_string());
    }
    let mut numerator: Vec<String> = Vec::new();
    let mut denominator: Vec<String> = Vec::new();
    for (key, power) in factors {
        if power == 0 {
            continue;
        }
        let part = if power == 1 || power == -1 {
            key
        } else if power > 1 {
            format!("{key}^{power}")
        } else {
            format!("{key}^{}", -power)
        };
        if power > 0 {
            numerator.push(part);
        } else {
            denominator.push(part);
        }
    }
    if scale != Rational::ONE || numerator.is_empty() {
        numerator.insert(0, rat_text(scale));
    }
    if denominator.is_empty() {
        Some(numerator.join("*"))
    } else {
        Some(format!("{}/({})", numerator.join("*"), denominator.join("*")))
    }
}

/// Replaces standalone occurrences of one letter in a written body by a
/// replacement text. A letter flanked by letters belongs to a word (the
/// `x` in `exp`) and is left alone; digits and brackets bound a token.
fn replace_standalone_letter(text: &str, from: char, to: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len());
    for (index, c) in chars.iter().enumerate() {
        let replaceable = *c == from
            && !chars
                .get(index.wrapping_sub(1))
                .is_some_and(|prev| prev.is_alphabetic())
            && !chars.get(index + 1).is_some_and(|next| next.is_alphabetic());
        if replaceable {
            out.push_str(to);
        } else {
            out.push(*c);
        }
    }
    out
}

/// Replaces every token of one letter by the parked letter `pi`,
/// including letters inside implicit products like `xh`. Function
/// names and a written `pi` are left alone, and a replaced letter
/// right after `^` gets brackets so the parser reads the parked
/// letter as the whole exponent.
fn park_letter(text: &str, letter: char) -> String {
    const WORDS: [&str; 10] = [
        "sin", "cos", "tan", "exp", "ln", "log", "sqrt", "asin", "acos", "atan",
    ];
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len() + 4);
    let mut index = 0;
    while index < chars.len() {
        if chars[index].is_alphabetic() {
            let start = index;
            while index < chars.len() && chars[index].is_alphabetic() {
                index += 1;
            }
            let run: String = chars[start..index].iter().collect();
            if run == "pi" || WORDS.contains(&run.as_str()) {
                out.push_str(&run);
            } else {
                let run_chars: Vec<char> = run.chars().collect();
                for (i, c) in run_chars.iter().enumerate() {
                    if *c == letter {
                        let after = chars.get(start + i + 1).copied();
                        if out.ends_with('^') {
                            out.push_str("(pi)");
                        } else if after == Some('^') && run_chars.get(i + 1).is_none() {
                            // `pi^2h` does not parse; `(pi)^2h` does.
                            out.push_str("(pi)");
                        } else {
                            out.push_str("pi");
                            // `pih` would read as one unknown word;
                            // the product needs its `*`.
                            if run_chars.get(i + 1).is_some_and(|n| n.is_alphabetic()) {
                                out.push('*');
                            }
                        }
                    } else {
                        out.push(*c);
                    }
                }
            }
        } else {
            out.push(chars[index]);
            index += 1;
        }
    }
    exponent_star_fix(&out)
}

/// Whether parking the letter changes the text. Parking also spells out the
/// product in `t^2h`, whichever letter it looks for.
fn names_letter(text: &str, letter: char) -> bool {
    park_letter(text, letter) != exponent_star_fix(text)
}

/// Insert `*` after a simple exponent when a letter follows it: the
/// exponent reader would otherwise swallow that letter into the
/// exponent (`x^2h` for `x^2 * h`). A bracketed exponent is measured
/// by its brackets; a bare one by its digits, letters and one `/`.
fn exponent_star_fix(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::with_capacity(text.len() + 4);
    let mut index = 0;
    while index < chars.len() {
        out.push(chars[index]);
        if chars[index] != '^' {
            index += 1;
            continue;
        }
        index += 1;
        if chars.get(index) == Some(&'(') {
            let mut depth = 0;
            while index < chars.len() {
                out.push(chars[index]);
                match chars[index] {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        index += 1;
                        if depth == 0 {
                            break;
                        }
                        continue;
                    }
                    _ => {}
                }
                index += 1;
            }
        } else {
            if chars.get(index) == Some(&'-') {
                out.push('-');
                index += 1;
            }
            // The span is the token a writer means as the exponent:
            // digits (with one `/` fraction part), one letter, or the
            // word `pi`. A letter after it is a factor, not exponent.
            let take = |index: &mut usize, out: &mut String| {
                if *index < chars.len() {
                    out.push(chars[*index]);
                    *index += 1;
                }
            };
            if chars.get(index) == Some(&'p') && chars.get(index + 1) == Some(&'i') {
                take(&mut index, &mut out);
                take(&mut index, &mut out);
            } else if chars.get(index).is_some_and(|c| c.is_ascii_digit()) {
                while chars.get(index).is_some_and(|c| c.is_ascii_digit() || *c == '.') {
                    take(&mut index, &mut out);
                }
                if chars.get(index) == Some(&'/') {
                    take(&mut index, &mut out);
                    if chars.get(index).is_some_and(|c| c.is_ascii_digit()) {
                        while chars.get(index).is_some_and(|c| c.is_ascii_digit()) {
                            take(&mut index, &mut out);
                        }
                    } else {
                        take(&mut index, &mut out);
                    }
                }
            } else {
                take(&mut index, &mut out);
            }
        }
        if chars.get(index).is_some_and(|c| c.is_alphabetic()) {
            out.push('*');
        }
    }
    out
}

/// Replaces every `pi` node by `replacement`, leaving the variable nodes
/// untouched. Used to read a difference quotient body with the free
/// letter parked on the `pi` node, which the parser reads as a constant.
fn replace_pi_with(expr: &Expr, replacement: &Expr) -> Expr {
    match expr {
        Expr::Pi => replacement.clone(),
        Expr::X | Expr::Number(_) | Expr::E => expr.clone(),
        Expr::Neg(inner) => Expr::Neg(Box::new(replace_pi_with(inner, replacement))),
        Expr::Add(a, b) => Expr::Add(
            Box::new(replace_pi_with(a, replacement)),
            Box::new(replace_pi_with(b, replacement)),
        ),
        Expr::Sub(a, b) => Expr::Sub(
            Box::new(replace_pi_with(a, replacement)),
            Box::new(replace_pi_with(b, replacement)),
        ),
        Expr::Mul(a, b) => Expr::Mul(
            Box::new(replace_pi_with(a, replacement)),
            Box::new(replace_pi_with(b, replacement)),
        ),
        Expr::Div(a, b) => Expr::Div(
            Box::new(replace_pi_with(a, replacement)),
            Box::new(replace_pi_with(b, replacement)),
        ),
        Expr::Pow(base, by) => Expr::Pow(Box::new(replace_pi_with(base, replacement)), *by),
        Expr::Exp(base, by) => Expr::Exp(
            Box::new(replace_pi_with(base, replacement)),
            Box::new(replace_pi_with(by, replacement)),
        ),
        Expr::Log { base, arg } => Expr::Log {
            base: Box::new(replace_pi_with(base, replacement)),
            arg: Box::new(replace_pi_with(arg, replacement)),
        },
        Expr::Sqrt(inner) => Expr::Sqrt(Box::new(replace_pi_with(inner, replacement))),
        Expr::Abs(inner) => Expr::Abs(Box::new(replace_pi_with(inner, replacement))),
        Expr::Sin(arg) => Expr::Sin(Box::new(replace_pi_with(arg, replacement))),
        Expr::Cos(arg) => Expr::Cos(Box::new(replace_pi_with(arg, replacement))),
        Expr::Tan(arg) => Expr::Tan(Box::new(replace_pi_with(arg, replacement))),
        Expr::Sec(arg) => Expr::Sec(Box::new(replace_pi_with(arg, replacement))),
        Expr::Csc(arg) => Expr::Csc(Box::new(replace_pi_with(arg, replacement))),
        Expr::Cot(arg) => Expr::Cot(Box::new(replace_pi_with(arg, replacement))),
        Expr::Asin(arg) => Expr::Asin(Box::new(replace_pi_with(arg, replacement))),
        Expr::Acos(arg) => Expr::Acos(Box::new(replace_pi_with(arg, replacement))),
        Expr::Atan(arg) => Expr::Atan(Box::new(replace_pi_with(arg, replacement))),
        Expr::Angle(inner, unit) => {
            Expr::Angle(Box::new(replace_pi_with(inner, replacement)), *unit)
        }
    }
}

/// Whether an expression is the shift picked out above: the function
/// read at `pi + h` must become the written shifted term, and the sign
/// and denominator must be the plain difference-quotient ones.
/// Coefficients in the parked free letter (`pi` as a symbol), by power.
type PiCoeffs = std::collections::HashMap<u32, Rational>;

fn pi_add(a: &PiCoeffs, b: &PiCoeffs) -> PiCoeffs {
    let mut out = a.clone();
    for (exp, coeff) in b {
        let entry = out.entry(*exp).or_insert(Rational::ZERO);
        if let Some(sum) = entry.plus(*coeff) {
            *entry = sum;
        }
    }
    out.retain(|_, coeff| !coeff.is_zero());
    out
}

fn pi_neg(a: &PiCoeffs) -> PiCoeffs {
    a.iter()
        .filter_map(|(exp, coeff)| coeff.negated().map(|value| (*exp, value)))
        .collect()
}

#[allow(dead_code)]
fn pi_sub(a: &PiCoeffs, b: &PiCoeffs) -> PiCoeffs {
    pi_add(a, &pi_neg(b))
}

fn pi_mul(a: &PiCoeffs, b: &PiCoeffs) -> Option<PiCoeffs> {
    if a.len() * b.len() > 512 {
        return None;
    }
    let mut out: PiCoeffs = std::collections::HashMap::new();
    for (ea, ca) in a {
        for (eb, cb) in b {
            let exp = ea.checked_add(*eb)?;
            let term = ca.times(*cb)?;
            let entry = out.entry(exp).or_insert(Rational::ZERO);
            *entry = entry.plus(term)?;
        }
    }
    out.retain(|_, coeff| !coeff.is_zero());
    Some(out)
}

fn pi_scale(a: &PiCoeffs, scale: Rational) -> Option<PiCoeffs> {
    if scale.is_zero() {
        return Some(std::collections::HashMap::new());
    }
    let mut out = std::collections::HashMap::new();
    for (exp, coeff) in a {
        out.insert(*exp, coeff.times(scale)?);
    }
    Some(out)
}

fn pi_is_zero(a: &PiCoeffs) -> bool {
    a.values().all(|coeff| coeff.is_zero())
}

/// A polynomial in the approach letter with parked-letter coefficients,
/// ascending by power.
type BiPoly = Vec<PiCoeffs>;

fn bi_trim(mut poly: BiPoly) -> BiPoly {
    while poly.len() > 1 && pi_is_zero(poly.last().unwrap()) {
        poly.pop();
    }
    if poly.is_empty() {
        poly.push(std::collections::HashMap::new());
    }
    poly
}

fn bi_is_zero(poly: &[PiCoeffs]) -> bool {
    poly.iter().all(pi_is_zero)
}

fn bi_add(a: &[PiCoeffs], b: &[PiCoeffs]) -> BiPoly {
    let len = a.len().max(b.len());
    (0..len)
        .map(|i| {
            pi_add(
                a.get(i).unwrap_or(&EMPTY_COEFFS),
                b.get(i).unwrap_or(&EMPTY_COEFFS),
            )
        })
        .collect()
}

static EMPTY_COEFFS: std::sync::LazyLock<PiCoeffs> =
    std::sync::LazyLock::new(PiCoeffs::new);

fn bi_neg(a: &[PiCoeffs]) -> BiPoly {
    a.iter().map(pi_neg).collect()
}

fn bi_sub(a: &[PiCoeffs], b: &[PiCoeffs]) -> BiPoly {
    bi_add(a, &bi_neg(b))
}

fn bi_mul(a: &[PiCoeffs], b: &[PiCoeffs]) -> Option<BiPoly> {
    if bi_is_zero(a) || bi_equal(a, &[]) {
        return Some(vec![std::collections::HashMap::new()]);
    }
    let mut out: BiPoly = vec![std::collections::HashMap::new(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if pi_is_zero(ca) {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if pi_is_zero(cb) {
                continue;
            }
            let term = pi_mul(ca, cb)?;
            out[i + j] = pi_add(&out[i + j], &term);
        }
    }
    if out.iter().map(|coeff| coeff.len()).sum::<usize>() > 512 {
        return None;
    }
    Some(bi_trim(out))
}

fn bi_equal(a: &[PiCoeffs], b: &[PiCoeffs]) -> bool {
    let len = a.len().max(b.len());
    (0..len).all(|i| {
        pi_is_zero(a.get(i).unwrap_or(&EMPTY_COEFFS))
            && pi_is_zero(b.get(i).unwrap_or(&EMPTY_COEFFS))
            || a.get(i).unwrap_or(&EMPTY_COEFFS) == b.get(i).unwrap_or(&EMPTY_COEFFS)
    })
}

fn bi_eval(poly: &[PiCoeffs], at: Rational) -> PiCoeffs {
    let mut out: PiCoeffs = std::collections::HashMap::new();
    let mut power = Rational::ONE;
    for coeff in poly {
        if !pi_is_zero(coeff) {
            if let Some(scaled) = pi_scale(coeff, power) {
                out = pi_add(&out, &scaled);
            }
        }
        power = match power.times(at) {
            Some(value) => value,
            None => Rational::ZERO,
        };
    }
    out
}

/// Divide by `(t - at)`, given the remainder there is zero.
fn bi_divide_shift(poly: &[PiCoeffs], at: Rational) -> Option<BiPoly> {
    if poly.len() < 2 {
        return None;
    }
    let top = poly.len() - 1;
    let mut out: BiPoly = vec![std::collections::HashMap::new(); top];
    out[top - 1] = poly[top].clone();
    for k in (1..top).rev() {
        let scaled = pi_scale(&out[k], at)?;
        out[k - 1] = pi_add(&poly[k], &scaled);
    }
    let remainder = pi_add(&poly[0], &pi_scale(&out[0], at)?);
    if !pi_is_zero(&remainder) {
        return None;
    }
    Some(bi_trim(out))
}

/// Multiply every parked power by the parked letter once.
fn pi_shift(a: &PiCoeffs, by: u32) -> PiCoeffs {
    a.iter().map(|(exp, coeff)| (exp + by, *coeff)).collect()
}

/// Evaluate at the parked letter itself: the approach letter becomes
/// the free letter, which is what an approach to a letter point means.
fn bi_eval_parked(poly: &[PiCoeffs]) -> PiCoeffs {
    let mut out: PiCoeffs = std::collections::HashMap::new();
    for (power, coeff) in poly.iter().enumerate() {
        if pi_is_zero(coeff) {
            continue;
        }
        out = pi_add(&out, &pi_shift(coeff, power as u32));
    }
    out
}

/// Divide by `(t - pi)`, given the remainder there is zero.
fn bi_divide_parked(poly: &[PiCoeffs]) -> Option<BiPoly> {
    if poly.len() < 2 {
        return None;
    }
    let top = poly.len() - 1;
    let mut out: BiPoly = vec![std::collections::HashMap::new(); top];
    out[top - 1] = poly[top].clone();
    for k in (1..top).rev() {
        out[k - 1] = pi_add(&poly[k], &pi_shift(&out[k], 1));
    }
    let remainder = pi_add(&poly[0], &pi_shift(&out[0], 1));
    if !pi_is_zero(&remainder) {
        return None;
    }
    Some(bi_trim(out))
}

/// A rational function of the approach letter over the parked letter,
/// read off a parsed body: the approach letter is the variable node,
/// the parked free letter is `pi`.
struct BiRat {
    num: BiPoly,
    den: BiPoly,
}

impl BiRat {
    fn constant(value: Rational) -> BiRat {
        let mut coeff: PiCoeffs = std::collections::HashMap::new();
        if !value.is_zero() {
            coeff.insert(0, value);
        }
        BiRat {
            num: vec![coeff],
            den: vec![{
                let mut one: PiCoeffs = std::collections::HashMap::new();
                one.insert(0, Rational::ONE);
                one
            }],
        }
    }

    fn parked() -> BiRat {
        let mut coeff: PiCoeffs = std::collections::HashMap::new();
        coeff.insert(1, Rational::ONE);
        BiRat {
            num: vec![coeff],
            den: vec![{
                let mut one: PiCoeffs = std::collections::HashMap::new();
                one.insert(0, Rational::ONE);
                one
            }],
        }
    }

    fn approach() -> BiRat {
        BiRat {
            num: vec![
                std::collections::HashMap::new(),
                {
                    let mut one: PiCoeffs = std::collections::HashMap::new();
                    one.insert(0, Rational::ONE);
                    one
                },
            ],
            den: vec![{
                let mut one: PiCoeffs = std::collections::HashMap::new();
                one.insert(0, Rational::ONE);
                one
            }],
        }
    }

    fn from_expr(expr: &Expr) -> Option<BiRat> {
        match expr {
            Expr::Number(value) => Some(BiRat::constant(*value)),
            Expr::Pi => Some(BiRat::parked()),
            Expr::X => Some(BiRat::approach()),
            Expr::Neg(inner) => {
                let mut rat = BiRat::from_expr(inner)?;
                rat.num = bi_neg(&rat.num);
                Some(rat)
            }
            Expr::Add(a, b) => BiRat::from_expr(a)?.plus(&BiRat::from_expr(b)?),
            Expr::Sub(a, b) => BiRat::from_expr(a)?.minus(&BiRat::from_expr(b)?),
            Expr::Mul(a, b) => BiRat::from_expr(a)?.times(&BiRat::from_expr(b)?),
            Expr::Div(a, b) => {
                let top = BiRat::from_expr(a)?;
                let bottom = BiRat::from_expr(b)?;
                if bi_is_zero(&bottom.num) {
                    return None;
                }
                BiRat {
                    num: bi_mul(&top.num, &bottom.den)?,
                    den: bi_mul(&top.den, &bottom.num)?,
                }
                .normalized()
            }
            Expr::Pow(base, by) if *by >= 0 && *by <= 12 => {
                let base = BiRat::from_expr(base)?;
                let mut out = BiRat::constant(Rational::ONE);
                for _ in 0..*by {
                    out = out.times(&base)?;
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// The same, reading the variable node as the parked letter: for a
    /// claimed answer written in the free letter.
    fn from_claimed(expr: &Expr) -> Option<BiRat> {
        match expr {
            Expr::X => Some(BiRat::parked()),
            Expr::Pi => Some(BiRat::parked()),
            Expr::Number(value) => Some(BiRat::constant(*value)),
            Expr::Neg(inner) => {
                let mut rat = BiRat::from_claimed(inner)?;
                rat.num = bi_neg(&rat.num);
                Some(rat)
            }
            Expr::Add(a, b) => BiRat::from_claimed(a)?.plus(&BiRat::from_claimed(b)?),
            Expr::Sub(a, b) => BiRat::from_claimed(a)?.minus(&BiRat::from_claimed(b)?),
            Expr::Mul(a, b) => BiRat::from_claimed(a)?.times(&BiRat::from_claimed(b)?),
            Expr::Div(a, b) => {
                let top = BiRat::from_claimed(a)?;
                let bottom = BiRat::from_claimed(b)?;
                if bi_is_zero(&bottom.num) {
                    return None;
                }
                BiRat {
                    num: bi_mul(&top.num, &bottom.den)?,
                    den: bi_mul(&top.den, &bottom.num)?,
                }
                .normalized()
            }
            Expr::Pow(base, by) if *by >= 0 && *by <= 12 => {
                let base = BiRat::from_claimed(base)?;
                let mut out = BiRat::constant(Rational::ONE);
                for _ in 0..*by {
                    out = out.times(&base)?;
                }
                Some(out)
            }
            _ => None,
        }
    }

    fn normalized(self) -> Option<BiRat> {
        let den = bi_trim(self.den);
        if bi_is_zero(&den) {
            return None;
        }
        Some(BiRat {
            num: bi_trim(self.num),
            den,
        })
    }

    fn plus(&self, other: &BiRat) -> Option<BiRat> {
        BiRat {
            num: bi_add(
                &bi_mul(&self.num, &other.den)?,
                &bi_mul(&other.num, &self.den)?,
            ),
            den: bi_mul(&self.den, &other.den)?,
        }
        .normalized()
    }

    fn minus(&self, other: &BiRat) -> Option<BiRat> {
        BiRat {
            num: bi_sub(
                &bi_mul(&self.num, &other.den)?,
                &bi_mul(&other.num, &self.den)?,
            ),
            den: bi_mul(&self.den, &other.den)?,
        }
        .normalized()
    }

    fn times(&self, other: &BiRat) -> Option<BiRat> {
        BiRat {
            num: bi_mul(&self.num, &other.num)?,
            den: bi_mul(&self.den, &other.den)?,
        }
        .normalized()
    }

    fn equal(&self, other: &BiRat) -> Option<bool> {
        Some(bi_equal(
            &bi_mul(&self.num, &other.den)?,
            &bi_mul(&other.num, &self.den)?,
        ))
    }

    /// The limit at a finite approach point: cancel the common factor
    /// `(t - at)` while both sides vanish there, then read the values.
    /// `None` when the denominator still vanishes there.
    fn limit_at(&self, at: Rational) -> Option<(PiCoeffs, PiCoeffs)> {
        let mut num = self.num.clone();
        let mut den = self.den.clone();
        for _ in 0..(num.len() + den.len() + 1) {
            if pi_is_zero(&bi_eval(&num, at)) && pi_is_zero(&bi_eval(&den, at)) {
                num = bi_divide_shift(&num, at)?;
                den = bi_divide_shift(&den, at)?;
            } else {
                break;
            }
        }
        let den_at = bi_eval(&den, at);
        if pi_is_zero(&den_at) {
            return None;
        }
        Some((bi_eval(&num, at), den_at))
    }

    /// The limit at the parked letter point: cancel the common factor
    /// `(t - pi)` while both sides vanish there, then read the values.
    fn limit_at_parked(&self) -> Option<(PiCoeffs, PiCoeffs)> {
        let mut num = self.num.clone();
        let mut den = self.den.clone();
        for _ in 0..(num.len() + den.len() + 1) {
            if pi_is_zero(&bi_eval_parked(&num)) && pi_is_zero(&bi_eval_parked(&den)) {
                num = bi_divide_parked(&num)?;
                den = bi_divide_parked(&den)?;
            } else {
                break;
            }
        }
        let den_at = bi_eval_parked(&den);
        if pi_is_zero(&den_at) {
            return None;
        }
        Some((bi_eval_parked(&num), den_at))
    }

    /// The limit at a finite point, or at either infinity by the leading
    /// terms. `None` when there is no finite one.
    fn limit_toward(&self, point: LimitPoint) -> Option<(PiCoeffs, PiCoeffs)> {
        if let LimitPoint::Finite(at) = point {
            return self.limit_at(at);
        }
        let top = self.den.len() - 1;
        (self.num.len() <= self.den.len())
            .then(|| (self.num.get(top).cloned().unwrap_or_default(), self.den[top].clone()))
    }

    /// The slope of the numerator over the slope of the denominator, in the
    /// approach letter.
    fn quotient_of_slopes(&self) -> Option<BiRat> {
        let slope = |poly: &BiPoly| -> Option<BiPoly> {
            (1..poly.len()).map(|by| pi_scale(&poly[by], Rational::from_int(by as i128))).collect()
        };
        BiRat { num: slope(&self.num)?, den: slope(&self.den)? }.normalized()
    }

    /// This rational function as parked-letter coefficients, when it
    /// does not use the approach letter.
    fn as_parked(&self) -> Option<(PiCoeffs, PiCoeffs)> {
        if self.num.len() > 1 && !bi_is_zero(&self.num[1..]) {
            return None;
        }
        if self.den.len() > 1 && !bi_is_zero(&self.den[1..]) {
            return None;
        }
        Some((self.num[0].clone(), self.den[0].clone()))
    }
}

fn render_pi_coeffs(coeffs: &PiCoeffs, letter: char) -> String {
    if pi_is_zero(coeffs) {
        return "0".to_string();
    }
    let mut exps: Vec<u32> = coeffs.keys().copied().collect();
    exps.sort_unstable_by(|a, b| b.cmp(a));
    let mut out = String::new();
    for (index, exp) in exps.iter().enumerate() {
        let coeff = coeffs[exp];
        let negative = coeff.numer() < 0;
        let magnitude = if negative {
            coeff.negated().unwrap_or(coeff)
        } else {
            coeff
        };
        if index == 0 {
            if negative {
                out.push('-');
            }
        } else if negative {
            out.push_str(" - ");
        } else {
            out.push_str(" + ");
        }
        let term = if *exp == 0 {
            rat_text(magnitude)
        } else {
            let factor = if *exp == 1 {
                format!("{letter}")
            } else {
                format!("{letter}^{exp}")
            };
            if magnitude == Rational::ONE {
                factor
            } else if magnitude.denom() == 1 {
                format!("{}{factor}", rat_text(magnitude))
            } else {
                format!("({})*{factor}", rat_text(magnitude))
            }
        };
        out.push_str(&term);
    }
    out
}

fn render_pi_rational(num: &PiCoeffs, den: &PiCoeffs, letter: char) -> String {
    let top = render_pi_coeffs(num, letter);
    if den.len() == 1 && den.get(&0) == Some(&Rational::ONE) {
        return top;
    }
    let bottom = render_pi_coeffs(den, letter);
    if den.len() > 1 || bottom.starts_with('-') {
        format!("{top}/({bottom})")
    } else {
        format!("{top}/{bottom}")
    }
}

/// The free letter a limit body or answer is written in, besides the
/// approach letter: the written answer's first, else the body's.
fn limit_free_letter(body: &str, written: &str, variable: char) -> Option<(char, Expr)> {
    for candidate in std::iter::once('x').chain('a'..='z') {
        if candidate == variable {
            continue;
        }
        if let Ok(expr) = parse_var(written.trim(), candidate) {
            if expr.names_x() {
                return Some((candidate, expr));
            }
        }
    }
    for candidate in std::iter::once('x').chain('a'..='z') {
        if candidate == variable {
            continue;
        }
        if replace_standalone_letter(body.trim(), candidate, "pi") != body.trim() {
            let expr = parse_var(written.trim(), candidate).ok()?;
            return Some((candidate, expr));
        }
    }
    None
}

/// The body read with its free letter parked on `pi`, and the letter.
fn parked_body(body: &str, written: &str, variable: char) -> Option<(char, Expr, Expr)> {
    let (free, claimed_expr) = limit_free_letter(body, written, variable)?;
    let parked = park_letter(body.trim(), free);
    if parked == body.trim() {
        return None;
    }
    let parked: String = {
        let chars: Vec<char> = parked.chars().collect();
        let mut out = String::with_capacity(parked.len() + 4);
        let mut index = 0;
        while index < chars.len() {
            if chars[index] == '^'
                && chars.get(index + 1) == Some(&'p')
                && chars.get(index + 2) == Some(&'i')
                && !matches!(chars.get(index + 3), Some(c) if c.is_alphabetic() || *c == '(')
            {
                out.push_str("^(pi)");
                index += 3;
            } else {
                out.push(chars[index]);
                index += 1;
            }
        }
        out
    };
    let body_expr = parse_var(&parked, variable).ok()?;
    Some((free, claimed_expr, body_expr))
}

/// Whether two exact values agree the way a difference quotient needs:
/// equal constants, or `atan` arguments equal up to the odd sign. The
/// function value at the point may itself be past exact constants
/// (`atan(-2)`), which the structural check still reads.
fn quotient_const_equal(
    func: &Expr,
    const_side: &Expr,
    at: &Expr,
    func_at: Option<&ExactConst>,
    negated: bool,
) -> bool {
    if let (Expr::Atan(u), Expr::Atan(v)) = (func, const_side) {
        if let (Some(u_at), Some(v_at)) = (
            const_value(&subst_x(u, at)).and_then(|value| value.as_rational()),
            const_value(v).and_then(|value| value.as_rational()),
        ) {
            return if negated {
                u_at.plus(v_at).is_some_and(|sum| sum.is_zero())
            } else {
                u_at.minus(v_at).is_some_and(|diff| diff.is_zero())
            };
        }
    }
    let (Some(func_at), Some(other)) = (func_at, const_value(const_side)) else {
        return false;
    };
    if negated {
        match func_at.neg() {
            Some(want) => other == want,
            None => false,
        }
    } else {
        other == *func_at
    }
}

/// A difference quotient at a finite point, `(g(x) - g(a)) / (x - a)`
/// in any of its written forms: the limit is `g'(a)`, read off the
/// derivative the checker can prove and evaluated exactly there.
/// A written answer that was already handled by the zero-point lane
/// never reaches here with a symbolic answer.
fn point_difference_quotient_limit(
    body: &str,
    written: &str,
    variable: char,
    point: LimitPoint,
    side: LimitSide,
) -> Option<Result<LimitClaim, StepError>> {
    let LimitPoint::Finite(at) = point else {
        return None;
    };
    let claimed = parse_limit_value(written).ok()?;
    let expr = parse_var(body, variable).ok()?;
    let Expr::Div(num, den) = &expr else {
        return None;
    };
    // The denominator must be a nonzero constant times `(x - a)`.
    let den_rf = RationalFunction::from_expr(den).ok()?;
    let at_expr = Expr::Number(at);
    let shift = Polynomial::from_expr(&Expr::Sub(
        Box::new(Expr::X),
        Box::new(at_expr.clone()),
    ))
    .ok()?;
    let scale = den_rf.numerator.leading().over(den_rf.denominator.leading())?;
    if scale.is_zero() {
        return None;
    }
    // `den == scale * (x - a)` as rational functions.
    let expected_num = shift
        .mul(&den_rf.denominator)
        .ok()?
        .mul(&Polynomial::constant(scale))
        .ok()?;
    if !matches!(expected_num.sub(&den_rf.numerator), Ok(diff) if diff.is_zero()) {
        return None;
    }
    // The numerator names its function and the value at the point.
    let (func, const_side, negated, flipped): (&Expr, Option<&Expr>, bool, bool) = match num.as_ref()
    {
        Expr::Sub(a, b) if a.names_x() && !b.names_x() => (a, Some(b), false, false),
        Expr::Sub(a, b) if b.names_x() && !a.names_x() => (b, Some(a), false, true),
        Expr::Add(a, b) if a.names_x() && !b.names_x() => (a, Some(b), true, false),
        Expr::Add(a, b) if b.names_x() && !a.names_x() => (b, Some(a), true, false),
        single if single.names_x() => (single, None, false, false),
        _ => return None,
    };
    let func_at = const_value(&subst_x(func, &at_expr));
    match const_side {
        Some(side) => {
            if !quotient_const_equal(func, side, &at_expr, func_at.as_ref(), negated) {
                return None;
            }
        }
        None => {
            if !func_at.is_some_and(|value| value.is_zero()) {
                return None;
            }
        }
    }
    let deriv = diff_expr(func)?;
    let deriv_at = const_value(&subst_x(&deriv, &at_expr))?;
    let mut actual = deriv_at.div(&ExactConst::rational(scale))?;
    if flipped {
        actual = actual.neg()?;
    }
    let continuity = if const_value(&subst_x(&expr, &at_expr)).is_some() {
        Continuity::ContinuousAt(at)
    } else {
        match side {
            LimitSide::Both | LimitSide::Left | LimitSide::Right => {
                Continuity::NotContinuousAt(at)
            }
        }
    };
    Some(Ok(LimitClaim {
        actual: constant_limit_value(actual),
        claimed,
        continuity,
    }))
}

/// A body rational in the approach letter and one free letter, with
/// the free letter parked: the limit is read by cancelling the common
/// factor at the point, exactly, and compared with the claimed answer
/// as a rational function of the free letter.
fn parameter_limit(
    body: &str,
    written: &str,
    variable: char,
    point: LimitPoint,
    side: LimitSide,
) -> Option<Result<LimitClaim, StepError>> {
    let LimitPoint::Finite(at) = point else {
        return None;
    };
    let (free, claimed_expr, body_expr) = parked_body(body, written, variable)?;
    let body_rat = BiRat::from_expr(&body_expr)?;
    let (num_at, den_at) = body_rat.limit_at(at)?;
    let claimed_rat = BiRat::from_claimed(&claimed_expr)?;
    let (claimed_num, claimed_den) = claimed_rat.as_parked()?;
    let equal = pi_mul(&num_at, &claimed_den)? == pi_mul(&claimed_num, &den_at)?;
    let actual_text = render_pi_rational(&num_at, &den_at, free);
    let actual = LimitValue::Symbolic(LimitSymbolic::new(&actual_text)?);
    // Green stores the canonical text itself, as the zero-point
    // difference-quotient lane does; red stores the written answer
    // rendered the same way. The two rational functions differ at
    // every free-letter value outside finitely many roots, so a
    // proved difference is never an accident of one point.
    let claimed = if equal {
        actual
    } else {
        let claimed_text = render_pi_rational(&claimed_num, &claimed_den, free);
        LimitValue::Symbolic(LimitSymbolic::new(&claimed_text)?)
    };
    let continuity = match side {
        LimitSide::Both | LimitSide::Left | LimitSide::Right => {
            Continuity::NotContinuousAt(at)
        }
    };
    Some(Ok(LimitClaim {
        actual,
        claimed,
        continuity,
    }))
}

/// A limit to a letter point (`x -> a`): the point letter is the free
/// letter, parked on `pi`, and the body is cancelled at that point
/// exactly as at a rational point. Only a single-letter point counts,
/// and it must be the body's free letter.
fn symbolic_parameter_limit(
    target: &str,
    body: &str,
    written: &str,
) -> Option<Result<LimitClaim, StepError>> {
    let (var_text, point_text) = target.split_once("->")?;
    let var_text = var_text.trim();
    let mut var_chars = var_text.chars();
    let variable = var_chars.next()?;
    if !variable.is_alphabetic() || var_chars.next().is_some() {
        return None;
    }
    let point_text = point_text.trim();
    let point_text = point_text
        .strip_suffix("^{-}")
        .or_else(|| point_text.strip_suffix("^-"))
        .or_else(|| point_text.strip_suffix("^+"))
        .or_else(|| point_text.strip_suffix("^{+}"))
        .unwrap_or(point_text)
        .trim();
    let mut point_chars = point_text.chars();
    let point_letter = point_chars.next()?;
    if !point_letter.is_alphabetic() || point_chars.next().is_some() || point_letter == variable
    {
        return None;
    }
    let (free, claimed_expr, body_expr) = parked_body(body, written, variable)?;
    if free != point_letter {
        return None;
    }
    let body_rat = BiRat::from_expr(&body_expr)?;
    let (num_at, den_at) = body_rat.limit_at_parked()?;
    let claimed_rat = BiRat::from_claimed(&claimed_expr)?;
    let (claimed_num, claimed_den) = claimed_rat.as_parked()?;
    let equal = pi_mul(&num_at, &claimed_den)? == pi_mul(&claimed_num, &den_at)?;
    let actual_text = render_pi_rational(&num_at, &den_at, free);
    let actual = LimitValue::Symbolic(LimitSymbolic::new(&actual_text)?);
    let claimed = if equal {
        actual
    } else {
        let claimed_text = render_pi_rational(&claimed_num, &claimed_den, free);
        LimitValue::Symbolic(LimitSymbolic::new(&claimed_text)?)
    };
    // No rational point exists to name; continuity goes unreported.
    Some(Ok(LimitClaim {
        actual,
        claimed,
        continuity: Continuity::AtInfinity,
    }))
}

/// An oscillating factor times a rational factor with a nonzero limit
/// at infinity (`x sin(x)`): the zeros of the sine give the sequence
/// limit `0`, a peak gives the other factor's limit, and two different
/// sequence limits prove there is no limit.
fn oscillation_limit(
    body: &str,
    written: &str,
    variable: char,
    point: LimitPoint,
) -> Option<Result<LimitClaim, StepError>> {
    if point != LimitPoint::PositiveInfinity {
        return None;
    }
    let claimed = parse_limit_value(written).ok()?;
    let expr = parse_var(body, variable).ok()?;
    let mut factors: Vec<&Expr> = Vec::new();
    flatten_mul(&expr, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut trig: Option<&Expr> = None;
    let mut rest: Vec<&Expr> = Vec::new();
    for factor in &factors {
        match factor {
            Expr::Sin(_) | Expr::Cos(_) if trig.is_none() => trig = Some(factor),
            _ => rest.push(factor),
        }
    }
    let trig = trig?;
    let arg = match trig {
        Expr::Sin(arg) | Expr::Cos(arg) => arg,
        _ => return None,
    };
    // The argument must be affine with nonzero slope, so its zeros and
    // peaks march to infinity.
    let arg_rf = RationalFunction::from_expr(arg).ok()?;
    if arg_rf.denominator.degree().is_some_and(|d| d > 0) {
        return None;
    }
    let den_const = arg_rf.denominator.evaluate(Rational::ZERO)?;
    if den_const.is_zero() || arg_rf.numerator.degree() != Some(1) {
        return None;
    }
    // The remaining factor, as one expression, must have a nonzero
    // limit at infinity (finite nonzero, or either infinity).
    let mut other = Expr::Number(Rational::ONE);
    for factor in rest {
        other = match other {
            Expr::Number(value) if value == Rational::ONE => (*factor).clone(),
            left => Expr::Mul(Box::new(left), Box::new((*factor).clone())),
        };
    }
    let other_rf = RationalFunction::from_expr(&other).ok()?;
    let other_limit = limit_at_infinity(&other_rf, true).ok()?;
    let unbounded_or_nonzero = match &other_limit {
        LimitValue::PositiveInfinity | LimitValue::NegativeInfinity => true,
        LimitValue::Finite(value) => !value.is_zero(),
        LimitValue::Constant(value) => value.sign() != Some(0),
        _ => false,
    };
    if !unbounded_or_nonzero {
        return None;
    }
    Some(Ok(LimitClaim {
        actual: LimitValue::DoesNotExist,
        claimed,
        continuity: Continuity::AtInfinity,
    }))
}

/// One step of a limit page: a continuation line after a limit line.
/// The step holds when the bodies are the same rational function of
/// the approach letter or a known rule leads from one to the other (for a
/// following limit), or when the following value is the body's limit (for
/// a following plain answer). One that does not hold and has no
/// counterexample is open: the limits agree, but by no rule known here.
pub(crate) struct LimitPageStep {
    pub holds: bool,
    pub counterexample: Option<Counterexample>,
}

/// Split a limit line into its target as written, variable, and body.
/// Whether the text uses a function nobody has defined: `f(x)`, `g(2)`,
/// `f(x+h)`. Its definition would have been put in by now, and read as a letter
/// times a bracket it would be judged as something nobody wrote. `a(x+1)` is
/// still a product, and so is the letter of the limit: `h(2x+h)`.
fn calls_unknown(text: &str, variable: char) -> bool {
    let chars: Vec<char> = text.chars().collect();
    (0..chars.len()).any(|i| {
        let after = chars[i + 1..].iter().position(|c| !matches!(c, '\'' | '\u{2032}' | ' ')).map(|k| i + 1 + k);
        let Some(open) = after.filter(|k| chars[*k] == '(') else { return false };
        if !chars[i].is_ascii_alphabetic() || chars[i] == variable || i > 0 && (chars[i - 1].is_alphabetic() || chars[i - 1] == '_') {
            return false;
        }
        let Some(len) = chars[open..].iter().position(|c| *c == ')') else { return false };
        let inside: String = chars[open + 1..open + len].iter().filter(|c| !c.is_whitespace()).collect();
        let alone = inside.len() == 1 || !inside.is_empty() && inside.chars().all(|c| c.is_ascii_digit());
        matches!(chars[i], 'f' | 'g' | 'h' | 'F' | 'G' | 'H') || alone && chars[i] != 'x' && chars[i] != 'e'
    })
}

fn split_limit_line(text: &str) -> Option<(String, char, String, Option<String>)> {
    let rest = limit_rest(text.trim())?;
    let mut rest = rest.trim_start();
    if let Some(after) = rest.strip_prefix('_') {
        rest = after.trim_start();
    }
    let (target, tail) = if let Some(after) = rest.strip_prefix('{') {
        let end = after.find('}')?;
        (&after[..end], &after[end + 1..])
    } else {
        let end = rest.find(char::is_whitespace)?;
        (&rest[..end], &rest[end..])
    };
    let (variable, _, _) = parse_limit_target(target).ok()?;
    let tail = tail.trim();
    let (body, claimed) = match split_exact_equality(tail) {
        Some((body, claimed)) => (body.trim().to_string(), Some(claimed.trim().to_string())),
        None => (tail.to_string(), None),
    };
    Some((target.to_string(), variable, body, claimed))
}

fn symbolic_counterexample(prev_body: &str, rest_body: &str, point: LimitPoint) -> Counterexample {
    let continuity = match point {
        LimitPoint::Finite(at) => Continuity::NotContinuousAt(at),
        _ => Continuity::AtInfinity,
    };
    let actual = LimitSymbolic::new(prev_body.trim());
    let claimed = LimitSymbolic::new(rest_body.trim());
    match (actual, claimed) {
        (Some(actual), Some(claimed)) => Counterexample::limit(
            LimitValue::Symbolic(actual),
            LimitValue::Symbolic(claimed),
            continuity,
        ),
        _ => Counterexample::identity(Rational::ZERO),
    }
}

pub(crate) fn limit_page_step(previous: &str, rest: &str) -> Option<LimitPageStep> {
    // A continuation line still wears its leading `=`.
    let previous = previous.trim().strip_prefix('=').unwrap_or(previous);
    let (prev_target, variable, prev_body, _) = split_limit_line(previous)?;
    if calls_unknown(previous, variable) || calls_unknown(rest, variable) {
        return None;
    }
    let (_, prev_point, prev_side) = parse_limit_target(&prev_target).ok()?;
    let rest = rest.trim();
    if limit_rest(rest).is_some() {
        // A following limit: the same body as a rational function of the
        // approach and free letters, or else the same limit.
        let (rest_target, rest_variable, rest_body, rest_claimed) = split_limit_line(rest)?;
        let (_, rest_point, rest_side) = parse_limit_target(&rest_target).ok()?;
        let same_point = rest_point == prev_point && rest_side == prev_side;
        // Free letter from either body.
        let mut free: Option<char> = None;
        for candidate in std::iter::once('x').chain('a'..='z') {
            if candidate == variable || candidate == rest_variable {
                continue;
            }
            if names_letter(&prev_body, candidate) || names_letter(&rest_body, candidate) {
                free = Some(candidate);
                break;
            }
        }
        let bodies = || {
            symbolic_counterexample(
                &prev_body,
                if same_point && rest_variable == variable { &rest_body } else { rest },
                prev_point,
            )
        };
        let mut open = false;
        let wrong = match free {
            Some(free) => {
                let park = |body: &str, variable: char| parse_var(&park_letter(body.trim(), free), variable).ok();
                let body = park(&prev_body, variable)?;
                let below = park(&rest_body, rest_variable)?;
                let (left, right) = (BiRat::from_expr(&body)?, BiRat::from_expr(&below)?);
                let cancels = |at: Rational| set_to_cancel(&body, |part| BiRat::from_expr(part).is_some_and(|part| pi_is_zero(&bi_eval(&part.num, at))));
                let factored = matches!(prev_point, LimitPoint::Finite(at) if cancels(at)) && !matches!(below, Expr::Div(..));
                match free_letter_step((&left, prev_point), (&right, rest_point), same_point, factored)? {
                    FreeStep::SameBody => None,
                    // A written `pi` is read as the parked letter too, so with
                    // one in it only the same body is sure.
                    FreeStep::SameLimit if prev_body.contains("pi") || rest_body.contains("pi") => return None,
                    FreeStep::SameLimit => None,
                    FreeStep::Open => {
                        open = true;
                        None
                    }
                    FreeStep::OtherBody => Some(bodies()),
                    FreeStep::OtherLimit(left, right) => {
                        let shown = |(num, den)| render_pi_rational(&num, &den, free);
                        Some(symbolic_counterexample(&shown(left), &shown(right), prev_point))
                    }
                }
            }
            None => {
                // No free letter: the bodies are held against each other in
                // the one letter, `t` as `x - 2` when `t -> 0` for `x -> 2`.
                let agree = || limits_agree((&prev_target, &prev_body), (&rest_target, &rest_body));
                let same_letter = same_point && rest_variable == variable;
                let body = parse_var(prev_body.trim(), variable).ok()?;
                let above = RationalFunction::from_expr(&body);
                let below = parse_var(rest_body.trim(), rest_variable).ok()?;
                let below = match (prev_point, rest_point) {
                    (LimitPoint::Finite(from), LimitPoint::Finite(to)) if from != to => {
                        let shift = Expr::Number(to.minus(from)?);
                        subst_x(&below, &Expr::Add(Box::new(Expr::X), Box::new(shift)))
                    }
                    _ => below,
                };
                let infinite = [prev_point, rest_point].iter().filter(|point| !matches!(point, LimitPoint::Finite(_))).count();
                match (above, RationalFunction::from_expr(&below)) {
                    (Ok(above), Ok(below)) if rational_functions_equal_pub(&above, &below) && infinite != 1 => None,
                    (Ok(above), Ok(written)) if infinite != 1 => {
                        if !agree()? {
                            Some(bodies())
                        } else {
                            let cancels = |at: Rational| {
                                set_to_cancel(&body, |part| matches!(RationalFunction::from_expr(part), Ok(part) if part.numerator.evaluate(at) == Some(Rational::ZERO)))
                            };
                            // Slopes written as a fraction, `(6+2h)/1`, are the rule.
                            let factored = matches!(prev_point, LimitPoint::Finite(at) if cancels(at)) && !matches!(below, Expr::Div(..));
                            match limit_rule(&above, &written, prev_point, factored) {
                                Some(false) if same_letter => Some(bodies()),
                                Some(true) => None,
                                _ if !below.names_x() => None,
                                _ => {
                                    open = true;
                                    None
                                }
                            }
                        }
                    }
                    _ if same_letter => return None,
                    _ => (!agree()?).then(bodies),
                }
            }
        };
        if wrong.is_some() {
            return Some(LimitPageStep {
                holds: false,
                counterexample: wrong,
            });
        }
        if rest_claimed.is_some() {
            // `= lim ... = value`: the value must be the limit too.
            let synthetic = rest.to_string();
            let claim = limit_claim(&synthetic).ok()?;
            if claim.actual != claim.claimed {
                return Some(LimitPageStep {
                    holds: false,
                    counterexample: Some(Counterexample::limit(
                        claim.actual,
                        claim.claimed,
                        claim.continuity,
                    )),
                });
            }
        }
        // The same letter on its way to another point is a slip more often
        // than a substitution.
        let moved = rest_variable == variable && !same_point;
        return Some(LimitPageStep {
            holds: !open && !moved,
            counterexample: None,
        });
    }
    // A following plain answer: the limit of the previous body, read
    // through the whole limit lane on a synthetic claim line.
    let synthetic = format!("lim_{{{prev_target}}} {prev_body} = {rest}");
    let claim = limit_claim(&synthetic).ok()?;
    let holds = claim.actual == claim.claimed;
    Some(LimitPageStep {
        holds,
        counterexample: (!holds).then(|| {
            Counterexample::limit(claim.actual, claim.claimed, claim.continuity)
        }),
    })
}

/// How a limit with a free letter goes on in the next one.
enum FreeStep {
    SameBody,
    SameLimit,
    /// Another body with the same limit, by no rule known here.
    Open,
    /// Not the body above, and no limit to excuse it.
    OtherBody,
    OtherLimit((PiCoeffs, PiCoeffs), (PiCoeffs, PiCoeffs)),
}

/// Judges a step between two bodies with a free letter. While the body above is
/// zero over zero the only ways on are the same body, its limit (`2x`) and
/// L'Hôpital's rule: another body is a slip even where the limit survives it.
/// Past that, one as long as the body above is a slip too, and any other is
/// left open. Towards another point or side, equal limits are enough. The
/// slopes of a body `factored` to cancel are as good a slip as a rule.
fn free_letter_step(
    (prev, from): (&BiRat, LimitPoint),
    (rest, to): (&BiRat, LimitPoint),
    same_point: bool,
    factored: bool,
) -> Option<FreeStep> {
    if same_point && prev.equal(rest)? {
        return Some(FreeStep::SameBody);
    }
    let (left, right) = match (prev.limit_toward(from), rest.limit_toward(to)) {
        (Some(left), Some(right)) => (left, right),
        (None, None) => return None,
        _ => return Some(FreeStep::OtherBody),
    };
    if pi_mul(&left.0, &right.1)? != pi_mul(&right.0, &left.1)? {
        return Some(FreeStep::OtherLimit(left, right));
    }
    let LimitPoint::Finite(at) = from else { return Some(FreeStep::SameLimit) };
    if !same_point || rest.as_parked().is_some() {
        return Some(FreeStep::SameLimit);
    }
    let undecided = |body: &BiRat| pi_is_zero(&bi_eval(&body.num, at)) && pi_is_zero(&bi_eval(&body.den, at));
    if undecided(prev) {
        let mut slopes = prev.quotient_of_slopes();
        while let Some(next) = slopes {
            if undecided(&next) == undecided(rest) && next.equal(rest) == Some(true) {
                return Some(if factored { FreeStep::Open } else { FreeStep::SameLimit });
            }
            slopes = if undecided(&next) { next.quotient_of_slopes() } else { None };
        }
        return Some(FreeStep::OtherBody);
    }
    let value = BiRat { num: vec![right.0], den: vec![right.1] };
    if value.equal(rest)? {
        return Some(FreeStep::SameLimit);
    }
    let long = |body: &BiRat| (body.num.len(), body.den.len());
    Some(if long(prev) == long(rest) { FreeStep::OtherBody } else { FreeStep::Open })
}

/// Whether a fraction shows the factor it cancels next: `h(6 + h)/h` or
/// `(6h + h^2)/h`, where a factor or every term on top is nought at the point.
fn set_to_cancel(body: &Expr, vanishes: impl Fn(&Expr) -> bool) -> bool {
    fn shows(top: &Expr, vanishes: &dyn Fn(&Expr) -> bool) -> bool {
        match top {
            Expr::Mul(a, b) => shows(a, vanishes) || shows(b, vanishes),
            Expr::Add(a, b) | Expr::Sub(a, b) => shows(a, vanishes) && shows(b, vanishes),
            Expr::Neg(a) | Expr::Pow(a, _) => shows(a, vanishes),
            _ => vanishes(top),
        }
    }
    matches!(body, Expr::Div(top, _) if matches!(**top, Expr::Mul(..) | Expr::Add(..) | Expr::Sub(..)) && shows(top, &vanishes))
}

/// Whether a rule leads from one body to another with the same limit:
/// L'Hôpital's, as often as it applies, or at infinity the leading terms.
/// `Some(false)` when the second is the first with a term written wrong: the
/// same denominator, once both are in lowest terms, under a numerator of the
/// same degree. `None` for any other way on, such as a factor already let go
/// to its value.
fn limit_rule(above: &RationalFunction, below: &RationalFunction, point: LimitPoint, factored: bool) -> Option<bool> {
    let ratio = |top: &Polynomial, bottom: &Polynomial| RationalFunction {
        numerator: top.clone(),
        denominator: bottom.clone(),
        exclusions: Vec::new(),
    };
    let undecided = |top: &Polynomial, bottom: &Polynomial| match point {
        LimitPoint::Finite(at) => [top, bottom].iter().all(|side| side.evaluate(at).is_some_and(|value| value.is_zero())),
        _ => !top.is_constant() && !bottom.is_constant(),
    };
    let (mut top, mut bottom) = (above.numerator.clone(), above.denominator.clone());
    while undecided(&top, &bottom) {
        (top, bottom) = (top.derivative().ok()?, bottom.derivative().ok()?);
        if bottom.is_zero() {
            break;
        }
        // Where the slopes no longer leave it undecided, neither does the
        // line that writes them: `(6h+2h^2)/h` is not the rule applied to
        // `(6h+h^2)/h`, though it comes to the same.
        let as_far = undecided(&top, &bottom) == undecided(&below.numerator, &below.denominator);
        if as_far && rational_functions_equal_pub(&ratio(&top, &bottom), below) {
            return (!factored).then_some(true);
        }
    }
    if !matches!(point, LimitPoint::Finite(_)) {
        let leading = |side: &Polynomial| Polynomial::monomial(side.degree()?, side.leading()).ok();
        let (first, last) = (leading(&above.numerator)?, leading(&above.denominator)?);
        // Written out as such: `(3x+2)/(3x+2)` is not what is left of
        // `3x/(3x+2)`, though both come to one.
        let alone = [&below.numerator, &below.denominator].iter().all(|side| {
            leading(side).is_some_and(|term| proportional(&term, side) == Ok(true))
        });
        let known = alone && rational_functions_equal_pub(&ratio(&first, &last), below);
        return known.then_some(true);
    }
    let lowest = |function: &RationalFunction| {
        let common = function.numerator.gcd_poly(&function.denominator).ok()?;
        Some((function.numerator.div_exact(&common).ok()?.degree(), function.denominator.div_exact(&common).ok()?))
    };
    let ((above_degree, above), (below_degree, below)) = (lowest(above)?, lowest(below)?);
    (above_degree == below_degree && proportional(&above, &below).ok()?).then_some(false)
}

/// Whether two limits, each written as its target and body, have the same
/// value. `None` when either one is unknown or does not exist (two limits
/// that do not exist are not the same step), or is a differently spelled
/// expression in a free letter.
fn limits_agree(left: (&str, &str), right: (&str, &str)) -> Option<bool> {
    let limit = |(target, body): (&str, &str)| {
        limit_claim(&format!("lim_{{{target}}} {body} = 0")).ok().map(|claim| claim.actual)
    };
    let (left, right) = (limit(left)?, limit(right)?);
    match (&left, &right) {
        (LimitValue::DoesNotExist, LimitValue::DoesNotExist) => None,
        (LimitValue::Symbolic(_), _) | (_, LimitValue::Symbolic(_)) if left != right => None,
        _ => Some(left == right),
    }
}

fn rational_functions_equal_pub(left: &RationalFunction, right: &RationalFunction) -> bool {
    // Numerators cross-multiply. Exclusions need not agree: a limit
    // step rewrites the body on a punctured neighbourhood of the
    // approach point, where equal rational functions agree, and a
    // cancelled factor's pole at the point itself is the point of
    // the step.
    match (
        left.numerator.mul(&right.denominator),
        right.numerator.mul(&left.denominator),
    ) {
        (Ok(left_cross), Ok(right_cross)) => {
            matches!(left_cross.sub(&right_cross), Ok(diff) if diff.is_zero())
        }
        _ => false,
    }
}

fn difference_quotient_limit(
    body: &str,
    written: &str,
    variable: char,
    point: LimitPoint,
) -> Option<Result<LimitClaim, StepError>> {
    if point != LimitPoint::Finite(Rational::ZERO) {
        return None;
    }
    // The free letter is the one the written answer uses: try `x` first,
    // then every other letter except the approach letter.
    let mut free_letter: Option<char> = None;
    let mut claimed_expr: Option<Expr> = None;
    for candidate in std::iter::once('x').chain('a'..='z') {
        if candidate == variable {
            continue;
        }
        if let Ok(expr) = parse_var(written.trim(), candidate) {
            if expr.names_x() {
                free_letter = Some(candidate);
                claimed_expr = Some(expr);
                break;
            }
        }
    }
    let (free, claimed_expr) = match (free_letter, claimed_expr) {
        (Some(free), Some(expr)) => (free, expr),
        _ => {
            // A constant written answer names no free letter. Try `x`
            // first, then the body's own letters: the parked-body test
            // below refuses a letter the body does not use, and the red
            // side then needs an exact witness point.
            let mut found = None;
            for candidate in std::iter::once('x').chain('a'..='z') {
                if candidate == variable {
                    continue;
                }
                if park_letter(body.trim(), candidate) != body.trim() {
                    found = Some(candidate);
                    break;
                }
            }
            let candidate = found?;
            let expr = parse_var(written.trim(), candidate).ok()?;
            (candidate, expr)
        }
    };
    // Read the body with the free letter parked on `pi`, so the approach
    // letter is the one variable node and the free letter stays a
    // distinct constant atom the algebra can substitute back out.
    let parked = park_letter(body.trim(), free);
    if parked == body.trim() {
        return None;
    }
    // A bare `^pi` exponent does not parse; parenthesize it. This is
    // a text-only rewrite of the parked copy and changes no meaning.
    let parked: String = {
        let chars: Vec<char> = parked.chars().collect();
        let mut out = String::with_capacity(parked.len() + 4);
        let mut index = 0;
        while index < chars.len() {
            if chars[index] == '^'
                && chars.get(index + 1) == Some(&'p')
                && chars.get(index + 2) == Some(&'i')
                && !matches!(chars.get(index + 3), Some(c) if c.is_alphabetic() || *c == '(')
            {
                out.push_str("^(pi)");
                index += 3;
            } else {
                out.push(chars[index]);
                index += 1;
            }
        }
        out
    };
    let parked_expr = parse_var(&parked, variable).ok()?;
    // The body must be `(F(pi + h) - F(pi)) / h`, up to order and a
    // numeric denominator factor, with `F` read off the untouched term.
    let (diff, denom_scale) = match &parked_expr {
        Expr::Div(num, den) => {
            let scale = match den.as_ref() {
                Expr::X => 1_i64,
                Expr::Mul(coeff, other) if matches!(other.as_ref(), Expr::X) => match coeff.as_ref() {
                    Expr::Number(value) if value.denom() == 1 => {
                        i64::try_from(value.numer()).ok()?
                    }
                    _ => return None,
                },
                Expr::Mul(other, coeff) if matches!(other.as_ref(), Expr::X) => match coeff.as_ref() {
                    Expr::Number(value) if value.denom() == 1 => {
                        i64::try_from(value.numer()).ok()?
                    }
                    _ => return None,
                },
                _ => return None,
            };
            if scale == 0 {
                return None;
            }
            (num.as_ref(), scale)
        }
        _ => return None,
    };
    let (plain, sign) = match diff {
        Expr::Sub(a, b) => {
            let shifted_expr = Expr::Add(
                Box::new(Expr::Pi),
                Box::new(Expr::X),
            );
            let a_is_shift = replace_pi_with(b, &shifted_expr) == **a;
            let b_is_shift = replace_pi_with(a, &shifted_expr) == **b;
            if a_is_shift && !b_is_shift {
                (b.as_ref(), 1_i64)
            } else if b_is_shift && !a_is_shift {
                (a.as_ref(), -1_i64)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    // The function of the free letter, recovered by putting the variable
    // node back where `pi` was parked.
    let function = replace_pi_with(plain, &Expr::X);
    if !function.names_x() {
        return None;
    }
    let derivative = difference_function_derivative(&function)?;
    let derivative = if sign * denom_scale < 0 {
        Expr::Neg(Box::new(derivative))
    } else {
        derivative
    };
    let derivative = if denom_scale.abs() != 1 {
        Expr::Div(
            Box::new(derivative),
            Box::new(Expr::Number(Rational::from_int(
                denom_scale.abs() as i128,
            ))),
        )
    } else {
        derivative
    };
    let actual_text = symbolic_limit_text(&derivative)?;
    let actual = LimitValue::Symbolic(LimitSymbolic::new(&actual_text)?);
    let continuity = Continuity::NotContinuousAt(Rational::ZERO);
    // Green needs a proved equality of the written answer with the
    // derivative; the stored claim is then the canonical text itself.
    let claimed_text = symbolic_limit_text(&claimed_expr)?;
    if provably_equal_exprs(&claimed_expr, &derivative) || claimed_text == actual_text {
        return Some(Ok(LimitClaim {
            actual,
            claimed: actual,
            continuity,
        }));
    }
    // Red needs an exact rational point in the free letter where the two
    // answers differ.
    let claimed = LimitValue::Symbolic(LimitSymbolic::new(&claimed_text)?);
    if difference_witness(&derivative, &claimed_expr) {
        return Some(Ok(LimitClaim {
            actual,
            claimed,
            continuity,
        }));
    }
    None
}

/// The derivative expression of a difference-quotient function: rational
/// functions through the rational derivative, a square root of a
/// rational function through `g' / (2 sqrt(g))`, and anything else the
/// symbolic differentiator reads exactly (sine, cosine, exponentials).
/// The quotient limit at the free letter is that derivative wherever
/// the function is differentiable there.
fn difference_function_derivative(function: &Expr) -> Option<Expr> {
    if let Ok(rational) = RationalFunction::from_expr(function) {
        let derivative = rational.derivative().ok()?;
        return Some(Expr::Div(
            Box::new(poly_term_expr(&derivative.numerator)),
            Box::new(poly_term_expr(&derivative.denominator)),
        ));
    }
    if let Expr::Sqrt(inner) = function {
        if let Ok(radicand_rational) = RationalFunction::from_expr(inner) {
            if let Ok(prime) = radicand_rational.derivative() {
                return Some(Expr::Div(
                    Box::new(Expr::Div(
                        Box::new(poly_term_expr(&prime.numerator)),
                        Box::new(poly_term_expr(&prime.denominator)),
                    )),
                    Box::new(Expr::Mul(
                        Box::new(Expr::Number(Rational::from_int(2))),
                        Box::new(Expr::Sqrt(Box::new(inner.as_ref().clone()))),
                    )),
                ));
            }
        }
    }
    diff_expr(function)
}

/// Whether two free-letter expressions are provably the same: equal as
/// rational functions, or the same folded product shape.
fn provably_equal_exprs(left: &Expr, right: &Expr) -> bool {
    if left == right {
        return true;
    }
    if let (Ok(a), Ok(b)) = (
        RationalFunction::from_expr(left),
        RationalFunction::from_expr(right),
    ) {
        if let (Ok(x), Ok(y)) = (a.numerator.mul(&b.denominator), b.numerator.mul(&a.denominator))
        {
            if x == y {
                return true;
            }
        }
    }
    // A sign-keeping flattening: the shared `flatten_mul` unwraps
    // `Neg` factors and would judge `-cos(x)` equal to `cos(x)`.
    fn flatten_signed<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
        match expr {
            Expr::Mul(left, right) => {
                flatten_signed(left, out);
                flatten_signed(right, out);
            }
            _ => out.push(expr),
        }
    }
    let shape = |expr: &Expr| -> Option<(Rational, Vec<String>)> {
        let mut factors: Vec<&Expr> = Vec::new();
        flatten_signed(expr, &mut factors);
        let mut scale = Rational::ONE;
        let mut names: Vec<String> = Vec::new();
        for factor in factors {
            match factor {
                Expr::Number(value) => scale = scale.times(*value)?,
                Expr::Neg(inner) => {
                    scale = scale.times(Rational::new(-1, 1)?)?;
                    names.push(format!("{inner:?}"));
                }
                Expr::Pow(base, 1) => names.push(format!("{base:?}")),
                Expr::Div(a, b) => {
                    names.push(format!("{a:?}/{b:?}"));
                }
                other => names.push(format!("{other:?}")),
            }
        }
        names.sort();
        Some((scale, names))
    };
    shape(left).is_some_and(|a| shape(right).is_some_and(|b| a == b))
}

/// An exact rational point in the free letter where a derivative value
/// and a written answer differ, both evaluated exactly there.
fn difference_witness(derivative: &Expr, claimed: &Expr) -> bool {
    for at in [0, 1, -1, 2, 3] {
        let value = Rational::from_int(i128::from(at));
        let replacement = Expr::Number(value);
        let actual = const_value(&subst_x(derivative, &replacement));
        let shown = const_value(&subst_x(claimed, &replacement));
        if let (Some(a), Some(b)) = (actual, shown) {
            if a.proved_ne(&b) {
                return true;
            }
        }
    }
    false
}

/// The exact value of a body at a finite point, when substitution and
/// exact constant evaluation decide it. Success here means every
/// operation is defined at the point, so the body is continuous there
/// and the value is the limit from either side.
fn eval_at_point(expr: &Expr, at: Rational) -> Option<ExactConst> {
    const_value(&subst_x(expr, &Expr::Number(at)))
}

/// The vanishing order, reduced value and side sign of a rational
/// function at a point. `None` on any overflow.
fn rf_order_at(
    function: &RationalFunction,
    at: Rational,
) -> Option<(Rational, Rational, i32)> {
    let numerator_power = multiplicity(&function.numerator, at).ok()?;
    let denominator_power = multiplicity(&function.denominator, at).ok()?;
    let linear = linear_factor(at).ok()?;
    let numerator = divide_repeatedly(&function.numerator, &linear, numerator_power).ok()?;
    let denominator =
        divide_repeatedly(&function.denominator, &linear, denominator_power).ok()?;
    let reduced = numerator
        .evaluate(at)?
        .over(denominator.evaluate(at)?)?;
    if reduced.is_zero() {
        return None;
    }
    let order = i64::try_from(numerator_power).ok()? - i64::try_from(denominator_power).ok()?;
    let _ = &reduced;
    Some((Rational::from_int(order as i128), reduced, 1))
}

/// Rewrites each absolute value to the branch its argument takes on one
/// side of a point. `None` when some argument's side sign is unproved.
fn rewrite_abs_for_side(expr: &Expr, at: Rational, from_right: bool) -> Option<Expr> {
    match expr {
        Expr::Abs(inner) => {
            let sign = abs_argument_sign(inner, at, from_right)?;
            let rewritten = rewrite_abs_for_side(inner, at, from_right)?;
            Some(match sign {
                0 => Expr::Number(Rational::ZERO),
                -1 => Expr::Neg(Box::new(rewritten)),
                _ => rewritten,
            })
        }
        Expr::X | Expr::Number(_) | Expr::E | Expr::Pi => Some(expr.clone()),
        Expr::Neg(inner) => Some(Expr::Neg(Box::new(rewrite_abs_for_side(
            inner, at, from_right,
        )?))),
        Expr::Add(a, b) => Some(Expr::Add(
            Box::new(rewrite_abs_for_side(a, at, from_right)?),
            Box::new(rewrite_abs_for_side(b, at, from_right)?),
        )),
        Expr::Sub(a, b) => Some(Expr::Sub(
            Box::new(rewrite_abs_for_side(a, at, from_right)?),
            Box::new(rewrite_abs_for_side(b, at, from_right)?),
        )),
        Expr::Mul(a, b) => Some(Expr::Mul(
            Box::new(rewrite_abs_for_side(a, at, from_right)?),
            Box::new(rewrite_abs_for_side(b, at, from_right)?),
        )),
        Expr::Div(a, b) => Some(Expr::Div(
            Box::new(rewrite_abs_for_side(a, at, from_right)?),
            Box::new(rewrite_abs_for_side(b, at, from_right)?),
        )),
        Expr::Pow(base, by) => Some(Expr::Pow(
            Box::new(rewrite_abs_for_side(base, at, from_right)?),
            *by,
        )),
        Expr::Exp(base, by) => Some(Expr::Exp(
            Box::new(rewrite_abs_for_side(base, at, from_right)?),
            Box::new(rewrite_abs_for_side(by, at, from_right)?),
        )),
        Expr::Log { base, arg } => Some(Expr::Log {
            base: Box::new(rewrite_abs_for_side(base, at, from_right)?),
            arg: Box::new(rewrite_abs_for_side(arg, at, from_right)?),
        }),
        Expr::Sqrt(inner) => Some(Expr::Sqrt(Box::new(rewrite_abs_for_side(
            inner, at, from_right,
        )?))),
        Expr::Sin(arg) => Some(Expr::Sin(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Cos(arg) => Some(Expr::Cos(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Tan(arg) => Some(Expr::Tan(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Sec(arg) => Some(Expr::Sec(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Csc(arg) => Some(Expr::Csc(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Cot(arg) => Some(Expr::Cot(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Asin(arg) => Some(Expr::Asin(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Acos(arg) => Some(Expr::Acos(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Atan(arg) => Some(Expr::Atan(Box::new(rewrite_abs_for_side(
            arg, at, from_right,
        )?))),
        Expr::Angle(inner, unit) => Some(Expr::Angle(
            Box::new(rewrite_abs_for_side(inner, at, from_right)?),
            *unit,
        )),
    }
}

/// The eventual sign of an absolute-value argument on one side of a
/// point, from its rational form or its exact value at the point.
fn abs_argument_sign(inner: &Expr, at: Rational, from_right: bool) -> Option<i32> {
    if let Ok(function) = RationalFunction::from_expr(inner) {
        if function.numerator.is_zero() {
            return Some(0);
        }
        let (order, reduced, _) = rf_order_at(&function, at)?;
        let mut sign = if reduced.numer() < 0 { -1 } else { 1 };
        if !from_right && order.denom() == 1 && order.numer() % 2 != 0 {
            sign = -sign;
        }
        return Some(sign);
    }
    match eval_at_point(inner, at)?.sign()? {
        // Zero at the point alone: `|sin(x)|` at `0` is not zero beside it,
        // so the sign is the one the argument has on this side.
        0 => fin_kind_sign(&fin_classify(inner, at, from_right)?),
        sign => Some(sign),
    }
}

fn radical_linear(expression: &Expr) -> Option<Polynomial> {
    let mut found: Option<Polynomial> = None;
    let mut stack = vec![expression];
    while let Some(node) = stack.pop() {
        match node {
            Expr::Sqrt(arg) => {
                if arg.has_special() {
                    return None;
                }
                let poly = Polynomial::from_expr(arg).ok()?;
                if poly.degree() != Some(1) {
                    return None;
                }
                match &found {
                    None => found = Some(poly),
                    Some(prev) if prev != &poly => return None,
                    Some(_) => {}
                }
            }
            Expr::Number(_) | Expr::X => {}
            Expr::Neg(arg) | Expr::Pow(arg, _) => stack.push(arg),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            _ => return None,
        }
    }
    found
}

/// The exact field element a radical body denotes. Every square-root node
/// contributes the one recognized radical; its radicand holds no division
/// by a variable, as the recognizer proved, so it introduces no domain
/// condition of its own beyond the radicand sign checked by the caller.
fn radical_build(expression: &Expr, lin: &Polynomial) -> Option<RadFrac> {
    match expression {
        Expr::Number(value) => Some(RadFrac::constant(*value)),
        Expr::X => Some(RadFrac {
            num: RadElem {
                re: Polynomial::variable(),
                im: Polynomial::constant(Rational::ZERO),
            },
            den: Polynomial::constant(Rational::ONE),
        }),
        Expr::Neg(arg) => radical_build(arg, lin)?.neg(),
        Expr::Add(a, b) => {
            let left = radical_build(a, lin)?;
            let right = radical_build(b, lin)?;
            left.add(&right, false)
        }
        Expr::Sub(a, b) => {
            let left = radical_build(a, lin)?;
            let right = radical_build(b, lin)?;
            left.add(&right, true)
        }
        Expr::Mul(a, b) => {
            let left = radical_build(a, lin)?;
            let right = radical_build(b, lin)?;
            left.mul(&right, lin)
        }
        Expr::Div(a, b) => {
            let num = radical_build(a, lin)?;
            let den = radical_build(b, lin)?;
            num.mul(&den.inverse(lin)?, lin)
        }
        Expr::Pow(base, by) => radical_build(base, lin)?.pow(*by, lin),
        Expr::Sqrt(_) => Some(RadFrac {
            num: RadElem {
                re: Polynomial::constant(Rational::ZERO),
                im: Polynomial::constant(Rational::ONE),
            },
            den: Polynomial::constant(Rational::ONE),
        }),
        _ => None,
    }
}

/// An exact value in `Q(sqrt(L(a)))`: a rational when the root is rational,
/// otherwise a pair `u + v·sqrt(L(a))` with rational parts.
#[derive(Clone, Copy, Debug)]
enum S0Val {
    Rat(Rational),
    Pair(Rational, Rational),
}

impl S0Val {
    fn constant(value: Rational, irrational: bool) -> Self {
        if irrational {
            S0Val::Pair(value, Rational::ZERO)
        } else {
            S0Val::Rat(value)
        }
    }

    fn is_zero(self) -> bool {
        match self {
            S0Val::Rat(v) => v.is_zero(),
            S0Val::Pair(u, v) => u.is_zero() && v.is_zero(),
        }
    }

    fn negated(self) -> Option<Self> {
        match self {
            S0Val::Rat(v) => Some(S0Val::Rat(v.negated()?)),
            S0Val::Pair(u, v) => Some(S0Val::Pair(u.negated()?, v.negated()?)),
        }
    }

    fn add(self, o: Self) -> Option<Self> {
        match (self, o) {
            (S0Val::Rat(a), S0Val::Rat(b)) => Some(S0Val::Rat(a.plus(b)?)),
            (S0Val::Pair(a, b), S0Val::Pair(c, d)) => {
                Some(S0Val::Pair(a.plus(c)?, b.plus(d)?))
            }
            _ => None,
        }
    }

    fn mul(self, o: Self, la: Rational) -> Option<Self> {
        match (self, o) {
            (S0Val::Rat(a), S0Val::Rat(b)) => Some(S0Val::Rat(a.times(b)?)),
            (S0Val::Pair(a, b), S0Val::Pair(c, d)) => Some(S0Val::Pair(
                a.times(c)?.plus(la.times(b.times(d)?)?)?,
                a.times(d)?.plus(b.times(c)?)?,
            )),
            _ => None,
        }
    }

    fn div(self, o: Self, la: Rational) -> Option<Self> {
        match (self, o) {
            (S0Val::Rat(a), S0Val::Rat(b)) => Some(S0Val::Rat(a.over(b)?)),
            (S0Val::Pair(a, b), S0Val::Pair(c, d)) => {
                let norm = c.times(c)?.minus(la.times(d.times(d)?)?)?;
                if norm.is_zero() {
                    return None;
                }
                Some(S0Val::Pair(
                    a.times(c)?.minus(la.times(b.times(d)?)?)?.over(norm)?,
                    b.times(c)?.minus(a.times(d)?)?.over(norm)?,
                ))
            }
            _ => None,
        }
    }

    /// The exact sign: negative, zero or positive. For a pair with parts of
    /// opposite sign the comparison is against the squared radical part,
    /// so no approximation enters.
    fn sign(self, la: Rational) -> Option<i32> {
        match self {
            S0Val::Rat(v) => Some(v.numer().signum() as i32),
            S0Val::Pair(u, v) => {
                if u.is_zero() && v.is_zero() {
                    return Some(0);
                }
                if u.is_zero() {
                    return Some(v.numer().signum() as i32);
                }
                if v.is_zero() {
                    return Some(u.numer().signum() as i32);
                }
                let (us, vs) = (u.numer().signum(), v.numer().signum());
                if us == vs {
                    return Some(us as i32);
                }
                let left = u.times(u)?;
                let right = la.times(v.times(v)?)?;
                let cmp = match left.minus(right)? {
                    c if c.numer() > 0 => 1,
                    c if c.numer() < 0 => -1,
                    _ => 0,
                };
                // `u + v·sqrt(la)` with `v` negative is positive exactly
                // when `u^2 > la·v^2`; with `u` negative the mirror holds.
                Some(if vs > 0 { -cmp } else { cmp })
            }
        }
    }
}

/// The exact value of the written body at the approach point, in
/// `Q(sqrt(L(a)))`, or `None` when it is undefined there: a written
/// denominator vanishes, a negative power meets zero, or `0^0` appears.
/// Every square root contributes the one recognized radical. This decides
/// the continuity note exactly as the written body stands.
fn radical_value_at(
    expression: &Expr,
    at: Rational,
    la: Rational,
    s0: S0Val,
) -> Option<S0Val> {
    let irrational = matches!(s0, S0Val::Pair(..));
    match expression {
        Expr::Number(v) => Some(S0Val::constant(*v, irrational)),
        Expr::X => Some(S0Val::constant(at, irrational)),
        Expr::Neg(arg) => radical_value_at(arg, at, la, s0)?.negated(),
        Expr::Add(a, b) => {
            let left = radical_value_at(a, at, la, s0)?;
            let right = radical_value_at(b, at, la, s0)?;
            left.add(right)
        }
        Expr::Sub(a, b) => {
            let left = radical_value_at(a, at, la, s0)?;
            let right = radical_value_at(b, at, la, s0)?.negated()?;
            left.add(right)
        }
        Expr::Mul(a, b) => {
            let left = radical_value_at(a, at, la, s0)?;
            let right = radical_value_at(b, at, la, s0)?;
            left.mul(right, la)
        }
        Expr::Div(a, b) => {
            let num = radical_value_at(a, at, la, s0)?;
            let den = radical_value_at(b, at, la, s0)?;
            if den.is_zero() {
                return None;
            }
            num.div(den, la)
        }
        Expr::Pow(base, by) => {
            let value = radical_value_at(base, at, la, s0)?;
            if by.unsigned_abs() > 64 {
                return None;
            }
            if *by == 0 {
                return (!value.is_zero())
                    .then(|| S0Val::constant(Rational::ONE, irrational));
            }
            if *by < 0 {
                if value.is_zero() {
                    return None;
                }
                let inv = S0Val::constant(Rational::ONE, irrational).div(value, la)?;
                let mut out = S0Val::constant(Rational::ONE, irrational);
                for _ in 0..by.unsigned_abs() {
                    out = out.mul(inv, la)?;
                }
                return Some(out);
            }
            let mut out = S0Val::constant(Rational::ONE, irrational);
            for _ in 0..*by {
                out = out.mul(value, la)?;
            }
            Some(out)
        }
        Expr::Sqrt(_) => Some(s0),
        _ => None,
    }
}

/// The value of one polynomial element at the approach point.
fn radical_elem_value(
    elem: &RadElem,
    at: Rational,
    root: Option<Rational>,
) -> Option<S0Val> {
    let re = elem.re.evaluate(at)?;
    let im = elem.im.evaluate(at)?;
    match root {
        Some(r) => Some(S0Val::Rat(re.plus(r.times(im)?)?)),
        None => Some(S0Val::Pair(re, im)),
    }
}

/// One exact division by `x - a` in `Q[x][s]`, returned as a numerator and
/// denominator element. When `sqrt(L(a)) = r` is rational and nonzero the
/// identity `(s - r)(s + r) = L(x) - L(a) = slope·(x - a)` does the work;
/// when the root is irrational a vanishing value forces both polynomial
/// parts to vanish at `a`, so both divide directly. The caller guarantees
/// the element value at `a` is zero.
fn radical_factor_once(
    elem: &RadElem,
    lin: &Polynomial,
    at: Rational,
    root: Option<Rational>,
) -> Option<(RadElem, RadElem)> {
    let linear = linear_factor(at).ok()?;
    let (re_quotient, re_rem) = elem.re.div_rem(&linear).ok()?;
    let (im_quotient, im_rem) = elem.im.div_rem(&linear).ok()?;
    let u0 = re_rem.coeff(0);
    let v0 = im_rem.coeff(0);
    match root {
        None => {
            if !u0.is_zero() || !v0.is_zero() {
                return None;
            }
            Some((
                RadElem {
                    re: re_quotient,
                    im: im_quotient,
                },
                RadElem::one(),
            ))
        }
        Some(r) => {
            if !u0.plus(r.times(v0)?)?.is_zero() {
                return None;
            }
            let slope = lin.coeff(1);
            let base = RadElem {
                re: re_quotient,
                im: im_quotient,
            };
            let unit = RadElem {
                re: Polynomial::constant(r),
                im: Polynomial::constant(Rational::ONE),
            };
            let mut numerator = base.mul(&unit, lin)?;
            let addend = Polynomial::constant(v0.times(slope)?);
            numerator.re = numerator.re.add(&addend).ok()?;
            Some((numerator, unit))
        }
    }
}

/// The order of vanishing at `a` of one numerator element, with its reduced
/// nonzero value there. Denominators introduced by factoring are units at
/// `a` in the nonzero-root cases, so the loop invariant is exact. Degrees
/// stay within the polynomial cap, which bounds the order.
fn radical_order(
    num: &RadElem,
    lin: &Polynomial,
    at: Rational,
    la: Rational,
    root: Option<Rational>,
) -> Option<(usize, S0Val)> {
    let mut cur_num = num.clone();
    let mut cur_den = RadElem::one();
    let mut order = 0usize;
    loop {
        if !radical_elem_value(&cur_num, at, root)?.is_zero() {
            break;
        }
        let (factored_num, factored_den) = radical_factor_once(&cur_num, lin, at, root)?;
        cur_den = factored_den.mul(&cur_den, lin)?;
        cur_num = factored_num;
        order += 1;
        if order > 32 {
            return None;
        }
    }
    let numerator_value = radical_elem_value(&cur_num, at, root)?;
    let denominator_value = radical_elem_value(&cur_den, at, root)?;
    if denominator_value.is_zero() {
        return None;
    }
    Some((order, numerator_value.div(denominator_value, la)?))
}

/// The order in `s` of one element when `L(a) = 0`, with its reduced
/// coefficient. Substituting `x - a = s^2 / slope` turns each polynomial
/// part into even or odd powers of `s`; the lowest nonzero Taylor
/// coefficient of either part gives the order and the coefficient.
fn radical_s_order(
    elem: &RadElem,
    lin: &Polynomial,
    at: Rational,
) -> Option<(usize, Rational)> {
    let slope = lin.coeff(1);
    let linear = linear_factor(at).ok()?;
    let mut best: Option<(usize, Rational)> = None;
    for (parity, poly) in [(0usize, &elem.re), (1usize, &elem.im)] {
        let mut current = poly.clone();
        for k in 0..=16usize {
            let (quotient, remainder) = current.div_rem(&linear).ok()?;
            let coeff = remainder.coeff(0);
            if !coeff.is_zero() {
                let order = 2 * k + parity;
                let value = coeff.over(slope.pow(k as i32)?)?;
                match best {
                    None => best = Some((order, value)),
                    Some((best_order, _)) if order < best_order => {
                        best = Some((order, value));
                    }
                    Some(_) => {}
                }
                break;
            }
            current = quotient;
            if current.is_zero() {
                break;
            }
        }
    }
    best
}

/// The infinite or DNE limit of a pole of the given order whose reduced
/// value has the given exact sign, from the required side.
fn pole_limit(sign: i32, power: usize, side: LimitSide) -> LimitValue {
    let infinite = |s: i32| {
        if s > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        }
    };
    let left_sign = if power.is_multiple_of(2) { sign } else { -sign };
    match side {
        LimitSide::Right => infinite(sign),
        LimitSide::Left => infinite(left_sign),
        LimitSide::Both => {
            if left_sign == sign {
                infinite(sign)
            } else {
                LimitValue::DoesNotExist
            }
        }
    }
}

/// The exact limit of a radical body at a finite rational point, when the
/// radicand is positive on the required side and the field valuation
/// decides. Anything unproven returns `None` and the caller stays grey.
fn radical_limit(
    expression: &Expr,
    at: Rational,
    side: LimitSide,
) -> Option<(LimitValue, Continuity)> {
    let lin = radical_linear(expression)?;
    let la = lin.evaluate(at)?;
    let slope = lin.coeff(1);
    if slope.is_zero() {
        return None;
    }
    let root_at = la.is_zero();
    let positive_side = match side {
        LimitSide::Both => la.numer() > 0,
        LimitSide::Right => la.numer() > 0 || (root_at && slope.numer() > 0),
        LimitSide::Left => la.numer() > 0 || (root_at && slope.numer() < 0),
    };
    if !positive_side {
        return None;
    }
    let form = radical_build(expression, &lin)?;
    let root = la.exact_sqrt();
    let s0 = match root {
        Some(r) => S0Val::Rat(r),
        None => S0Val::Pair(Rational::ZERO, Rational::ONE),
    };
    let continuity = if radical_value_at(expression, at, la, s0).is_some() {
        Continuity::ContinuousAt(at)
    } else {
        Continuity::NotContinuousAt(at)
    };
    if form.num.is_zero() {
        return Some((LimitValue::Finite(Rational::ZERO), continuity));
    }
    let value = if root_at {
        let (num_order, num_coeff) = radical_s_order(&form.num, &lin, at)?;
        let den_mult = multiplicity(&form.den, at).ok()?;
        let den_reduced =
            divide_repeatedly(&form.den, &linear_factor(at).ok()?, den_mult).ok()?;
        let den_const = den_reduced.evaluate(at)?;
        if den_const.is_zero() {
            return None;
        }
        let den_coeff = den_const.over(slope.pow(den_mult as i32)?)?;
        let den_order = 2 * den_mult;
        match num_order.cmp(&den_order) {
            std::cmp::Ordering::Greater => LimitValue::Finite(Rational::ZERO),
            std::cmp::Ordering::Equal => {
                LimitValue::Finite(num_coeff.over(den_coeff)?)
            }
            std::cmp::Ordering::Less => {
                let ratio = num_coeff.over(den_coeff)?;
                if ratio.is_zero() {
                    return None;
                }
                // `s` itself is positive wherever the body is defined, and
                // only that side was admitted, so the pole keeps the sign.
                if ratio.numer() > 0 {
                    LimitValue::PositiveInfinity
                } else {
                    LimitValue::NegativeInfinity
                }
            }
        }
    } else {
        let (num_order, num_value) = radical_order(&form.num, &lin, at, la, root)?;
        let den_order = multiplicity(&form.den, at).ok()?;
        let den_reduced =
            divide_repeatedly(&form.den, &linear_factor(at).ok()?, den_order).ok()?;
        let den_const = den_reduced.evaluate(at)?;
        if den_const.is_zero() {
            return None;
        }
        match num_order.cmp(&den_order) {
            std::cmp::Ordering::Greater => LimitValue::Finite(Rational::ZERO),
            std::cmp::Ordering::Equal => {
                let quotient = num_value.div(S0Val::constant(den_const, root.is_none()), la)?;
                match quotient {
                    S0Val::Rat(v) => LimitValue::Finite(v),
                    S0Val::Pair(u, v) if v.is_zero() => LimitValue::Finite(u),
                    S0Val::Pair(..) => return None,
                }
            }
            std::cmp::Ordering::Less => {
                let ratio_sign = num_value.sign(la)?;
                if ratio_sign == 0 {
                    return None;
                }
                let sign = ratio_sign * den_const.numer().signum() as i32;
                pole_limit(sign, den_order - num_order, side)
            }
        }
    };
    Some((value, continuity))
}

// ---------------------------------------------------------------------------
// Bounded L'Hôpital limits (CHK-37)
//
// For a written quotient `f / g` at a finite rational point where `f` and
// `g` both vanish exactly, one step replaces the limit by `lim f'/g'`,
// proved by the classical theorem only when `g'` has no zero in a punctured
// neighborhood. That precondition is decided from the exact canonical form
// of `g'` in the same family the derivative lane uses: a rational `g'` is
// zero-free near the point exactly when its numerator is not the zero
// polynomial (its zeros, like its poles, are isolated), and any other
// canonical form is zero-free near the point when it is defined at the
// point with a nonzero exact value, by continuity on the neighborhood
// where its finitely many rational denominators and domain factors stay
// nonzero. The limit of `f'/g'` is then taken by the existing exact lanes:
// the rational machinery when both derivatives are rational, exact
// evaluation at the point when the denominator derivative is nonzero
// there, and otherwise another bounded step. At most three steps are taken.
// An irrational or unproven derivative-quotient limit stays grey; a
// divergent claim is never manufactured from one. Canonical families are
// the derivative lane's own: rational, exp/log symbolic, trigonometric
// rational, and mixed forms, each with the derivative lane's exact
// evaluation at the point (trigonometric and mixed values are exact only
// at rational points that are special angles, in practice `x = 0`).
// ---------------------------------------------------------------------------

/// One canonical differentiable form, in the family the derivative lane
/// would use for the same written expression.
enum DiffForm {
    Rat(RationalFunction),
    Exp(Symbolic),
    Trig(RationalTrig),
    Mixed(MixedCanon),
}

impl DiffForm {
    /// The exact algebraic value at `at`, when the canonical form is
    /// defined there. `None` is a refusal, never an approximation.
    fn eval_at(&self, at: Rational) -> Option<Algebraic> {
        match self {
            DiffForm::Rat(f) => {
                if !rational_defined_at(f, at) {
                    return None;
                }
                exact_value(f, at).map(Algebraic::from_rat)
            }
            DiffForm::Exp(s) => symbolic_eval_defined(s, at).map(Algebraic::from_rat),
            DiffForm::Trig(t) => {
                if !at.is_zero() {
                    return None;
                }
                t.value_at(zero_angle()).ok().flatten()
            }
            DiffForm::Mixed(c) => {
                if !at.is_zero() {
                    return None;
                }
                mixed_canon_eval_zero(c)
            }
        }
    }

    fn derivative(&self) -> Option<DiffForm> {
        match self {
            DiffForm::Rat(f) => f.derivative().ok().map(DiffForm::Rat),
            DiffForm::Exp(s) => symbolic_derivative(s).ok().map(DiffForm::Exp),
            DiffForm::Trig(t) => t.derivative().ok().map(DiffForm::Trig),
            DiffForm::Mixed(c) => mixed_canon_derivative(c).ok().map(DiffForm::Mixed),
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            DiffForm::Rat(f) => f.numerator.is_zero(),
            DiffForm::Exp(s) => symbolic_is_zero(s),
            DiffForm::Trig(t) => t.numerator.is_zero(),
            DiffForm::Mixed(c) => mixed_canon_is_zero(c),
        }
    }

    /// The rational function the form denotes, when it is purely rational.
    fn as_rational(&self) -> Option<RationalFunction> {
        match self {
            DiffForm::Rat(f) => Some(f.clone()),
            DiffForm::Exp(s) => symbolic_as_rational(s),
            DiffForm::Trig(t) => trig_as_rational(t),
            DiffForm::Mixed(c) => mixed_canon_as_rational(c),
        }
    }

    /// Whether the form has no zero in some punctured neighborhood of
    /// `at`, decided exactly as the section note describes.
    fn nonzero_punctured(&self, at: Rational) -> bool {
        if self.is_zero() {
            return false;
        }
        if let Some(f) = self.as_rational() {
            return !f.numerator.is_zero() && !f.denominator.is_zero();
        }
        matches!(self.eval_at(at), Some(v) if !v.is_zero())
    }
}

/// Whether a rational function is defined at `at`: its denominator and
/// every exclusion polynomial are nonzero there.
fn rational_defined_at(f: &RationalFunction, at: Rational) -> bool {
    f.denominator
        .evaluate(at)
        .is_some_and(|v| !v.is_zero())
        && f.exclusions
            .iter()
            .all(|p| p.evaluate(at).is_some_and(|v| !v.is_zero()))
}

/// The zero angle, the one special angle a nonzero rational point in
/// radians can never equal.
fn zero_angle() -> TrigAngle {
    TrigAngle {
        turns: Rational::ZERO,
        unit: AngleUnit::Radians,
    }
}

/// The rational constant a trigonometric form denotes, when both its
/// numerator and denominator are rational constants.
fn trig_as_rational(t: &RationalTrig) -> Option<RationalFunction> {
    let numerator = trig_const_rational(&t.numerator)?;
    let denominator = trig_const_rational(&t.denominator)?;
    Some(RationalFunction::constant(numerator.over(denominator)?))
}

fn trig_const_rational(poly: &TrigPoly) -> Option<Rational> {
    if !poly.is_constant() {
        return None;
    }
    poly.a.first().copied().unwrap_or(Algebraic::ZERO).rational()
}

/// The canonical differentiable form of one written expression, routed
/// exactly as the derivative lane routes it. Unsupported forms return
/// `None` and stay grey.
fn diff_form_of(expression: &Expr) -> Option<DiffForm> {
    if needs_mixed_calculus(expression) {
        mixed_form_canon(expression).ok().map(DiffForm::Mixed)
    } else if expression.contains_trig() {
        trig_form(expression).ok().map(|form| DiffForm::Trig(form.value))
    } else if expression.has_exp_log() {
        symbolic_form(expression).ok().map(DiffForm::Exp)
    } else if expression.has_special() {
        None
    } else {
        RationalFunction::from_expr(expression).ok().map(DiffForm::Rat)
    }
}

/// Whether the written expression is defined at `at`, in its own family's
/// exact domain terms. For the trigonometric and mixed families the only
/// rational point with exact values is `x = 0`.
fn written_defined_at(form: &DiffForm, expression: &Expr, at: Rational) -> bool {
    match form {
        DiffForm::Rat(f) => rational_defined_at(f, at),
        DiffForm::Exp(_) => exp_written_defined_at(expression, at),
        DiffForm::Trig(_) => {
            if !at.is_zero() {
                return false;
            }
            let Ok(written) = trig_form(expression) else {
                return false;
            };
            let angle = zero_angle();
            written.poles.iter().all(|pole| {
                pole.poly()
                    .is_ok_and(|p| p.evaluate(angle).is_ok_and(|v| !v.is_zero()))
            })
        }
        DiffForm::Mixed(_) => at.is_zero() && mixed_written_defined_at_zero(expression),
    }
}

/// The exact limit of one written quotient by bounded L'Hôpital steps.
/// The body must be a quotient (an optional leading negation is exact
/// bookkeeping); both parts must be defined at the point and vanish there.
fn lhopital_limit(
    expression: &Expr,
    at: Rational,
    side: LimitSide,
) -> Option<(LimitValue, Continuity)> {
    let (numerator, denominator, negated) = match expression {
        Expr::Div(f, g) => (f.as_ref(), g.as_ref(), false),
        Expr::Neg(inner) => match &**inner {
            Expr::Div(f, g) => (f.as_ref(), g.as_ref(), true),
            _ => return None,
        },
        _ => return None,
    };
    let f = diff_form_of(numerator)?;
    let g = diff_form_of(denominator)?;
    if !written_defined_at(&f, numerator, at) || !written_defined_at(&g, denominator, at) {
        return None;
    }
    if !matches!(f.eval_at(at), Some(v) if v.is_zero()) {
        return None;
    }
    if !matches!(g.eval_at(at), Some(v) if v.is_zero()) {
        return None;
    }
    let value = lhopital_rec(&f, &g, at, side, 3)?;
    let value = if negated {
        negate_limit(value)?
    } else {
        value
    };
    // The written denominator vanishes at the point, so the body itself
    // is undefined there.
    Some((value, Continuity::NotContinuousAt(at)))
}

/// Negates an exact limit for a leading written negation. A finite value
/// whose negation overflows the exact rational range abstains (`None`,
/// grey) rather than fabricating a `DoesNotExist` verdict.
pub(super) fn negate_limit(value: LimitValue) -> Option<LimitValue> {
    match value {
        LimitValue::Finite(r) => r.negated().map(LimitValue::Finite),
        LimitValue::Constant(c) => c.neg().map(LimitValue::Constant),
        LimitValue::Symbolic(_) => None,
        LimitValue::PositiveInfinity => Some(LimitValue::NegativeInfinity),
        LimitValue::NegativeInfinity => Some(LimitValue::PositiveInfinity),
        LimitValue::DoesNotExist => Some(LimitValue::DoesNotExist),
    }
}

/// One bounded recursion: differentiate both parts, prove the denominator
/// derivative zero-free near the point, then decide `lim f'/g'` by the
/// rational machinery, by exact evaluation, or by a further step.
fn lhopital_rec(
    f: &DiffForm,
    g: &DiffForm,
    at: Rational,
    side: LimitSide,
    budget: u32,
) -> Option<LimitValue> {
    if budget == 0 {
        return None;
    }
    let fp = f.derivative()?;
    let gp = g.derivative()?;
    if !gp.nonzero_punctured(at) {
        return None;
    }
    if let (Some(fr), Some(gr)) = (fp.as_rational(), gp.as_rational()) {
        if let Ok(quotient) = fr.div(&gr) {
            if let Ok((value, _)) = evaluate_limit(&quotient, LimitPoint::Finite(at), side) {
                return Some(value);
            }
        }
        return None;
    }
    match (fp.eval_at(at), gp.eval_at(at)) {
        (Some(x), Some(y)) if !y.is_zero() => {
            x.div(y)?.rational().map(LimitValue::Finite)
        }
        (Some(x), Some(y)) if x.is_zero() && y.is_zero() => {
            lhopital_rec(&fp, &gp, at, side, budget - 1)
        }
        _ => None,
    }
}
/// The direct trigonometric heads for limit classification.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LimitTrigFn {
    Sin,
    Cos,
    Tan,
    Sec,
    Csc,
    Cot,
}

impl LimitTrigFn {
    fn bounded_oscillation(self) -> bool {
        matches!(self, LimitTrigFn::Sin | LimitTrigFn::Cos)
    }

    fn at_rational(self, value: Rational) -> Expr {
        let arg = Box::new(Expr::Number(value));
        match self {
            LimitTrigFn::Sin => Expr::Sin(arg),
            LimitTrigFn::Cos => Expr::Cos(arg),
            LimitTrigFn::Tan => Expr::Tan(arg),
            LimitTrigFn::Sec => Expr::Sec(arg),
            LimitTrigFn::Csc => Expr::Csc(arg),
            LimitTrigFn::Cot => Expr::Cot(arg),
        }
    }
}

/// Flattens a product form into signed factors: `sign` is `+1` for
/// numerator factors and `-1` for denominator factors, and `negated`
/// records an odd number of leading negations as one `-1` factor.
fn collect_sign_factors<'a>(
    expr: &'a Expr,
    sign: i64,
    negated: &mut bool,
    out: &mut Vec<(i64, &'a Expr)>,
) {
    match expr {
        Expr::Mul(a, b) => {
            collect_sign_factors(a, sign, negated, out);
            collect_sign_factors(b, sign, negated, out);
        }
        Expr::Div(a, b) => {
            collect_sign_factors(a, sign, negated, out);
            collect_sign_factors(b, -sign, negated, out);
        }
        Expr::Neg(inner) => {
            *negated = !*negated;
            collect_sign_factors(inner, sign, negated, out);
        }
        other => out.push((sign, other)),
    }
}

fn collect_product(expr: &Expr) -> (bool, Vec<(i64, &Expr)>) {
    let mut negated = false;
    let mut out = Vec::new();
    collect_sign_factors(expr, 1, &mut negated, &mut out);
    (negated, out)
}

/// How one factor grows at an infinite end.
#[derive(Clone)]
enum InfKind {
    Const(ExactConst),
    Zero,
    Power {
        exp: Rational,
        coeff: ExactConst,
        sign: i32,
    },
    Log {
        m: i64,
        d: Rational,
        sign: i32,
    },
    Exp {
        group: InfExpGroup,
        poly: Polynomial,
        sign: i32,
    },
    Osc {
        bounded: bool,
    },
}

#[derive(Clone, PartialEq, Eq)]
enum InfExpGroup {
    E,
    Base(Rational),
}

fn inf_negate(kind: InfKind) -> Option<InfKind> {
    Some(match kind {
        InfKind::Const(value) => InfKind::Const(value.neg()?),
        InfKind::Zero => InfKind::Zero,
        InfKind::Power { exp, coeff, sign } => InfKind::Power {
            exp,
            coeff: coeff.neg()?,
            sign: -sign,
        },
        InfKind::Log { m, d, sign } => InfKind::Log { m, d, sign: -sign },
        InfKind::Exp { group, poly, sign } => InfKind::Exp {
            group,
            poly,
            sign: -sign,
        },
        InfKind::Osc { bounded } => InfKind::Osc { bounded },
    })
}

fn inf_invert(kind: InfKind) -> Option<InfKind> {
    Some(match kind {
        InfKind::Const(value) => InfKind::Const(ExactConst::rational(Rational::ONE).div(&value)?),
        InfKind::Zero => return None,
        InfKind::Power { exp, coeff, sign } => InfKind::Power {
            exp: exp.negated()?,
            coeff: ExactConst::rational(Rational::ONE).div(&coeff)?,
            sign,
        },
        InfKind::Log { m, d, sign } => InfKind::Log { m: -m, d, sign },
        InfKind::Exp { group, poly, sign } => InfKind::Exp {
            group,
            poly: poly.mul(&Polynomial::constant(Rational::new(-1, 1)?)).ok()?,
            sign,
        },
        InfKind::Osc { bounded } => InfKind::Osc { bounded },
    })
}

fn inf_kind_sign(kind: &InfKind) -> Option<i32> {
    match kind {
        InfKind::Const(value) => value.sign(),
        InfKind::Zero => Some(0),
        InfKind::Power { sign, .. } => Some(*sign),
        InfKind::Log { sign, .. } => Some(*sign),
        InfKind::Exp { sign, .. } => Some(*sign),
        InfKind::Osc { .. } => None,
    }
}

fn inf_const_exp(group: &InfExpGroup, power: Rational) -> Option<ExactConst> {
    match group {
        InfExpGroup::E => ExactConst::euler_pow(power),
        InfExpGroup::Base(base) => ExactConst::pow_of(*base, power),
    }
}

/// The growth of one factor at `x -> +inf` (`positive_end`) or
/// `x -> -inf`. Only the shapes named here are classified; anything
/// else is refused rather than guessed.
fn inf_classify(expr: &Expr, positive_end: bool) -> Option<InfKind> {
    match expr {
        Expr::Number(value) => {
            if value.is_zero() {
                Some(InfKind::Zero)
            } else {
                Some(InfKind::Const(ExactConst::rational(*value)))
            }
        }
        Expr::Neg(inner) => inf_classify(inner, positive_end).and_then(inf_negate),
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            inf_log_factor(arg, positive_end)
        }
        Expr::Pow(base, by) => {
            let kind = inf_classify(base, positive_end)?;
            if *by == 0 {
                return match kind {
                    InfKind::Zero => None,
                    _ => Some(InfKind::Const(ExactConst::rational(Rational::ONE))),
                };
            }
            inf_scale_power(kind, *by)
        }
        Expr::Exp(base, by) => match base.as_ref() {
            Expr::E => inf_exp_factor(&InfExpGroup::E, by, positive_end),
            Expr::Number(value) if value.numer() > 0 => {
                if *value == Rational::ONE {
                    Some(InfKind::Const(ExactConst::rational(Rational::ONE)))
                } else {
                    inf_exp_factor(&InfExpGroup::Base(*value), by, positive_end)
                }
            }
            _ => {
                // A fractional power `g^r` with a written exponent.
                let exponent = const_value(by)?.as_rational()?;
                inf_fractional_power(base, exponent, positive_end)
            }
        },
        Expr::Sqrt(inner) => inf_fractional_power(inner, Rational::new(1, 2)?, positive_end),
        Expr::Sin(arg) => inf_trig_factor(LimitTrigFn::Sin, arg, positive_end),
        Expr::Cos(arg) => inf_trig_factor(LimitTrigFn::Cos, arg, positive_end),
        Expr::Tan(arg) => inf_trig_factor(LimitTrigFn::Tan, arg, positive_end),
        Expr::Sec(arg) => inf_trig_factor(LimitTrigFn::Sec, arg, positive_end),
        Expr::Csc(arg) => inf_trig_factor(LimitTrigFn::Csc, arg, positive_end),
        Expr::Cot(arg) => inf_trig_factor(LimitTrigFn::Cot, arg, positive_end),
        Expr::Abs(inner) => {
            let kind = inf_classify(inner, positive_end)?;
            Some(match kind {
                InfKind::Zero => InfKind::Zero,
                InfKind::Const(value) => InfKind::Const(match value.sign() {
                    Some(-1) => value.neg()?,
                    Some(1) | Some(0) => value,
                    _ => return None,
                }),
                InfKind::Power { exp, coeff, .. } => {
                    let coeff = match coeff.sign() {
                        Some(-1) => coeff.neg()?,
                        Some(1) => coeff,
                        _ => return None,
                    };
                    InfKind::Power {
                        exp,
                        coeff,
                        sign: 1,
                    }
                }
                InfKind::Log { m, d, .. } => InfKind::Log { m, d, sign: 1 },
                InfKind::Exp { group, poly, .. } => InfKind::Exp {
                    group,
                    poly,
                    sign: 1,
                },
                InfKind::Osc { bounded } => InfKind::Osc { bounded },
            })
        }
        Expr::Atan(arg) => inf_atan_factor(arg, positive_end),
        Expr::Asin(arg) => inf_asin_factor(arg, positive_end, true),
        Expr::Acos(arg) => inf_asin_factor(arg, positive_end, false),
        _ => {
            inf_rational(&RationalFunction::from_expr(expr).ok()?, positive_end)
        }
    }
}

fn inf_rational(function: &RationalFunction, positive_end: bool) -> Option<InfKind> {
    if function.numerator.is_zero() {
        return Some(InfKind::Zero);
    }
    let num_deg = function.numerator.degree().unwrap_or(0);
    let den_deg = function.denominator.degree().unwrap_or(0);
    let diff = i64::try_from(num_deg).ok()? - i64::try_from(den_deg).ok()?;
    let ratio = function
        .numerator
        .leading()
        .over(function.denominator.leading())?;
    let mut sign = if ratio.numer() < 0 { -1 } else { 1 };
    if !positive_end && diff % 2 != 0 {
        sign = -sign;
    }
    // Against `|x|`, not `x`: a root further out is a power of
    // `|x|`, and the two have to cancel with the right sign.
    let size = if ratio.numer() < 0 { ratio.negated()? } else { ratio };
    Some(InfKind::Power {
        exp: Rational::from_int(diff as i128),
        coeff: ExactConst::rational(if sign < 0 { size.negated()? } else { size }),
        sign,
    })
}

fn inf_scale_power(kind: InfKind, by: i32) -> Option<InfKind> {
    let odd = by.rem_euclid(2) == 1;
    Some(match kind {
        InfKind::Zero => {
            if by > 0 {
                InfKind::Zero
            } else {
                return None;
            }
        }
        InfKind::Const(value) => InfKind::Const(value.pow_int(by)?),
        InfKind::Power { exp, coeff, sign } => InfKind::Power {
            exp: exp.times(Rational::from_int(i128::from(by)))?,
            coeff: coeff.pow_int(by)?,
            sign: if odd { sign } else { 1 },
        },
        InfKind::Log { m, d, sign } => InfKind::Log {
            m: m.checked_mul(i64::from(by))?,
            d,
            sign: if odd { sign } else { 1 },
        },
        InfKind::Exp { group, poly, sign } => InfKind::Exp {
            group,
            poly: poly
                .mul(&Polynomial::constant(Rational::from_int(i128::from(by))))
                .ok()?,
            sign: if odd { sign } else { 1 },
        },
        InfKind::Osc { bounded } => InfKind::Osc { bounded },
    })
}

fn inf_log_factor(arg: &Expr, positive_end: bool) -> Option<InfKind> {
    if let Expr::Exp(base, by) = arg {
        if matches!(base.as_ref(), Expr::E) {
            // `ln(e^h)` is `h` itself.
            return inf_classify(by, positive_end);
        }
    }
    match inf_classify(arg, positive_end)? {
        InfKind::Power { exp: d, coeff, sign } if sign > 0 => {
            if d.is_zero() {
                let q = coeff.as_rational()?;
                if q.numer() <= 0 {
                    return None;
                }
                if q == Rational::ONE {
                    // `ln g ~ g - 1` as `g` tends to one, for rational `g`.
                    let function = RationalFunction::from_expr(arg).ok()?;
                    let one = RationalFunction::constant(Rational::ONE);
                    return inf_rational(&function.add(&one, true).ok()?, positive_end);
                }
                Some(InfKind::Const(const_value(&Expr::Log {
                    base: Box::new(Expr::E),
                    arg: Box::new(Expr::Number(q)),
                })?))
            } else if d.numer() > 0 {
                Some(InfKind::Log {
                    m: 1,
                    d,
                    sign: 1,
                })
            } else {
                Some(InfKind::Log {
                    m: 1,
                    d,
                    sign: -1,
                })
            }
        }
        InfKind::Const(value) => {
            let q = value.as_rational()?;
            if q.numer() <= 0 {
                return None;
            }
            Some(InfKind::Const(const_value(&Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(Expr::Number(q)),
            })?))
        }
        _ => None,
    }
}

fn inf_exp_factor(
    group: &InfExpGroup,
    by: &Expr,
    positive_end: bool,
) -> Option<InfKind> {
    if let Ok(poly) = Polynomial::from_expr(by) {
        if poly.is_zero() {
            return Some(InfKind::Const(ExactConst::rational(Rational::ONE)));
        }
        return Some(InfKind::Exp {
            group: group.clone(),
            poly,
            sign: 1,
        });
    }
    match inf_classify(by, positive_end)? {
        InfKind::Power { exp: d, coeff, .. } => {
            if d.numer() < 0 {
                Some(InfKind::Const(ExactConst::rational(Rational::ONE)))
            } else if d.is_zero() {
                Some(InfKind::Const(inf_const_exp(
                    group,
                    coeff.as_rational()?,
                )?))
            } else {
                None
            }
        }
        InfKind::Const(value) => Some(InfKind::Const(inf_const_exp(
            group,
            value.as_rational()?,
        )?)),
        InfKind::Zero => Some(InfKind::Const(ExactConst::rational(Rational::ONE))),
        _ => None,
    }
}

fn inf_fractional_power(base: &Expr, power: Rational, positive_end: bool) -> Option<InfKind> {
    match inf_classify(base, positive_end)? {
        InfKind::Zero => {
            if power.numer() > 0 {
                Some(InfKind::Zero)
            } else {
                None
            }
        }
        InfKind::Const(value) => {
            let q = value.as_rational()?;
            if q.numer() <= 0 {
                return None;
            }
            Some(InfKind::Const(ExactConst::pow_of(q, power)?))
        }
        InfKind::Power { exp: d, coeff, sign } => {
            if sign < 0 {
                return None;
            }
            let q = coeff.as_rational()?;
            if q.numer() <= 0 {
                return None;
            }
            Some(InfKind::Power {
                exp: d.times(power)?,
                coeff: ExactConst::pow_of(q, power)?,
                sign: 1,
            })
        }
        InfKind::Exp { group, poly, sign } => {
            if sign < 0 {
                return None;
            }
            Some(InfKind::Exp {
                group,
                poly: poly.mul(&Polynomial::constant(power)).ok()?,
                sign: 1,
            })
        }
        _ => None,
    }
}

fn inf_trig_factor(head: LimitTrigFn, arg: &Expr, positive_end: bool) -> Option<InfKind> {
    match inf_classify(arg, positive_end)? {
        InfKind::Zero => Some(match head {
            LimitTrigFn::Sin | LimitTrigFn::Tan => InfKind::Zero,
            LimitTrigFn::Cos | LimitTrigFn::Sec => {
                InfKind::Const(ExactConst::rational(Rational::ONE))
            }
            LimitTrigFn::Csc | LimitTrigFn::Cot => return None,
        }),
        InfKind::Const(value) => {
            let q = value.as_rational()?;
            const_value(&head.at_rational(q)).map(InfKind::Const)
        }
        InfKind::Power { exp: d, coeff, sign } => {
            if d.numer() > 0 {
                Some(InfKind::Osc {
                    bounded: head.bounded_oscillation(),
                })
            } else if d.is_zero() {
                let q = coeff.as_rational()?;
                const_value(&head.at_rational(q)).map(InfKind::Const)
            } else {
                Some(match head {
                    LimitTrigFn::Sin | LimitTrigFn::Tan => InfKind::Power {
                        exp: d,
                        coeff,
                        sign,
                    },
                    LimitTrigFn::Cos | LimitTrigFn::Sec => {
                        InfKind::Const(ExactConst::rational(Rational::ONE))
                    }
                    LimitTrigFn::Csc | LimitTrigFn::Cot => InfKind::Power {
                        exp: d.negated()?,
                        coeff: ExactConst::rational(Rational::ONE).div(&coeff)?,
                        sign,
                    },
                })
            }
        }
        InfKind::Exp { .. } | InfKind::Log { .. } => Some(InfKind::Osc {
            bounded: head.bounded_oscillation(),
        }),
        InfKind::Osc { .. } => Some(InfKind::Osc {
            bounded: head.bounded_oscillation(),
        }),
    }
}

fn inf_atan_factor(arg: &Expr, positive_end: bool) -> Option<InfKind> {
    match inf_classify(arg, positive_end)? {
        InfKind::Power {
            exp: d,
            coeff: _,
            sign,
        } if d.numer() > 0 => {
            let half = ExactConst::pi().scale(Rational::new(1, 2)?)?;
            Some(InfKind::Const(if sign > 0 {
                half
            } else {
                half.neg()?
            }))
        }
        InfKind::Power { exp: d, coeff, sign } if d.numer() < 0 => {
            Some(InfKind::Power {
                exp: d,
                coeff,
                sign,
            })
        }
        InfKind::Power { coeff, .. } => {
            let q = coeff.as_rational()?;
            const_value(&Expr::Atan(Box::new(Expr::Number(q)))).map(InfKind::Const)
        }
        InfKind::Const(value) => {
            let q = value.as_rational()?;
            const_value(&Expr::Atan(Box::new(Expr::Number(q)))).map(InfKind::Const)
        }
        InfKind::Zero => Some(InfKind::Zero),
        _ => None,
    }
}

/// Whether an inverse sine or cosine is defined on the way to `arg = q`.
/// Its domain ends at `1` and `-1`, so there the argument has to come from
/// inside: `1 - q*arg` positive by `sign_near`, or an argument that never
/// leaves, as a sine or cosine.
fn within_unit(arg: &Expr, q: Rational, sign_near: impl Fn(&Expr) -> Option<i32>) -> bool {
    if q.numer().abs() != q.denom() {
        return q.numer().abs() < q.denom();
    }
    let gap = Expr::Sub(
        Box::new(Expr::Number(Rational::ONE)),
        Box::new(Expr::Mul(Box::new(Expr::Number(q)), Box::new(arg.clone()))),
    );
    unit_bounded_factor(arg) || sign_near(&gap).is_some_and(|sign| sign >= 0)
}

fn inf_asin_factor(arg: &Expr, positive_end: bool, sine: bool) -> Option<InfKind> {
    match inf_classify(arg, positive_end)? {
        InfKind::Power { exp: d, coeff, sign } if d.numer() < 0 => {
            if sine {
                Some(InfKind::Power {
                    exp: d,
                    coeff,
                    sign,
                })
            } else {
                let half = ExactConst::pi().scale(Rational::new(1, 2)?)?;
                Some(InfKind::Const(half))
            }
        }
        InfKind::Power { coeff, .. } => {
            let q = coeff.as_rational()?;
            if !within_unit(arg, q, |gap| inf_kind_sign(&inf_classify(gap, positive_end)?)) {
                return None;
            }
            let expr = if sine {
                Expr::Asin(Box::new(Expr::Number(q)))
            } else {
                Expr::Acos(Box::new(Expr::Number(q)))
            };
            const_value(&expr).map(InfKind::Const)
        }
        InfKind::Const(value) => {
            let q = value.as_rational()?;
            if !within_unit(arg, q, |gap| inf_kind_sign(&inf_classify(gap, positive_end)?)) {
                return None;
            }
            let expr = if sine {
                Expr::Asin(Box::new(Expr::Number(q)))
            } else {
                Expr::Acos(Box::new(Expr::Number(q)))
            };
            const_value(&expr).map(InfKind::Const)
        }
        InfKind::Zero => {
            if sine {
                Some(InfKind::Zero)
            } else {
                ExactConst::pi()
                    .scale(Rational::new(1, 2)?)
                    .map(InfKind::Const)
            }
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PolyEnd {
    ToInf,
    ToNegInf,
    Const(Rational),
}

fn poly_end_behavior(poly: &Polynomial, positive_end: bool) -> PolyEnd {
    match poly.degree() {
        None => PolyEnd::Const(Rational::ZERO),
        Some(0) => PolyEnd::Const(poly.coeff(0)),
        Some(deg) => {
            let mut sign = if poly.leading().numer() < 0 { -1 } else { 1 };
            if !positive_end && deg % 2 == 1 {
                sign = -sign;
            }
            if sign > 0 {
                PolyEnd::ToInf
            } else {
                PolyEnd::ToNegInf
            }
        }
    }
}

/// The one exponential limit `e^(a*b)` for `(1 + a/x)^(b*x)` written in
/// either factor order, at either infinite end.
fn euler_pattern_limit(expr: &Expr) -> Option<LimitValue> {
    let Expr::Exp(base, expo) = expr else {
        return None;
    };
    let inner = |e: &Expr| -> Option<Rational> {
        let Expr::Div(num, den) = e else { return None };
        let Expr::Number(a) = num.as_ref() else {
            return None;
        };
        if matches!(den.as_ref(), Expr::X) {
            Some(*a)
        } else {
            None
        }
    };
    let a = match base.as_ref() {
        Expr::Add(one, frac) => {
            if !matches!(one.as_ref(), Expr::Number(v) if *v == Rational::ONE) {
                return None;
            }
            inner(frac)?
        }
        Expr::Sub(one, frac) => {
            if !matches!(one.as_ref(), Expr::Number(v) if *v == Rational::ONE) {
                return None;
            }
            inner(frac)?.negated()?
        }
        _ => return None,
    };
    let exponent = RationalFunction::from_expr(expo).ok()?;
    if exponent.denominator.degree().unwrap_or(0) != 0
        || exponent.numerator.degree() != Some(1)
    {
        return None;
    }
    let b = exponent
        .numerator
        .leading()
        .over(exponent.denominator.leading())?;
    let product = a.times(b)?;
    if product.is_zero() {
        return Some(LimitValue::Finite(Rational::ONE));
    }
    Some(LimitValue::Constant(ExactConst::euler_pow(product)?))
}

/// The limit at an infinite end by proved growth ordering: exponentials
/// over powers over logarithms, with the sign read factor by factor.
fn infinity_limit_value(expr: &Expr, positive_end: bool) -> Option<LimitValue> {
    if let Some(value) = euler_pattern_limit(expr) {
        return Some(value);
    }
    let (negated, factors) = collect_product(expr);
    let mut kinds: Vec<InfKind> = Vec::new();
    let mut numerator_zero = false;
    for (sign, factor) in factors {
        let mut kind = inf_classify(factor, positive_end)?;
        if sign < 0 {
            kind = inf_invert(kind)?;
        }
        if matches!(kind, InfKind::Zero) {
            if sign < 0 {
                return None;
            }
            numerator_zero = true;
        }
        kinds.push(kind);
    }
    if negated {
        kinds.push(InfKind::Const(ExactConst::rational(Rational::new(-1, 1)?)));
    }
    if numerator_zero {
        return Some(LimitValue::Finite(Rational::ZERO));
    }
    // A constant zero is only the value a factor tends to (`acos(1 - 1/x)`),
    // at a rate nobody worked out: it settles the product against bounded
    // factors, and nothing against a growing one.
    if kinds.iter().any(|k| matches!(k, InfKind::Const(value) if value.is_zero())) {
        let bounded = kinds.iter().all(|k| match k {
            InfKind::Const(_) | InfKind::Zero => true,
            InfKind::Power { exp, .. } => exp.numer() <= 0,
            InfKind::Log { m, .. } => *m <= 0,
            InfKind::Osc { bounded } => *bounded,
            InfKind::Exp { .. } => false,
        });
        return bounded.then_some(LimitValue::Finite(Rational::ZERO));
    }
    let has_unbounded_osc = kinds
        .iter()
        .any(|k| matches!(k, InfKind::Osc { bounded: false }));
    let has_any_osc = kinds.iter().any(|k| matches!(k, InfKind::Osc { .. }));

    // The exponential factors combine into one exponent polynomial.
    let mut exp_group: Option<InfExpGroup> = None;
    let mut exp_poly = Polynomial::constant(Rational::ZERO);
    let mut exp_sign_product = 1_i32;
    for kind in &kinds {
        if let InfKind::Exp { group, poly, sign } = kind {
            match &exp_group {
                None => exp_group = Some(group.clone()),
                Some(existing) if existing == group => {}
                Some(_) => return None,
            }
            exp_poly = exp_poly.add(poly).ok()?;
            exp_sign_product *= *sign;
        }
    }
    let mut const_product = ExactConst::rational(Rational::ONE);
    let mut sign_product = 1_i32;
    for kind in &kinds {
        match kind {
            InfKind::Exp { .. } => {}
            InfKind::Osc { .. } => {}
            _ => {
                sign_product = sign_product.checked_mul(inf_kind_sign(kind)?)?;
            }
        }
    }
    if let Some(group) = &exp_group {
        match poly_end_behavior(&exp_poly, positive_end) {
            PolyEnd::ToInf | PolyEnd::ToNegInf => {
                let to_inf = match (group, poly_end_behavior(&exp_poly, positive_end)) {
                    (InfExpGroup::E, PolyEnd::ToInf) => true,
                    (InfExpGroup::E, PolyEnd::ToNegInf) => false,
                    (InfExpGroup::Base(base), PolyEnd::ToInf) => base.numer() > base.denom(),
                    (InfExpGroup::Base(base), PolyEnd::ToNegInf) => base.numer() < base.denom(),
                    _ => unreachable!(),
                };
                if to_inf {
                    if has_any_osc {
                        return None;
                    }
                    let sign = exp_sign_product.checked_mul(sign_product)?;
                    return Some(if sign > 0 {
                        LimitValue::PositiveInfinity
                    } else {
                        LimitValue::NegativeInfinity
                    });
                }
                if has_unbounded_osc {
                    return None;
                }
                return Some(LimitValue::Finite(Rational::ZERO));
            }
            PolyEnd::Const(power) => {
                let mut value = inf_const_exp(group, power)?;
                if exp_sign_product < 0 {
                    value = value.neg()?;
                }
                const_product = const_product.mul(&value)?;
                sign_product = sign_product.checked_mul(value.sign()?)?;
            }
        }
    }

    let mut total_power = Rational::ZERO;
    let mut total_log: i64 = 0;
    for kind in &kinds {
        match kind {
            InfKind::Power { exp, .. } => {
                total_power = total_power.plus(*exp)?;
            }
            InfKind::Log { m, .. } => {
                total_log = total_log.checked_add(*m)?;
            }
            _ => {}
        }
    }
    if total_power.numer() > 0 {
        if has_any_osc {
            return None;
        }
        return Some(if sign_product > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        });
    }
    if total_power.numer() < 0 {
        if has_unbounded_osc {
            return None;
        }
        return Some(LimitValue::Finite(Rational::ZERO));
    }
    if total_log > 0 {
        if has_any_osc {
            return None;
        }
        return Some(if sign_product > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        });
    }
    if total_log < 0 {
        if has_unbounded_osc {
            return None;
        }
        return Some(LimitValue::Finite(Rational::ZERO));
    }
    if has_any_osc {
        return None;
    }
    for kind in &kinds {
        match kind {
            InfKind::Const(value) => {
                const_product = const_product.mul(value)?;
            }
            InfKind::Power { coeff, .. } => {
                const_product = const_product.mul(coeff)?;
            }
            InfKind::Log { m, d, .. } => {
                let part = d.pow(i32::try_from(*m).ok()?)?;
                const_product = const_product.mul(&ExactConst::rational(part))?;
            }
            _ => {}
        }
    }
    Some(constant_limit_value(const_product))
}

/// How one factor behaves on one side of a finite point.
#[derive(Clone)]
enum FinKind {
    Const(ExactConst),
    ZeroConst,
    Power {
        order: Rational,
        reduced: ExactConst,
        sign: i32,
    },
    LogInf {
        m: i64,
        o: Rational,
        flip: bool,
    },
    ExpInf {
        group: InfExpGroup,
        exponent: RationalFunction,
        sign: i32,
    },
    Osc {
        bounded: bool,
    },
}

fn log_inf_sign(m: i64, o: &Rational, flip: bool) -> i32 {
    let base = if o.numer() > 0 { -1 } else { 1 };
    let value = if m.rem_euclid(2) == 1 { base } else { 1 };
    if flip {
        -value
    } else {
        value
    }
}

fn fin_negate(kind: FinKind) -> Option<FinKind> {
    Some(match kind {
        FinKind::Const(value) => FinKind::Const(value.neg()?),
        FinKind::ZeroConst => FinKind::ZeroConst,
        FinKind::Power {
            order,
            reduced,
            sign,
        } => FinKind::Power {
            order,
            reduced: reduced.neg()?,
            sign: -sign,
        },
        FinKind::LogInf { m, o, flip } => FinKind::LogInf {
            m,
            o,
            flip: !flip,
        },
        FinKind::ExpInf {
            group,
            exponent,
            sign,
        } => FinKind::ExpInf {
            group,
            exponent,
            sign: -sign,
        },
        FinKind::Osc { bounded } => FinKind::Osc { bounded },
    })
}

fn fin_invert(kind: FinKind) -> Option<FinKind> {
    let one = ExactConst::rational(Rational::ONE);
    Some(match kind {
        FinKind::Const(value) => FinKind::Const(one.div(&value)?),
        FinKind::ZeroConst => return None,
        FinKind::Power {
            order,
            reduced,
            sign,
        } => FinKind::Power {
            order: order.negated()?,
            reduced: one.div(&reduced)?,
            sign,
        },
        FinKind::LogInf { m, o, flip } => FinKind::LogInf { m: -m, o, flip },
        FinKind::ExpInf {
            group,
            exponent,
            sign,
        } => FinKind::ExpInf {
            group,
            exponent: exponent
                .mul(&RationalFunction::constant(Rational::new(-1, 1)?))
                .ok()?,
            sign,
        },
        FinKind::Osc { bounded } => FinKind::Osc { bounded },
    })
}

fn fin_kind_sign(kind: &FinKind) -> Option<i32> {
    match kind {
        FinKind::Const(value) => value.sign(),
        FinKind::ZeroConst => Some(0),
        FinKind::Power { sign, .. } => Some(*sign),
        FinKind::LogInf { m, o, flip } => Some(log_inf_sign(*m, o, *flip)),
        FinKind::ExpInf { sign, .. } => Some(*sign),
        FinKind::Osc { .. } => None,
    }
}

fn side_sign_of(order: &Rational, reduced: Rational, from_right: bool) -> i32 {
    let mut sign = if reduced.numer() < 0 { -1 } else { 1 };
    if !from_right && order.denom() == 1 && order.numer() % 2 != 0 {
        sign = -sign;
    }
    sign
}

/// The classification of one factor on one side of a finite point.
fn fin_classify(expr: &Expr, at: Rational, from_right: bool) -> Option<FinKind> {
    match expr {
        Expr::Number(value) => {
            if value.is_zero() {
                Some(FinKind::ZeroConst)
            } else {
                Some(FinKind::Const(ExactConst::rational(*value)))
            }
        }
        Expr::Neg(inner) => fin_classify(inner, at, from_right).and_then(fin_negate),
        Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
            fin_log_factor(arg, at, from_right)
        }
        Expr::Pow(base, by) => {
            let kind = fin_classify(base, at, from_right)?;
            if *by == 0 {
                return match kind {
                    FinKind::ZeroConst => None,
                    _ => Some(FinKind::Const(ExactConst::rational(Rational::ONE))),
                };
            }
            fin_scale_power(kind, *by)
        }
        Expr::Exp(base, by) => match base.as_ref() {
            Expr::E => fin_exp_factor(&InfExpGroup::E, base, by, at, from_right),
            Expr::Number(value) if value.numer() > 0 => {
                if *value == Rational::ONE {
                    Some(FinKind::Const(ExactConst::rational(Rational::ONE)))
                } else {
                    fin_exp_factor(&InfExpGroup::Base(*value), base, by, at, from_right)
                }
            }
            _ => {
                let exponent = const_value(by)?.as_rational()?;
                fin_fractional_power(base, exponent, at, from_right)
            }
        },
        Expr::Sqrt(inner) => fin_fractional_power(inner, Rational::new(1, 2)?, at, from_right),
        Expr::Sin(arg) => fin_trig_factor(LimitTrigFn::Sin, arg, at, from_right),
        Expr::Cos(arg) => fin_trig_factor(LimitTrigFn::Cos, arg, at, from_right),
        Expr::Tan(arg) => fin_trig_factor(LimitTrigFn::Tan, arg, at, from_right),
        Expr::Sec(arg) => fin_trig_factor(LimitTrigFn::Sec, arg, at, from_right),
        Expr::Csc(arg) => fin_trig_factor(LimitTrigFn::Csc, arg, at, from_right),
        Expr::Cot(arg) => fin_trig_factor(LimitTrigFn::Cot, arg, at, from_right),
        Expr::Abs(_) => {
            // Absolute values are rewritten for the side before
            // classification, so none remain here.
            None
        }
        Expr::Atan(arg) => fin_atan_factor(arg, at, from_right),
        Expr::Asin(arg) => fin_asin_factor(arg, at, from_right, true),
        Expr::Acos(arg) => fin_asin_factor(arg, at, from_right, false),
        _ => {
            if let Ok(function) = RationalFunction::from_expr(expr) {
                if function.numerator.is_zero() {
                    return Some(FinKind::ZeroConst);
                }
                return fin_rational(&function, at, from_right);
            }
            None
        }
    }
}

/// The order of a nonzero rational function against `|x - a|`, not `x - a`,
/// as at infinity: `sqrt(x^2)` is a power of `|x|`, and to the left of `0`
/// it has to cancel with `x` to `-1`.
fn fin_rational(function: &RationalFunction, at: Rational, from_right: bool) -> Option<FinKind> {
    let (order, reduced, _) = rf_order_at(function, at)?;
    let sign = side_sign_of(&order, reduced, from_right);
    let size = if reduced.numer() < 0 { reduced.negated()? } else { reduced };
    Some(FinKind::Power {
        order,
        reduced: ExactConst::rational(if sign < 0 { size.negated()? } else { size }),
        sign,
    })
}

fn fin_scale_power(kind: FinKind, by: i32) -> Option<FinKind> {
    let odd = by.rem_euclid(2) == 1;
    Some(match kind {
        FinKind::ZeroConst => {
            if by > 0 {
                FinKind::ZeroConst
            } else {
                return None;
            }
        }
        FinKind::Const(value) => FinKind::Const(value.pow_int(by)?),
        FinKind::Power {
            order,
            reduced,
            sign,
        } => FinKind::Power {
            order: order.times(Rational::from_int(i128::from(by)))?,
            reduced: reduced.pow_int(by)?,
            sign: if odd { sign } else { 1 },
        },
        FinKind::LogInf { m, o, flip } => FinKind::LogInf {
            m: m.checked_mul(i64::from(by))?,
            o,
            flip: if odd { flip } else { false },
        },
        FinKind::ExpInf {
            group,
            exponent,
            sign,
        } => FinKind::ExpInf {
            group,
            exponent: exponent
                .mul(&RationalFunction::constant(Rational::from_int(i128::from(by))))
                .ok()?,
            sign: if odd { sign } else { 1 },
        },
        FinKind::Osc { bounded } => FinKind::Osc { bounded },
    })
}

fn fin_log_factor(arg: &Expr, at: Rational, from_right: bool) -> Option<FinKind> {
    if let Expr::Exp(base, by) = arg {
        if matches!(base.as_ref(), Expr::E) {
            return fin_classify(by, at, from_right);
        }
    }
    match fin_classify(arg, at, from_right)? {
        FinKind::Power {
            order: o,
            reduced,
            sign,
        } => {
            if o.numer() != 0 {
                if sign <= 0 {
                    return None;
                }
                Some(FinKind::LogInf {
                    m: 1,
                    o,
                    flip: false,
                })
            } else if reduced.as_rational() == Some(Rational::ONE) {
                // `ln g ~ g - 1`: the logarithm vanishes to the order of
                // `g - 1`, with its reduced value, for rational `g`.
                let function = RationalFunction::from_expr(arg).ok()?;
                let minus_one = function
                    .add(&RationalFunction::constant(Rational::ONE), true)
                    .ok()?;
                if minus_one.numerator.is_zero() {
                    return Some(FinKind::ZeroConst);
                }
                fin_rational(&minus_one, at, from_right)
            } else {
                match reduced.as_rational() {
                    Some(q) if q.numer() > 0 => Some(FinKind::Const(const_value(&Expr::Log {
                        base: Box::new(Expr::E),
                        arg: Box::new(Expr::Number(q)),
                    })?)),
                    _ => match reduced.as_monomial() {
                        Some((ExactAtom::Euler(r), coeff)) if coeff == Rational::ONE => {
                            Some(FinKind::Const(ExactConst::rational(r)))
                        }
                        _ => None,
                    },
                }
            }
        }
        FinKind::Const(value) => {
            let q = value.as_rational()?;
            if q.numer() <= 0 {
                return None;
            }
            Some(FinKind::Const(const_value(&Expr::Log {
                base: Box::new(Expr::E),
                arg: Box::new(Expr::Number(q)),
            })?))
        }
        _ => None,
    }
}

fn fin_exp_factor(
    group: &InfExpGroup,
    base: &Expr,
    by: &Expr,
    at: Rational,
    from_right: bool,
) -> Option<FinKind> {
    let exponent = RationalFunction::from_expr(by).ok()?;
    match one_sided_limit(&exponent, at, from_right).ok()? {
        LimitValue::Finite(limit) => {
            let value = const_value(&Expr::Exp(
                Box::new(base.clone()),
                Box::new(Expr::Number(limit)),
            ))?;
            Some(FinKind::Const(value))
        }
        LimitValue::PositiveInfinity | LimitValue::NegativeInfinity => Some(FinKind::ExpInf {
            group: group.clone(),
            exponent,
            sign: 1,
        }),
        _ => None,
    }
}

fn fin_fractional_power(
    base: &Expr,
    power: Rational,
    at: Rational,
    from_right: bool,
) -> Option<FinKind> {
    match fin_classify(base, at, from_right)? {
        FinKind::ZeroConst => {
            if power.numer() > 0 {
                Some(FinKind::ZeroConst)
            } else {
                None
            }
        }
        FinKind::Const(value) => {
            let q = value.as_rational()?;
            if q.numer() <= 0 {
                return None;
            }
            Some(FinKind::Const(ExactConst::pow_of(q, power)?))
        }
        FinKind::Power {
            order,
            reduced,
            sign,
        } => {
            if sign <= 0 {
                return None;
            }
            let q = reduced.as_rational()?;
            if q.numer() <= 0 {
                return None;
            }
            Some(FinKind::Power {
                order: order.times(power)?,
                reduced: ExactConst::pow_of(q, power)?,
                sign: 1,
            })
        }
        FinKind::ExpInf {
            group,
            exponent,
            sign,
        } => {
            if sign <= 0 {
                return None;
            }
            Some(FinKind::ExpInf {
                group,
                exponent: exponent
                    .mul(&RationalFunction::constant(power))
                    .ok()?,
                sign: 1,
            })
        }
        _ => None,
    }
}

fn fin_trig_factor(
    head: LimitTrigFn,
    arg: &Expr,
    at: Rational,
    from_right: bool,
) -> Option<FinKind> {
    match fin_classify(arg, at, from_right)? {
        FinKind::ZeroConst => Some(match head {
            LimitTrigFn::Sin | LimitTrigFn::Tan => FinKind::ZeroConst,
            LimitTrigFn::Cos | LimitTrigFn::Sec => {
                FinKind::Const(ExactConst::rational(Rational::ONE))
            }
            LimitTrigFn::Csc | LimitTrigFn::Cot => return None,
        }),
        FinKind::Const(value) => {
            let q = value.as_rational()?;
            const_value(&head.at_rational(q)).map(FinKind::Const)
        }
        FinKind::Power {
            order: o,
            reduced,
            sign,
        } => {
            if o.numer() > 0 {
                Some(match head {
                    LimitTrigFn::Sin | LimitTrigFn::Tan => FinKind::Power {
                        order: o,
                        reduced,
                        sign,
                    },
                    LimitTrigFn::Cos | LimitTrigFn::Sec => {
                        FinKind::Const(ExactConst::rational(Rational::ONE))
                    }
                    LimitTrigFn::Csc | LimitTrigFn::Cot => FinKind::Power {
                        order: o.negated()?,
                        reduced: ExactConst::rational(Rational::ONE).div(&reduced)?,
                        sign,
                    },
                })
            } else if o.numer() < 0 {
                Some(FinKind::Osc {
                    bounded: head.bounded_oscillation(),
                })
            } else {
                let q = reduced.as_rational()?;
                const_value(&head.at_rational(q)).map(FinKind::Const)
            }
        }
        FinKind::ExpInf { .. } | FinKind::LogInf { .. } => Some(FinKind::Osc {
            bounded: head.bounded_oscillation(),
        }),
        FinKind::Osc { .. } => Some(FinKind::Osc {
            bounded: head.bounded_oscillation(),
        }),
    }
}

fn fin_atan_factor(arg: &Expr, at: Rational, from_right: bool) -> Option<FinKind> {
    match fin_classify(arg, at, from_right)? {
        FinKind::Power {
            order: o,
            reduced,
            sign,
        } => {
            if o.numer() > 0 {
                Some(FinKind::Power {
                    order: o,
                    reduced,
                    sign,
                })
            } else if o.numer() < 0 {
                let half = ExactConst::pi().scale(Rational::new(1, 2)?)?;
                Some(FinKind::Const(if sign > 0 { half } else { half.neg()? }))
            } else {
                let q = reduced.as_rational()?;
                const_value(&Expr::Atan(Box::new(Expr::Number(q)))).map(FinKind::Const)
            }
        }
        FinKind::Const(value) => {
            let q = value.as_rational()?;
            const_value(&Expr::Atan(Box::new(Expr::Number(q)))).map(FinKind::Const)
        }
        FinKind::ZeroConst => Some(FinKind::ZeroConst),
        _ => None,
    }
}

fn fin_asin_factor(
    arg: &Expr,
    at: Rational,
    from_right: bool,
    sine: bool,
) -> Option<FinKind> {
    match fin_classify(arg, at, from_right)? {
        FinKind::Power {
            order: o,
            reduced,
            sign,
        } => {
            if o.numer() > 0 && sine {
                return Some(FinKind::Power {
                    order: o,
                    reduced,
                    sign,
                });
            }
            if o.numer() != 0 {
                return None;
            }
            let q = reduced.as_rational()?;
            if !within_unit(arg, q, |gap| fin_kind_sign(&fin_classify(gap, at, from_right)?)) {
                return None;
            }
            let expr = if sine {
                Expr::Asin(Box::new(Expr::Number(q)))
            } else {
                Expr::Acos(Box::new(Expr::Number(q)))
            };
            const_value(&expr).map(FinKind::Const)
        }
        FinKind::Const(value) => {
            let q = value.as_rational()?;
            if !within_unit(arg, q, |gap| fin_kind_sign(&fin_classify(gap, at, from_right)?)) {
                return None;
            }
            let expr = if sine {
                Expr::Asin(Box::new(Expr::Number(q)))
            } else {
                Expr::Acos(Box::new(Expr::Number(q)))
            };
            const_value(&expr).map(FinKind::Const)
        }
        FinKind::ZeroConst => {
            if sine {
                Some(FinKind::ZeroConst)
            } else {
                ExactConst::pi()
                    .scale(Rational::new(1, 2)?)
                    .map(FinKind::Const)
            }
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
#[allow(clippy::large_enum_variant)]
enum SideVal {
    Val(LimitValue),
    Osc,
}

/// One side of a finite-point limit by factor combination: vanishing
/// orders against logarithmic growth, exponentials combined first, and
/// bounded oscillation squeezed to zero.
fn finite_side(expr: &Expr, at: Rational, from_right: bool) -> Option<SideVal> {
    let expr = rewrite_abs_for_side(expr, at, from_right)?;
    let (negated, factors) = collect_product(&expr);
    let mut kinds: Vec<FinKind> = Vec::new();
    for (sign, factor) in factors {
        let mut kind = fin_classify(factor, at, from_right)?;
        if sign < 0 {
            kind = fin_invert(kind)?;
        }
        kinds.push(kind);
    }
    if negated {
        kinds.push(FinKind::Const(ExactConst::rational(Rational::new(-1, 1)?)));
    }
    if kinds.iter().any(|k| matches!(k, FinKind::ZeroConst)) {
        return Some(SideVal::Val(LimitValue::Finite(Rational::ZERO)));
    }
    // As at infinity: `ln(cos(x))` tends to zero at `0`, and is not zero.
    if kinds.iter().any(|k| matches!(k, FinKind::Const(value) if value.is_zero())) {
        let bounded = kinds.iter().all(|k| match k {
            FinKind::Const(_) | FinKind::ZeroConst => true,
            FinKind::Power { order, .. } => order.numer() >= 0,
            FinKind::LogInf { m, .. } => *m <= 0,
            FinKind::Osc { bounded } => *bounded,
            FinKind::ExpInf { .. } => false,
        });
        return bounded.then_some(SideVal::Val(LimitValue::Finite(Rational::ZERO)));
    }
    let has_unbounded_osc = kinds
        .iter()
        .any(|k| matches!(k, FinKind::Osc { bounded: false }));
    let has_any_osc = kinds.iter().any(|k| matches!(k, FinKind::Osc { .. }));

    // Exponential factors combine into one exponent sum.
    let mut exp_group: Option<InfExpGroup> = None;
    let mut exp_h = RationalFunction::constant(Rational::ZERO);
    let mut exp_present = false;
    for kind in &kinds {
        if let FinKind::ExpInf {
            group,
            exponent,
            sign,
        } = kind
        {
            exp_present = true;
            match &exp_group {
                None => exp_group = Some(group.clone()),
                Some(existing) if existing == group => {}
                Some(_) => return None,
            }
            if *sign < 0 {
                return None;
            }
            exp_h = exp_h.add(exponent, false).ok()?;
        }
    }
    let mut exp_const: Option<ExactConst> = None;
    let mut exp_to_inf: Option<bool> = None;
    if exp_present {
        let group = exp_group.as_ref()?;
        match one_sided_limit(&exp_h, at, from_right).ok()? {
            LimitValue::Finite(limit) => {
                exp_const = Some(match group {
                    InfExpGroup::E => ExactConst::euler_pow(limit)?,
                    InfExpGroup::Base(base) => ExactConst::pow_of(*base, limit)?,
                });
            }
            LimitValue::PositiveInfinity => {
                let h_to_inf = true;
                let to_inf = match group {
                    InfExpGroup::E => h_to_inf,
                    InfExpGroup::Base(base) => {
                        (base.numer() > base.denom()) == h_to_inf
                    }
                };
                exp_to_inf = Some(to_inf);
            }
            LimitValue::NegativeInfinity => {
                let h_to_inf = false;
                let to_inf = match group {
                    InfExpGroup::E => h_to_inf,
                    InfExpGroup::Base(base) => (base.numer() > base.denom()) == h_to_inf,
                };
                exp_to_inf = Some(to_inf);
            }
            _ => return None,
        }
    }

    let mut sign_product = 1_i32;
    for kind in &kinds {
        if matches!(kind, FinKind::Osc { .. } | FinKind::ExpInf { .. }) {
            continue;
        }
        sign_product = sign_product.checked_mul(fin_kind_sign(kind)?)?;
    }
    if let Some(constant) = &exp_const {
        sign_product = sign_product.checked_mul(constant.sign()?)?;
    }
    let infinity = |sign: i32| {
        SideVal::Val(if sign > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        })
    };
    match exp_to_inf {
        Some(true) => {
            if has_any_osc {
                return Some(SideVal::Osc);
            }
            return Some(infinity(sign_product));
        }
        Some(false) => {
            if has_unbounded_osc {
                return None;
            }
            return Some(SideVal::Val(LimitValue::Finite(Rational::ZERO)));
        }
        None => {}
    }

    let mut total_order = Rational::ZERO;
    let mut total_log: i64 = 0;
    for kind in &kinds {
        match kind {
            FinKind::Power { order, .. } => {
                total_order = total_order.plus(*order)?;
            }
            FinKind::LogInf { m, .. } => {
                total_log = total_log.checked_add(*m)?;
            }
            _ => {}
        }
    }
    if total_order.numer() > 0 {
        if has_unbounded_osc {
            return None;
        }
        return Some(SideVal::Val(LimitValue::Finite(Rational::ZERO)));
    }
    if total_order.numer() < 0 {
        if has_any_osc {
            return Some(SideVal::Osc);
        }
        return Some(infinity(sign_product));
    }
    if total_log > 0 {
        if has_any_osc {
            return Some(SideVal::Osc);
        }
        return Some(infinity(sign_product));
    }
    if total_log < 0 {
        if has_unbounded_osc {
            return None;
        }
        return Some(SideVal::Val(LimitValue::Finite(Rational::ZERO)));
    }
    if has_any_osc {
        return Some(SideVal::Osc);
    }
    let mut product = ExactConst::rational(Rational::ONE);
    if let Some(constant) = &exp_const {
        product = product.mul(constant)?;
    }
    for kind in &kinds {
        match kind {
            FinKind::Const(value) => product = product.mul(value)?,
            FinKind::Power { reduced, .. } => product = product.mul(reduced)?,
            FinKind::LogInf { m, o, .. } => {
                let part = o.pow(i32::try_from(*m).ok()?)?;
                product = product.mul(&ExactConst::rational(part))?;
            }
            _ => {}
        }
    }
    Some(SideVal::Val(constant_limit_value(product)))
}


/// The subexpressions of a node, for side-safety walks.
pub(super) fn expr_children(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::X | Expr::Number(_) | Expr::E | Expr::Pi => Vec::new(),
        Expr::Neg(a) | Expr::Abs(a) | Expr::Sqrt(a) | Expr::Sin(a) | Expr::Cos(a)
        | Expr::Tan(a) | Expr::Sec(a) | Expr::Csc(a) | Expr::Cot(a) | Expr::Asin(a)
        | Expr::Acos(a) | Expr::Atan(a) => vec![a.as_ref()],
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            vec![a.as_ref(), b.as_ref()]
        }
        Expr::Pow(a, _) => vec![a.as_ref()],
        Expr::Exp(a, b) => vec![a.as_ref(), b.as_ref()],
        Expr::Log { base, arg } => vec![base.as_ref(), arg.as_ref()],
        Expr::Angle(a, _) => vec![a.as_ref()],
    }
}

/// Whether a radicand is nonnegative on one side of a point: positive
/// at the point, or vanishing to even order (or not at all) there.
fn radicand_side_safe(arg: &Expr, at: Rational, from_right: bool) -> bool {
    match eval_at_point(arg, at).and_then(|value| value.sign()) {
        Some(1) => true,
        Some(0) => {
            if let Ok(function) = RationalFunction::from_expr(arg) {
                if function.numerator.is_zero() {
                    return true;
                }
                match rf_order_at(&function, at) {
                    Some((order, reduced, _)) => {
                        side_sign_of(&order, reduced, from_right) > 0
                    }
                    None => false,
                }
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Whether exact substitution at a point may be trusted on one side:
/// every restricted-domain operation in the body must be defined on
/// that side near the point. A square root (or even-denominator
/// fractional power) of an argument vanishing to odd order is
/// undefined on one side; a logarithm argument must be positive at
/// the point, and an inverse-sine argument must lie strictly inside
/// its domain there. Anything unproved refuses the shortcut.
fn eval_side_safe(expr: &Expr, at: Rational, from_right: bool) -> bool {
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        match node {
            Expr::Sqrt(arg) => {
                if !radicand_side_safe(arg, at, from_right) {
                    return false;
                }
            }
            Expr::Exp(base, by) => {
                let substituted = subst_x(by, &Expr::Number(at));
                match const_value(&substituted).and_then(|v| v.as_rational()) {
                    Some(r) if r.denom() != 1 && r.denom() % 2 == 0 => {
                        if !radicand_side_safe(base, at, from_right) {
                            return false;
                        }
                    }
                    Some(_) => {}
                    None => return false,
                }
            }
            Expr::Log { arg, .. } => {
                let positive = matches!(
                    eval_at_point(arg, at).and_then(|value| value.sign()),
                    Some(1)
                );
                if !positive {
                    return false;
                }
            }
            Expr::Asin(arg) | Expr::Acos(arg) => {
                let inside = eval_at_point(arg, at)
                    .and_then(|value| value.as_rational())
                    .is_some_and(|q| q.numer().abs() < q.denom());
                if !inside {
                    return false;
                }
            }
            _ => {}
        }
        stack.extend(expr_children(node));
    }
    true
}

/// The limit of a subexpression, by the same lanes a written body
/// takes, for the exponential lane below. Depth is capped so nested
/// exponentials cannot recurse without bound.
fn body_limit(
    expr: &Expr,
    point: LimitPoint,
    side: LimitSide,
    depth: u32,
) -> Option<LimitValue> {
    if depth > 3 {
        return None;
    }
    if !expr.has_special() {
        match RationalFunction::from_expr(expr) {
            Ok(function) => {
                return evaluate_limit(&function, point, side)
                    .ok()
                    .map(|(value, _)| value);
            }
            Err(CanonError::NotPolynomial) => {}
            Err(_) => return None,
        }
    }
    match point {
        LimitPoint::Finite(at) => radical_limit(expr, at, side)
            .map(|pair| pair.0)
            .or_else(|| lhopital_limit(expr, at, side).map(|pair| pair.0))
            .or_else(|| symbolic_lhopital_limit(expr, at, side, depth).map(|pair| pair.0))
            .or_else(|| widened_finite_limit(expr, at, side).map(|pair| pair.0))
            .or_else(|| continuity_value(expr, at))
            .or_else(|| exp_limit(expr, point, side, depth).map(|pair| pair.0)),
        _ => widened_limit(expr, point, side)
            .map(|pair| pair.0)
            .or_else(|| exp_limit(expr, point, side, depth).map(|pair| pair.0)),
    }
}

fn euler_power_value(exponent: Rational) -> Option<LimitValue> {
    let expr = Expr::Exp(
        Box::new(Expr::E),
        Box::new(Expr::Number(exponent)),
    );
    ExactConst::from_expr(&expr).map(constant_limit_value)
}

fn rational_power_value(base: Rational, exponent: Rational) -> Option<LimitValue> {
    let expr = Expr::Exp(
        Box::new(Expr::Number(base)),
        Box::new(Expr::Number(exponent)),
    );
    ExactConst::from_expr(&expr).map(constant_limit_value)
}

/// Whether the base is known positive near the approach: a positive
/// limit, or a zero limit with the base itself defined on the
/// approach side (as `x` is to the right of 0).
fn base_positive_near(base: &Expr, point: LimitPoint, side: LimitSide) -> bool {
    let LimitPoint::Finite(at) = point else {
        return false;
    };
    match side {
        LimitSide::Both => {
            eval_side_safe(base, at, true) && eval_side_safe(base, at, false)
        }
        LimitSide::Left => eval_side_safe(base, at, false),
        LimitSide::Right => eval_side_safe(base, at, true),
    }
}

/// Limits of exponential bodies `b^e`: a constant positive base by
/// the exponent's limit and the growth order; a base tending to 1
/// by `(b - 1) * e`, since `ln(b) / (b - 1)` tends to 1; otherwise
/// by the limit of `e * ln(b)`, which needs the base positive near
/// the approach so the logarithm is defined there. A quotient of
/// two exponentials with the same exponent combines into one base.
/// Continuity of the outer exponential carries each case.
fn exp_limit_value(
    expr: &Expr,
    point: LimitPoint,
    side: LimitSide,
    depth: u32,
) -> Option<LimitValue> {
    if depth > 3 {
        return None;
    }
    if let Expr::Div(top, bottom) = expr {
        if let (Expr::Exp(base1, exp1), Expr::Exp(base2, exp2)) =
            (top.as_ref(), bottom.as_ref())
        {
            if exp1 == exp2 {
                let combined = const_value(base1)
                    .and_then(|value| value.as_rational())
                    .filter(|value| value.numer() > 0)
                    .zip(
                        const_value(base2)
                            .and_then(|value| value.as_rational())
                            .filter(|value| value.numer() > 0),
                    )
                    .and_then(|(left, right)| left.over(right))?;
                let rebuilt = Expr::Exp(Box::new(Expr::Number(combined)), exp1.clone());
                return exp_limit_value(&rebuilt, point, side, depth + 1);
            }
        }
        return None;
    }
    let (base, expo) = match expr {
        Expr::Exp(base, expo) => (base.as_ref(), expo.as_ref()),
        _ => return None,
    };
    if let Some(constant_base) = const_value(base).and_then(|value| value.as_rational()) {
        if constant_base.numer() <= 0 {
            return None;
        }
        let expo_limit = body_limit(expo, point, side, depth + 1)?;
        if constant_base == Rational::ONE {
            return Some(LimitValue::Finite(Rational::ONE));
        }
        let above_one = matches!(
            compare(constant_base, Rational::ONE),
            Ok(std::cmp::Ordering::Greater)
        );
        return match expo_limit {
            LimitValue::Finite(exponent) => rational_power_value(constant_base, exponent),
            LimitValue::Constant(value) => value
                .as_rational()
                .and_then(|exponent| rational_power_value(constant_base, exponent)),
            LimitValue::PositiveInfinity => Some(if above_one {
                LimitValue::PositiveInfinity
            } else {
                LimitValue::Finite(Rational::ZERO)
            }),
            LimitValue::NegativeInfinity => Some(if above_one {
                LimitValue::Finite(Rational::ZERO)
            } else {
                LimitValue::PositiveInfinity
            }),
            _ => None,
        };
    }
    let base_limit = body_limit(base, point, side, depth + 1)?;
    if base_limit == LimitValue::Finite(Rational::ONE) {
        let product = Expr::Mul(
            Box::new(Expr::Sub(
                Box::new(base.clone()),
                Box::new(Expr::Number(Rational::ONE)),
            )),
            Box::new(expo.clone()),
        );
        return match body_limit(&product, point, side, depth + 1)? {
            LimitValue::Finite(coefficient) => euler_power_value(coefficient),
            LimitValue::PositiveInfinity => Some(LimitValue::PositiveInfinity),
            LimitValue::NegativeInfinity => Some(LimitValue::Finite(Rational::ZERO)),
            _ => None,
        };
    }
    let base_positive = match &base_limit {
        LimitValue::Finite(value) if value.numer() > 0 => true,
        LimitValue::Constant(value) if value.sign() == Some(1) => true,
        LimitValue::PositiveInfinity => true,
        LimitValue::Finite(value) if value.is_zero() => base_positive_near(base, point, side),
        _ => false,
    };
    if !base_positive {
        return None;
    }
    let product = Expr::Mul(
        Box::new(expo.clone()),
        Box::new(Expr::Log {
            base: Box::new(Expr::E),
            arg: Box::new(base.clone()),
        }),
    );
    let log_limit = body_limit(&product, point, side, depth + 1).or_else(|| {
        // `e * ln(b)` as a quotient `e / (1 / ln(b))` for the
        // L'Hôpital lane, in either factor order.
        match &product {
            Expr::Mul(left, right) => {
                let quotient = Expr::Div(
                    right.clone(),
                    Box::new(Expr::Div(
                        Box::new(Expr::Number(Rational::ONE)),
                        left.clone(),
                    )),
                );
                body_limit(&quotient, point, side, depth + 1).or_else(|| {
                    let quotient = Expr::Div(
                        left.clone(),
                        Box::new(Expr::Div(
                            Box::new(Expr::Number(Rational::ONE)),
                            right.clone(),
                        )),
                    );
                    body_limit(&quotient, point, side, depth + 1)
                })
            }
            _ => None,
        }
    });
    match log_limit? {
        LimitValue::Finite(coefficient) => euler_power_value(coefficient),
        LimitValue::PositiveInfinity => Some(LimitValue::PositiveInfinity),
        LimitValue::NegativeInfinity => Some(LimitValue::Finite(Rational::ZERO)),
        _ => None,
    }
}

fn exp_limit(
    expr: &Expr,
    point: LimitPoint,
    side: LimitSide,
    depth: u32,
) -> Option<(LimitValue, Continuity)> {
    let value = exp_limit_value(expr, point, side, depth)?;
    let continuity = match point {
        LimitPoint::Finite(at) => Continuity::NotContinuousAt(at),
        _ => Continuity::AtInfinity,
    };
    Some((value, continuity))
}

/// The limit at an infinite end of `sqrt(P) - R` (or its negation)
/// for a quadratic `P` and a rational `R`, by growth order, with
/// the finite conjugate case `P - R^2` over `sqrt(P) + R` when the
/// leading growths cancel exactly. Every sign comparison is between
/// rationals (`lc` against `r^2`), never a float.
fn radical_inf_limit(expr: &Expr, positive: bool) -> Option<LimitValue> {
    let (root_poly, rat_expr, negate) = match expr {
        Expr::Sub(left, right) => match (left.as_ref(), right.as_ref()) {
            (Expr::Sqrt(poly), rat) => (poly.as_ref(), rat, false),
            (rat, Expr::Sqrt(poly)) => (poly.as_ref(), rat, true),
            _ => return None,
        },
        _ => return None,
    };
    let poly = Polynomial::from_expr(root_poly).ok()?;
    if poly.degree() != Some(2) {
        return None;
    }
    let lead = poly.coeff(2);
    if lead.numer() <= 0 {
        return None;
    }
    let rat = RationalFunction::from_expr(rat_expr).ok()?;
    let flip = |value: LimitValue| -> Option<LimitValue> {
        match (value, negate) {
            (LimitValue::PositiveInfinity, true) => Some(LimitValue::NegativeInfinity),
            (LimitValue::NegativeInfinity, true) => Some(LimitValue::PositiveInfinity),
            (LimitValue::Finite(value), true) => value.negated().map(LimitValue::Finite),
            (other, _) => Some(other),
        }
    };
    if rat.numerator.is_zero() {
        return flip(LimitValue::PositiveInfinity);
    }
    let growth = i64::try_from(rat.numerator.degree().unwrap_or(0)).ok()?
        - i64::try_from(rat.denominator.degree().unwrap_or(0)).ok()?;
    if growth > 1 {
        // `R` outgrows the root: the sign is `-R` at the end.
        let lead_sign = rat
            .numerator
            .leading()
            .over(rat.denominator.leading())?
            .numer();
        let at_end_positive = if positive {
            lead_sign > 0
        } else {
            (lead_sign > 0) == (growth % 2 == 0)
        };
        return flip(if at_end_positive {
            LimitValue::NegativeInfinity
        } else {
            LimitValue::PositiveInfinity
        });
    }
    if growth < 1 {
        return flip(LimitValue::PositiveInfinity);
    }
    let slope = rat
        .numerator
        .leading()
        .over(rat.denominator.leading())?;
    let squared = slope.times(slope)?;
    let order = compare(lead, squared).ok()?;
    use std::cmp::Ordering;
    let conjugate_value = |divisor_coeff: Rational| -> Option<LimitValue> {
        // `(P - R^2) / (sqrt(P) + R)`: the denominator grows like
        // `divisor_coeff * x` at this end.
        let poly_rat = RationalFunction::from_expr(root_poly).ok()?;
        let difference = poly_rat.add(&rat.mul(&rat).ok()?, true).ok()?;
        if difference.numerator.is_zero() {
            return Some(LimitValue::Finite(Rational::ZERO));
        }
        let top = i64::try_from(difference.numerator.degree().unwrap_or(0)).ok()?
            - i64::try_from(difference.denominator.degree().unwrap_or(0)).ok()?;
        if top < 1 {
            return Some(LimitValue::Finite(Rational::ZERO));
        }
        if top > 1 {
            return None;
        }
        let lead_coeff = difference
            .numerator
            .leading()
            .over(difference.denominator.leading())?
            .over(divisor_coeff)?;
        Some(LimitValue::Finite(lead_coeff))
    };
    let value = if positive {
        match order {
            Ordering::Greater => LimitValue::PositiveInfinity,
            Ordering::Less => LimitValue::NegativeInfinity,
            Ordering::Equal => {
                if slope.numer() < 0 {
                    LimitValue::PositiveInfinity
                } else {
                    conjugate_value(slope.times(Rational::from_int(2))?)?
                }
            }
        }
    } else {
        match order {
            Ordering::Greater => LimitValue::PositiveInfinity,
            Ordering::Less => LimitValue::NegativeInfinity,
            Ordering::Equal => {
                if slope.numer() > 0 {
                    LimitValue::PositiveInfinity
                } else {
                    conjugate_value(slope.times(Rational::from_int(2))?)?
                }
            }
        }
    };
    flip(value)
}

/// The widened finite-point lanes: exact evaluation at the point when
/// the body is continuous there, then factor combination. Absolute
/// values are read on their own side inside the combination.
fn widened_finite_limit(
    expr: &Expr,
    at: Rational,
    side: LimitSide,
) -> Option<(LimitValue, Continuity)> {
    let substitution_safe = match side {
        LimitSide::Both => {
            eval_side_safe(expr, at, true) && eval_side_safe(expr, at, false)
        }
        LimitSide::Left => eval_side_safe(expr, at, false),
        LimitSide::Right => eval_side_safe(expr, at, true),
    };
    if substitution_safe {
        if let Some(value) = eval_at_point(expr, at) {
            return Some((constant_limit_value(value), Continuity::ContinuousAt(at)));
        }
    }
    let continuity = Continuity::NotContinuousAt(at);
    let to_value = |v: SideVal| match v {
        SideVal::Val(value) => value,
        SideVal::Osc => LimitValue::DoesNotExist,
    };
    match side {
        LimitSide::Both => {
            let left = finite_side_or_pole(expr, at, false)?;
            let right = finite_side_or_pole(expr, at, true)?;
            let (left_value, right_value) = (to_value(left), to_value(right));
            Some((
                if left_value == right_value {
                    left_value
                } else {
                    LimitValue::DoesNotExist
                },
                continuity,
            ))
        }
        LimitSide::Left => finite_side_or_pole(expr, at, false).map(|v| (to_value(v), continuity)),
        LimitSide::Right => finite_side_or_pole(expr, at, true).map(|v| (to_value(v), continuity)),
    }
}

/// The widened lanes for a body the rational lane cannot read, chosen
/// by the approach point: factor combination at a finite point, growth
/// ordering at an infinite end.
fn widened_limit(
    expr: &Expr,
    point: LimitPoint,
    side: LimitSide,
) -> Option<(LimitValue, Continuity)> {
    match point {
        LimitPoint::Finite(at) => widened_finite_limit(expr, at, side),
        LimitPoint::PositiveInfinity => infinity_limit_value(expr, true)
            .or_else(|| sum_inf_limit(expr, true))
            .or_else(|| radical_inf_limit(expr, true))
            .map(|value| (value, Continuity::AtInfinity)),
        LimitPoint::NegativeInfinity => infinity_limit_value(expr, false)
            .or_else(|| sum_inf_limit(expr, false))
            .or_else(|| radical_inf_limit(expr, false))
            .map(|value| (value, Continuity::AtInfinity)),
    }
}

// ---------------------------------------------------------------------
// Rigorous intervals for constant expressions. Every endpoint is an
// exact rational and every operation widens rather than guesses, so a
// separation between two intervals is a proof that the values differ
// and an interval that stays clear of a domain boundary proves the
// expression is continuous at the point substituted in.

type Iv = (Rational, Rational);

fn iv_point(value: Rational) -> Iv {
    (value, value)
}

/// Total order on rationals that never overflows: subtraction can only
/// overflow across opposite signs of enormous magnitude, where the
/// signs alone decide the order.
fn rat_cmp(a: Rational, b: Rational) -> Ordering {
    let (sa, sb) = (a.numer().signum(), b.numer().signum());
    if sa != sb {
        return sa.cmp(&sb);
    }
    if sa == 0 {
        return Ordering::Equal;
    }
    let mag = cmp_mag(
        a.numer().unsigned_abs(),
        a.denom() as u128,
        b.numer().unsigned_abs(),
        b.denom() as u128,
    );
    if sa < 0 {
        mag.reverse()
    } else {
        mag
    }
}

/// Compares `an/ad` with `bn/bd` (all positive) by integer parts and
/// reciprocals, which flip the order. This is the Euclidean
/// algorithm, so no product is ever formed and nothing overflows.
fn cmp_mag(an: u128, ad: u128, bn: u128, bd: u128) -> Ordering {
    let (mut an, mut ad, mut bn, mut bd) = (an, ad, bn, bd);
    let mut flip = false;
    loop {
        let (qa, qb) = (an / ad, bn / bd);
        if qa != qb {
            let o = qa.cmp(&qb);
            return if flip { o.reverse() } else { o };
        }
        let (ra, rb) = (an % ad, bn % bd);
        match (ra == 0, rb == 0) {
            (true, true) => return Ordering::Equal,
            (true, false) => return if flip { Ordering::Greater } else { Ordering::Less },
            (false, true) => return if flip { Ordering::Less } else { Ordering::Greater },
            (false, false) => {}
        }
        let (nan, nad, nbn, nbd) = (ad, ra, bd, rb);
        an = nan;
        ad = nad;
        bn = nbn;
        bd = nbd;
        flip = !flip;
    }
}

fn rat_min(a: Rational, b: Rational) -> Rational {
    if rat_cmp(a, b) == Ordering::Greater {
        b
    } else {
        a
    }
}

fn rat_max(a: Rational, b: Rational) -> Rational {
    if rat_cmp(a, b) == Ordering::Less {
        b
    } else {
        a
    }
}

fn iv_excludes(iv: Iv, value: Rational) -> bool {
    iv.0.minus(value).is_some_and(|d| d.numer() > 0)
        || value.minus(iv.1).is_some_and(|d| d.numer() > 0)
}

fn iv_contains_zero(iv: Iv) -> bool {
    !iv_excludes(iv, Rational::ZERO)
}

fn iv_disjoint(a: Iv, b: Iv) -> bool {
    rat_cmp(a.1, b.0) == Ordering::Less || rat_cmp(b.1, a.0) == Ordering::Less
}

/// Widens an interval outward to a `2^-bits` grid, so later sums and
/// products share one bounded denominator instead of overflowing.
fn snap_iv_out(iv: Iv, bits: u32) -> Option<Iv> {
    let unit = 1i128.checked_shl(bits)?;
    let lo_s = iv.0.times(Rational::from_int(unit))?;
    let hi_s = iv.1.times(Rational::from_int(unit))?;
    let lo = Rational::new(floor_rat(lo_s), unit)?;
    let hi = Rational::new(-floor_rat(hi_s.negated()?), unit)?;
    Some((lo, hi))
}

fn snapped_pair(a: Iv, b: Iv) -> (Iv, Iv) {
    match (snap_iv_out(a, 40), snap_iv_out(b, 40)) {
        (Some(x), Some(y)) => (x, y),
        _ => (a, b),
    }
}

fn iv_add(a: Iv, b: Iv) -> Option<Iv> {
    let (a, b) = snapped_pair(a, b);
    Some((a.0.plus(b.0)?, a.1.plus(b.1)?))
}

fn iv_sub(a: Iv, b: Iv) -> Option<Iv> {
    let (a, b) = snapped_pair(a, b);
    Some((a.0.minus(b.1)?, a.1.minus(b.0)?))
}

fn iv_neg(iv: Iv) -> Option<Iv> {
    Some((iv.1.negated()?, iv.0.negated()?))
}

fn iv_mul(a: Iv, b: Iv) -> Option<Iv> {
    let (a, b) = snapped_pair(a, b);
    let corners = [
        a.0.times(b.0)?,
        a.0.times(b.1)?,
        a.1.times(b.0)?,
        a.1.times(b.1)?,
    ];
    let mut lo = corners[0];
    let mut hi = corners[0];
    for c in corners {
        if rat_cmp(c, lo) == Ordering::Less {
            lo = c;
        }
        if rat_cmp(c, hi) == Ordering::Greater {
            hi = c;
        }
    }
    Some((lo, hi))
}

fn iv_div(a: Iv, b: Iv) -> Option<Iv> {
    if iv_contains_zero(b) {
        return None;
    }
    let recip = (Rational::ONE.over(b.1)?, Rational::ONE.over(b.0)?);
    iv_mul(a, recip)
}

fn iv_abs(iv: Iv) -> Option<Iv> {
    if iv.0.numer() >= 0 {
        return Some(iv);
    }
    if iv.1.numer() <= 0 {
        return iv_neg(iv);
    }
    let hi = rat_max(iv.0.negated()?, iv.1);
    Some((Rational::ZERO, hi))
}

fn floor_rat(value: Rational) -> i128 {
    value.numer().div_euclid(value.denom())
}

/// A power of a whole constant interval at a rational exponent. A
/// negative base is read over the reals: only an odd root reaches it,
/// with the sign carried by the numerator. Anything else is refused.
fn iv_pow(base: Iv, expo: Iv) -> Option<Iv> {
    if expo.0 == expo.1 {
        let r = expo.0;
        if r.is_zero() {
            // 0^0 is undefined; any other base to the 0 power is 1.
            if base.0 == Rational::ZERO && base.1 == Rational::ZERO {
                return None;
            }
            if iv_contains_zero(base) {
                return None;
            }
            return Some(iv_point(Rational::ONE));
        }
        if base.0.numer() > 0 {
            return interval_pow_bounds(base, r);
        }
        if base.0 == base.1 {
            return point_pow_iv(base.0, r);
        }
        // A non-point interval reaching negative bases: odd roots only.
        if r.denom() % 2 == 0 {
            return None;
        }
        let p = r.numer();
        if p > 0 {
            return odd_root_pow_iv(base, r);
        }
        let pos = odd_root_pow_iv(base, Rational::new(p.abs(), r.denom())?)?;
        return iv_div(iv_point(Rational::ONE), pos);
    }
    // Both sides vary: only a positive base is monotone enough to bound
    // by the four corners.
    if base.0.numer() <= 0 {
        return None;
    }
    let mut lo: Option<Rational> = None;
    let mut hi: Option<Rational> = None;
    for b in [base.0, base.1] {
        for e in [expo.0, expo.1] {
            let corner = interval_pow_bounds((b, b), e)?;
            lo = Some(match lo {
                None => corner.0,
                Some(v) => rat_min(v, corner.0),
            });
            hi = Some(match hi {
                None => corner.1,
                Some(v) => rat_max(v, corner.1),
            });
        }
    }
    Some((lo?, hi?))
}

/// The power of one exact rational base, as a sound interval.
fn point_pow_iv(base: Rational, r: Rational) -> Option<Iv> {
    if r.is_zero() {
        return if base.is_zero() {
            None
        } else {
            Some(iv_point(Rational::ONE))
        };
    }
    if base.numer() >= 0 {
        return interval_pow_bounds((base, base), r);
    }
    if r.denom() % 2 == 0 {
        return None;
    }
    let mag = interval_pow_bounds((base.negated()?, base.negated()?), r)?;
    if r.numer() % 2 != 0 {
        Some((mag.1.negated()?, mag.0.negated()?))
    } else {
        Some(mag)
    }
}

/// `b^(p/q)` with q odd and p positive over an interval that may cross
/// zero: monotone when p is odd, smallest at the crossing when p is even.
fn odd_root_pow_iv(base: Iv, r: Rational) -> Option<Iv> {
    let lo = point_pow_iv(base.0, r)?;
    let hi = point_pow_iv(base.1, r)?;
    let mut out_lo = rat_min(lo.0, hi.0);
    let mut out_hi = rat_max(lo.1, hi.1);
    if r.numer() % 2 == 0 && iv_contains_zero(base) {
        out_lo = rat_min(out_lo, Rational::ZERO);
        out_hi = rat_max(out_hi, Rational::ZERO);
    }
    Some((out_lo, out_hi))
}



/// `sum` widened by a nonnegative remainder bound, snapped outward to
/// the grid of the sum denominator so no wide product is formed.
/// The multiple of `2^-bits` nearest to `v`, for series summed in
/// fixed point: the snap error is at most half a grid step.
fn nearest_grid(v: Rational, bits: u32) -> Option<Rational> {
    let unit = 1i128.checked_shl(bits)?;
    let scaled = v.times(Rational::from_int(unit))?;
    let shifted = scaled.plus(Rational::new(1, 2)?)?;
    Rational::new(floor_rat(shifted), unit)
}

fn widen_iv(sum: Rational, rem: Rational) -> Option<Iv> {
    let rem = rem.abs_value()?;
    let scaled = rem.numer().checked_mul(sum.denom())?;
    let k = if scaled % rem.denom() == 0 {
        scaled / rem.denom()
    } else {
        scaled / rem.denom() + 1
    };
    let lo_n = sum.numer().checked_sub(k)?;
    let hi_n = sum.numer().checked_add(k)?;
    Some((
        Rational::new(lo_n, sum.denom())?,
        Rational::new(hi_n, sum.denom())?,
    ))
}

/// Sine (odd) or cosine of one rational point by its Taylor sum in
/// fixed point: the angle is snapped to a `2^-20` grid (sine and
/// cosine change by at most the angle change), the terms are carried
/// as integers scaled by `2^76`, and the result is widened by
/// `2^-19`, which covers the snap, the truncation of each term and
/// the dropped tail.
fn trig_point_series(r: Rational, odd: bool) -> Option<Iv> {
    if r.is_zero() {
        return Some(iv_point(if odd {
            Rational::ZERO
        } else {
            Rational::ONE
        }));
    }
    if rat_cmp(r.abs_value()?, Rational::from_int(4)) == Ordering::Greater {
        return None;
    }
    let x = nearest_grid(r, 20)?;
    let (p, q) = (x.numer(), x.denom());
    let p2 = p.checked_mul(p)?;
    let q2 = q.checked_mul(q)?;
    let scale: i128 = 1 << 76;
    let mut term: i128 = if odd {
        scale.checked_mul(p)? / q
    } else {
        scale
    };
    let mut total = term;
    let mut done = term == 0;
    for k in 1..=80u32 {
        let k = i128::from(k);
        let (d1, d2) = if odd {
            (2 * k, 2 * k + 1)
        } else {
            (2 * k - 1, 2 * k)
        };
        let div = q2.checked_mul(d1)?.checked_mul(d2)?;
        term = term.checked_mul(p2)? / div;
        term = term.checked_neg()?;
        if term == 0 {
            done = true;
            break;
        }
        total = total.checked_add(term)?;
    }
    if !done {
        return None;
    }
    widen_iv(Rational::new(total, scale)?, Rational::new(1, 1 << 19)?)
}

fn sin_point_iv(r: Rational) -> Option<Iv> {
    trig_point_series(r, true)
}

fn cos_point_iv(r: Rational) -> Option<Iv> {
    trig_point_series(r, false)
}

/// True when no pole of the tangent family (offset one half) or the
/// cotangent family (offset zero) can lie in the interval, read against
/// the proven bounds for pi.
fn avoids_poles(iv: Iv, half_offset: bool) -> bool {
    let (pi_lo, pi_hi) = pi_bounds();
    let width = match iv.1.minus(iv.0) {
        Some(w) => w,
        None => return false,
    };
    // Poles repeat every pi, so an interval wider than pi holds one.
    if rat_cmp(width, pi_lo) == Ordering::Greater {
        return false;
    }
    let pi_mid = match pi_lo.plus(pi_hi).and_then(|s| s.over(Rational::from_int(2))) {
        Some(v) => v,
        None => return false,
    };
    let k_lo = match iv.0.over(pi_mid) {
        Some(q) => floor_rat(q) - 2,
        None => return false,
    };
    let k_hi = match iv.1.over(pi_mid) {
        Some(q) => floor_rat(q) + 2,
        None => return false,
    };
    if k_hi.saturating_sub(k_lo) > 64 {
        return false;
    }
    let mut k = k_lo;
    while k <= k_hi {
        let mult = if half_offset {
            match Rational::new(2 * k + 1, 2) {
                Some(v) => v,
                None => return false,
            }
        } else {
            Rational::from_int(k)
        };
        let pole = if mult.numer() >= 0 {
            match (mult.times(pi_lo), mult.times(pi_hi)) {
                (Some(a), Some(b)) => (a, b),
                _ => return false,
            }
        } else {
            match (mult.times(pi_hi), mult.times(pi_lo)) {
                (Some(a), Some(b)) => (a, b),
                _ => return false,
            }
        };
        if rat_cmp(pole.0, iv.1) != Ordering::Greater
            && rat_cmp(iv.0, pole.1) != Ordering::Greater
        {
            return false;
        }
        k += 1;
    }
    true
}

/// Shift an argument interval by a whole number of turns into the range
/// near zero. The shift uses the pi bounds, so the result soundly
/// covers every shifted true argument.
fn trig_reduce(iv: Iv) -> Option<Iv> {
    let (pi_lo, pi_hi) = pi_bounds();
    let pi_mid = pi_lo.plus(pi_hi)?.over(Rational::from_int(2))?;
    let mid = iv.0.plus(iv.1)?.over(Rational::from_int(2))?;
    let turns = mid.over(pi_mid.times(Rational::from_int(2))?)?;
    let shifted = turns.plus(Rational::new(1, 2)?)?;
    let k = floor_rat(shifted);
    if k.abs() > 64 {
        return None;
    }
    let two_k = Rational::from_int(2 * k);
    if k >= 0 {
        Some((iv.0.minus(two_k.times(pi_hi)?)?, iv.1.minus(two_k.times(pi_lo)?)?))
    } else {
        Some((iv.0.minus(two_k.times(pi_lo)?)?, iv.1.minus(two_k.times(pi_hi)?)?))
    }
}

/// Does the interval for `mult * pi` meet `iv`?
fn pi_multiple_meets(mult: Rational, iv: Iv) -> bool {
    let (pi_lo, pi_hi) = pi_bounds();
    let pole = if mult.numer() >= 0 {
        match (mult.times(pi_lo), mult.times(pi_hi)) {
            (Some(a), Some(b)) => (a, b),
            _ => return false,
        }
    } else {
        match (mult.times(pi_hi), mult.times(pi_lo)) {
            (Some(a), Some(b)) => (a, b),
            _ => return false,
        }
    };
    rat_cmp(pole.0, iv.1) != Ordering::Greater
        && rat_cmp(iv.0, pole.1) != Ordering::Greater
}

fn sin_iv(iv: Iv) -> Option<Iv> {
    if iv.0 == Rational::ZERO && iv.1 == Rational::ZERO {
        return Some(iv_point(Rational::ZERO));
    }
    let wide = iv.1.minus(iv.0).map(|w| rat_cmp(w, Rational::from_int(7)));
    if wide.is_some_and(|o| o != Ordering::Less) {
        return Some((Rational::from_int(-1), Rational::ONE));
    }
    let red = trig_reduce(iv).unwrap_or(iv);
    let (Some(lo_iv), Some(hi_iv)) = (sin_point_iv(red.0), sin_point_iv(red.1)) else {
        return Some((Rational::from_int(-1), Rational::ONE));
    };
    let mut lo = rat_min(lo_iv.0, hi_iv.0);
    let mut hi = rat_max(lo_iv.1, hi_iv.1);
    for j in -2i128..=2 {
        // sin peaks at pi/2 and bottoms at 3*pi/2, plus whole turns.
        if pi_multiple_meets(Rational::new(1 + 4 * j, 2)?, red) {
            hi = rat_max(hi, Rational::ONE);
        }
        if pi_multiple_meets(Rational::new(3 + 4 * j, 2)?, red) {
            lo = rat_min(lo, Rational::from_int(-1));
        }
    }
    Some((rat_max(lo, Rational::from_int(-1)), rat_min(hi, Rational::ONE)))
}

fn cos_iv(iv: Iv) -> Option<Iv> {
    if iv.0 == Rational::ZERO && iv.1 == Rational::ZERO {
        return Some(iv_point(Rational::ONE));
    }
    let wide = iv.1.minus(iv.0).map(|w| rat_cmp(w, Rational::from_int(7)));
    if wide.is_some_and(|o| o != Ordering::Less) {
        return Some((Rational::from_int(-1), Rational::ONE));
    }
    let red = trig_reduce(iv).unwrap_or(iv);
    let (Some(lo_iv), Some(hi_iv)) = (cos_point_iv(red.0), cos_point_iv(red.1)) else {
        return Some((Rational::from_int(-1), Rational::ONE));
    };
    let mut lo = rat_min(lo_iv.0, hi_iv.0);
    let mut hi = rat_max(lo_iv.1, hi_iv.1);
    for j in -2i128..=2 {
        if pi_multiple_meets(Rational::from_int(2 * j), red) {
            hi = rat_max(hi, Rational::ONE);
        }
        if pi_multiple_meets(Rational::from_int(1 + 2 * j), red) {
            lo = rat_min(lo, Rational::from_int(-1));
        }
    }
    Some((rat_max(lo, Rational::from_int(-1)), rat_min(hi, Rational::ONE)))
}



/// Arctangent of one rational point in [0, 1] by the alternating
/// series over one common denominator. The terms decrease, so the
/// tail is at most the first omitted term. At 1 the value is pi/4.
fn atan_small_iv(a: Rational) -> Option<Iv> {
    if a.is_zero() {
        return Some(iv_point(Rational::ZERO));
    }
    if a == Rational::ONE {
        let (pi_lo, pi_hi) = pi_bounds();
        return Some((
            pi_lo.over(Rational::from_int(4))?,
            pi_hi.over(Rational::from_int(4))?,
        ));
    }
    if rat_cmp(a.abs_value()?, Rational::ONE) == Ordering::Greater {
        return None;
    }
    // The alternating series in fixed point, snapped to a `2^-20`
    // grid; arctangent changes by at most the argument change, and
    // the `2^-19` widening covers snap, truncation and tail. A point
    // too close to one for the sum to settle in 400 steps stays grey.
    let x = nearest_grid(a, 20)?;
    let (p, q) = (x.numer(), x.denom());
    let p2 = p.checked_mul(p)?;
    let q2 = q.checked_mul(q)?;
    let scale: i128 = 1 << 76;
    let mut term: i128 = scale.checked_mul(p)? / q;
    let mut total = term;
    let mut done = term == 0;
    for k in 1..=400i128 {
        let step = term.checked_mul(p2)? / q2;
        let step = step.checked_mul(2 * k - 1)? / (2 * k + 1);
        term = step.checked_neg()?;
        if term == 0 {
            done = true;
            break;
        }
        total = total.checked_add(term)?;
    }
    if !done {
        return None;
    }
    widen_iv(Rational::new(total, scale)?, Rational::new(1, 1 << 19)?)
}

/// Natural logarithm of one positive rational point. The shared
/// atanh bounds are used when they manage; otherwise the same series
/// is summed over one common denominator, with the geometric tail
/// bound for the terms the exact integers cannot reach.
fn ln_point_iv(value: Rational) -> Option<Iv> {
    if value.numer() <= 0 {
        return None;
    }
    if value == Rational::ONE {
        return Some(iv_point(Rational::ZERO));
    }
    if rat_cmp(value, Rational::ONE) == Ordering::Less {
        let flipped = ln_point_iv(Rational::ONE.over(value)?)?;
        return Some((flipped.1.negated()?, flipped.0.negated()?));
    }
    if let Some(bounds) = ln_bounds(value) {
        return Some(bounds);
    }
    // Reduce by powers of two into `[1, 2]`, where the atanh series
    // settles quickly, and add back whole `ln 2` pieces.
    let mut scaled = value;
    let mut pieces: i128 = 0;
    while rat_cmp(scaled, Rational::from_int(2)) == Ordering::Greater {
        scaled = scaled.over(Rational::from_int(2))?;
        pieces = pieces.checked_add(1)?;
        if pieces > 256 {
            return None;
        }
    }
    let base = ln_atanh_iv(scaled)?;
    if pieces == 0 {
        return Some(base);
    }
    let two = Rational::from_int(2);
    let ln_two = match ln_bounds(two) {
        Some(b) => b,
        None => ln_atanh_iv(two)?,
    };
    let add_lo = ln_two.0.times(Rational::from_int(pieces))?;
    let add_hi = ln_two.1.times(Rational::from_int(pieces))?;
    Some((base.0.plus(add_lo)?, base.1.plus(add_hi)?))
}

/// Natural logarithm of a point in `[1, 2]` by the atanh series in
/// fixed point: `y = (v-1)/(v+1)` is snapped to a `2^-20` grid and
/// stays under `1/3`, where `d(ln)/dy` is under three, so a `2^-16`
/// widening covers snap, truncation and tail.
fn ln_atanh_iv(value: Rational) -> Option<Iv> {
    let y = value.minus(Rational::ONE)?.over(value.plus(Rational::ONE)?)?;
    if y.numer() < 0 {
        return None;
    }
    let ys = nearest_grid(y, 20)?;
    if rat_cmp(ys, Rational::new(1, 3)?) == Ordering::Greater {
        return None;
    }
    let (p, q) = (ys.numer(), ys.denom());
    let p2 = p.checked_mul(p)?;
    let q2 = q.checked_mul(q)?;
    let scale: i128 = 1 << 76;
    let mut term: i128 = scale.checked_mul(p)? / q;
    let mut total = term;
    let mut done = term == 0;
    for k in 1..=400i128 {
        let step = term.checked_mul(p2)? / q2;
        term = step.checked_mul(2 * k - 1)? / (2 * k + 1);
        if term == 0 {
            done = true;
            break;
        }
        total = total.checked_add(term)?;
    }
    if !done {
        return None;
    }
    let doubled = Rational::new(total, scale)?.times(Rational::from_int(2))?;
    widen_iv(doubled, Rational::new(1, 1 << 16)?)
}

/// `e^x` at one point in `[8, -8]` by its Taylor sum in fixed
/// point: the point is snapped to a `2^-40` grid, the terms are
/// integers scaled by `2^60`, and a `2^-24` widening covers the snap
/// (at most `2^-29` of value), truncation and tail.
fn exp_point_iv(x: Rational) -> Option<Iv> {
    if rat_cmp(x.abs_value()?, Rational::from_int(8)) == Ordering::Greater {
        return None;
    }
    let xs = nearest_grid(x, 40)?;
    let (p, q) = (xs.numer(), xs.denom());
    let scale: i128 = 1 << 60;
    let mut term: i128 = scale;
    let mut total: i128 = scale;
    let mut done = false;
    for k in 1..=300i128 {
        term = term.checked_mul(p)? / q.checked_mul(k)?;
        if term == 0 {
            done = true;
            break;
        }
        total = total.checked_add(term)?;
    }
    if !done {
        return None;
    }
    widen_iv(Rational::new(total, scale)?, Rational::new(1, 1 << 24)?)
}

fn exp_iv(iv: Iv) -> Option<Iv> {
    let lo = exp_point_iv(iv.0)?;
    let hi = exp_point_iv(iv.1)?;
    Some((lo.0, hi.1))
}

fn atan_point_iv(r: Rational) -> Option<Iv> {
    if r.is_zero() {
        return Some(iv_point(Rational::ZERO));
    }
    let neg = r.numer() < 0;
    let a = if neg { r.negated()? } else { r };
    let mag = if rat_cmp(a, Rational::ONE) == Ordering::Greater {
        let small = atan_small_iv(Rational::ONE.over(a)?)?;
        let (pi_lo, pi_hi) = pi_bounds();
        let half_lo = pi_lo.over(Rational::from_int(2))?;
        let half_hi = pi_hi.over(Rational::from_int(2))?;
        (half_lo.minus(small.1)?, half_hi.minus(small.0)?)
    } else {
        atan_small_iv(a)?
    };
    if neg {
        Some((mag.1.negated()?, mag.0.negated()?))
    } else {
        Some(mag)
    }
}

fn atan_iv(iv: Iv) -> Option<Iv> {
    let lo = atan_point_iv(iv.0)?;
    let hi = atan_point_iv(iv.1)?;
    Some((rat_min(lo.0, hi.0), rat_max(lo.1, hi.1)))
}

/// Evaluate a constant expression to a sound interval when one can
/// be formed, with a flag for whether every domain condition holds
/// strictly at this point (a denominator clear of zero, a logarithm
/// argument above zero, a radicand above zero, a tangent argument
/// clear of its poles). The flag is what continuity at the
/// substituted point rests on; without an interval the flag can
/// still speak for structure, but becomes false wherever a condition
/// needs the missing bound.
fn const_eval(expr: &Expr, depth: u32) -> (Option<Iv>, bool) {
    if depth > 48 {
        return (None, false);
    }
    match expr {
        Expr::Number(v) => (Some(iv_point(*v)), true),
        Expr::Pi => (Some(pi_bounds()), true),
        Expr::E => (euler_bounds(), true),
        Expr::X => (None, false),
        Expr::Neg(inner) => {
            let (iv, ok) = const_eval(inner, depth + 1);
            (iv.and_then(iv_neg), ok)
        }
        Expr::Add(a, b) => {
            let (ia, oka) = const_eval(a, depth + 1);
            let (ib, okb) = const_eval(b, depth + 1);
            (
                match (ia, ib) {
                    (Some(x), Some(z)) => iv_add(x, z),
                    _ => None,
                },
                oka && okb,
            )
        }
        Expr::Sub(a, b) => {
            let (ia, oka) = const_eval(a, depth + 1);
            let (ib, okb) = const_eval(b, depth + 1);
            (
                match (ia, ib) {
                    (Some(x), Some(z)) => iv_sub(x, z),
                    _ => None,
                },
                oka && okb,
            )
        }
        Expr::Mul(a, b) => {
            let (ia, oka) = const_eval(a, depth + 1);
            let (ib, okb) = const_eval(b, depth + 1);
            (
                match (ia, ib) {
                    (Some(x), Some(z)) => iv_mul(x, z),
                    _ => None,
                },
                oka && okb,
            )
        }
        Expr::Div(a, b) => {
            let (ia, oka) = const_eval(a, depth + 1);
            let (ib, okb) = const_eval(b, depth + 1);
            let clear = ib.is_some_and(|v| iv_excludes(v, Rational::ZERO));
            (
                match (ia, ib) {
                    (Some(x), Some(z)) => iv_div(x, z),
                    _ => None,
                },
                oka && okb && clear,
            )
        }
        Expr::Abs(inner) => {
            let (iv, ok) = const_eval(inner, depth + 1);
            (iv.and_then(iv_abs), ok)
        }
        Expr::Pow(base, by) => {
            let (ib, okb) = const_eval(base, depth + 1);
            let iv = ib.and_then(|v| iv_pow(v, iv_point(Rational::from_int(i128::from(*by)))));
            let domain = match ib {
                Some(v) => {
                    if *by <= 0 {
                        iv_excludes(v, Rational::ZERO)
                    } else {
                        true
                    }
                }
                None => *by > 0,
            };
            (iv, okb && domain)
        }
        Expr::Sqrt(inner) => {
            let (iv, ok) = const_eval(inner, depth + 1);
            let root = iv.and_then(|v| {
                if v.0.numer() < 0 {
                    None
                } else if v.0 == v.1 {
                    match v.0.exact_sqrt() {
                        Some(r) => Some(iv_point(r)),
                        None => match (kth_root_bounds(v.0, 2), kth_root_bounds(v.1, 2)) {
                            (Some(a), Some(b)) => Some((a.0, b.1)),
                            _ => None,
                        },
                    }
                } else {
                    match (kth_root_bounds(v.0, 2), kth_root_bounds(v.1, 2)) {
                        (Some(a), Some(b)) => Some((a.0, b.1)),
                        _ => None,
                    }
                }
            });
            let strict = iv.is_some_and(|v| v.0.numer() > 0);
            (root, ok && strict)
        }
        Expr::Exp(base, by) => {
            let (ib, okb) = const_eval(base, depth + 1);
            let (ie, oke) = const_eval(by, depth + 1);
            let iv = if matches!(base.as_ref(), Expr::E) {
                ie.and_then(exp_iv)
            } else {
                match (ib, ie) {
                    (Some(x), Some(z)) => iv_pow(x, z),
                    _ => None,
                }
            };
            let base_zero_bad = matches!(
                (ib, ie),
                (Some(b), Some(e))
                    if b.0.is_zero() && b.1.is_zero()
                        && e.0 == e.1
                        && rat_cmp(e.0, Rational::ZERO) != Ordering::Greater
            );
            let domain = if matches!(base.as_ref(), Expr::E)
                || ie.is_some_and(|e| e.0 == e.1 && e.0.denom() % 2 == 1)
            {
                !base_zero_bad
            } else {
                ib.is_some_and(|b| b.0.numer() > 0)
            };
            (iv, okb && oke && domain)
        }
        Expr::Log { base, arg } => {
            let (iarg, okarg) = const_eval(arg, depth + 1);
            let arg_ok = iarg.is_some_and(|v| v.0.numer() > 0);
            if matches!(base.as_ref(), Expr::E) {
                let iv = iarg.and_then(|v| {
                    if v.0.numer() <= 0 {
                        None
                    } else {
                        match (ln_point_iv(v.0), ln_point_iv(v.1)) {
                            (Some(a), Some(b)) => Some((a.0, b.1)),
                            _ => None,
                        }
                    }
                });
                return (iv, okarg && arg_ok);
            }
            let (ibase, okbase) = const_eval(base, depth + 1);
            let base_ok = okbase
                && ibase.is_some_and(|v| v.0.numer() > 0 && iv_excludes(v, Rational::ONE));
            let iv = match (iarg, ibase) {
                (Some(a), Some(b)) if a.0.numer() > 0 && b.0 == b.1 => {
                    match (ln_point_iv(a.0), ln_point_iv(a.1), ln_point_iv(b.0)) {
                        (Some(la), Some(lb), Some(lbase)) => {
                            iv_div((la.0, lb.1), lbase)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            (iv, okarg && arg_ok && base_ok)
        }
        Expr::Sin(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            (iv.and_then(sin_iv), ok)
        }
        Expr::Cos(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            (iv.and_then(cos_iv), ok)
        }
        Expr::Tan(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            let clear = iv.is_some_and(|v| avoids_poles(v, true));
            let value = iv.and_then(|v| {
                if avoids_poles(v, true) {
                    iv_div(sin_iv(v)?, cos_iv(v)?)
                } else {
                    None
                }
            });
            (value, ok && clear)
        }
        Expr::Sec(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            let clear = iv.is_some_and(|v| avoids_poles(v, true));
            let value = iv.and_then(|v| {
                if avoids_poles(v, true) {
                    iv_div(iv_point(Rational::ONE), cos_iv(v)?)
                } else {
                    None
                }
            });
            (value, ok && clear)
        }
        Expr::Csc(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            let clear = iv.is_some_and(|v| avoids_poles(v, false));
            let value = iv.and_then(|v| {
                if avoids_poles(v, false) {
                    iv_div(iv_point(Rational::ONE), sin_iv(v)?)
                } else {
                    None
                }
            });
            (value, ok && clear)
        }
        Expr::Cot(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            let clear = iv.is_some_and(|v| avoids_poles(v, false));
            let value = iv.and_then(|v| {
                if avoids_poles(v, false) {
                    iv_div(cos_iv(v)?, sin_iv(v)?)
                } else {
                    None
                }
            });
            (value, ok && clear)
        }
        Expr::Asin(arg) | Expr::Acos(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            let inside = iv.is_some_and(|v| {
                v.0.numer() > -v.0.denom() && v.1.numer() < v.1.denom()
            });
            (None, ok && inside)
        }
        Expr::Atan(arg) => {
            let (iv, ok) = const_eval(arg, depth + 1);
            (iv.and_then(atan_iv), ok)
        }
        Expr::Angle(inner, unit) => {
            let (iv, ok) = const_eval(inner, depth + 1);
            match unit {
                AngleUnit::Radians => (iv, ok),
                AngleUnit::Degrees => {
                    let (pi_lo, pi_hi) = pi_bounds();
                    let scale = match (
                        pi_lo.over(Rational::from_int(180)),
                        pi_hi.over(Rational::from_int(180)),
                    ) {
                        (Some(a), Some(b)) => Some((a, b)),
                        _ => None,
                    };
                    let scaled = match (iv, scale) {
                        (Some(v), Some(s)) => iv_mul(v, s),
                        _ => None,
                    };
                    (scaled, ok)
                }
            }
        }
    }
}

fn const_interval(expr: &Expr) -> Option<Iv> {
    const_eval(expr, 0).0
}

// ---------------------------------------------------------------------
// A canonical written form for constant expressions: rational
// arithmetic folded, every sum and product flattened with its pieces
// in a fixed order, signs pulled out of even and odd functions the
// same way on both sides. Two constants with the same text here are
// equal; the text is also what a proved limit is reported with.

fn render_const(expr: &Expr, depth: u32) -> String {
    if depth > 24 {
        return "?".to_string();
    }
    match expr {
        Expr::Number(v) => rat_text(*v),
        Expr::Pi => "pi".to_string(),
        Expr::E => "e".to_string(),
        Expr::X => "x".to_string(),
        Expr::Neg(inner) => format!("-{}", render_factor(inner, depth + 1)),
        Expr::Add(a, b) => format!(
            "{}{}",
            render_const(a, depth + 1),
            render_signed(b, '+', depth + 1)
        ),
        Expr::Sub(a, b) => format!(
            "{}{}",
            render_const(a, depth + 1),
            render_signed(b, '-', depth + 1)
        ),
        Expr::Mul(a, b) => format!(
            "{}*{}",
            render_factor(a, depth + 1),
            render_factor(b, depth + 1)
        ),
        Expr::Div(a, b) => format!(
            "{}/{}",
            render_catalog_factor(a, depth + 1),
            render_factor(b, depth + 1)
        ),
        Expr::Pow(base, by) => {
            if *by >= 0 {
                format!("{}^{}", render_factor(base, depth + 1), by)
            } else {
                format!("{}^({})", render_factor(base, depth + 1), by)
            }
        }
        Expr::Exp(base, by) => format!(
            "{}^({})",
            render_factor(base, depth + 1),
            render_const(by, depth + 1)
        ),
        Expr::Sqrt(inner) => format!("sqrt({})", render_const(inner, depth + 1)),
        Expr::Abs(inner) => format!("abs({})", render_const(inner, depth + 1)),
        Expr::Sin(a) => format!("sin({})", render_const(a, depth + 1)),
        Expr::Cos(a) => format!("cos({})", render_const(a, depth + 1)),
        Expr::Tan(a) => format!("tan({})", render_const(a, depth + 1)),
        Expr::Sec(a) => format!("sec({})", render_const(a, depth + 1)),
        Expr::Csc(a) => format!("csc({})", render_const(a, depth + 1)),
        Expr::Cot(a) => format!("cot({})", render_const(a, depth + 1)),
        Expr::Asin(a) => format!("asin({})", render_const(a, depth + 1)),
        Expr::Acos(a) => format!("acos({})", render_const(a, depth + 1)),
        Expr::Atan(a) => format!("atan({})", render_const(a, depth + 1)),
        Expr::Log { base, arg } => {
            if matches!(base.as_ref(), Expr::E) {
                format!("ln({})", render_const(arg, depth + 1))
            } else {
                format!(
                    "log{}({})",
                    render_factor(base, depth + 1),
                    render_const(arg, depth + 1)
                )
            }
        }
        Expr::Angle(inner, unit) => match unit {
            AngleUnit::Degrees => format!("{}deg", render_const(inner, depth + 1)),
            AngleUnit::Radians => render_const(inner, depth + 1),
        },
    }
}

fn render_signed(expr: &Expr, sign: char, depth: u32) -> String {
    match expr {
        Expr::Neg(inner) => format!("-{}", render_term(inner, depth + 1)),
        Expr::Number(v) if v.numer() < 0 => {
            let mag = v.negated().unwrap_or(*v);
            if sign == '+' {
                format!("-{}", rat_text(mag))
            } else {
                format!("+{}", rat_text(mag))
            }
        }
        _ => format!("{}{}", sign, render_term(expr, depth + 1)),
    }
}

fn render_term(expr: &Expr, depth: u32) -> String {
    match expr {
        Expr::Add(a, b) => format!(
            "({}{})",
            render_const(a, depth + 1),
            render_signed(b, '+', depth + 1)
        ),
        Expr::Sub(a, b) => format!(
            "({}{})",
            render_const(a, depth + 1),
            render_signed(b, '-', depth + 1)
        ),
        _ => render_const(expr, depth),
    }
}

fn render_factor(expr: &Expr, depth: u32) -> String {
    match expr {
        Expr::Add(..) | Expr::Sub(..) => format!("({})", render_const(expr, depth + 1)),
        Expr::Neg(inner) => format!("-{}", render_factor(inner, depth + 1)),
        _ => render_const(expr, depth),
    }
}

fn render_catalog_factor(expr: &Expr, depth: u32) -> String {
    render_factor(expr, depth)
}

fn collect_sum_terms<'a>(expr: &'a Expr, sign: i32, out: &mut Vec<(i32, &'a Expr)>, depth: u32) {
    if depth > 200 {
        out.push((sign, expr));
        return;
    }
    match expr {
        Expr::Add(a, b) => {
            collect_sum_terms(a, sign, out, depth + 1);
            collect_sum_terms(b, sign, out, depth + 1);
        }
        Expr::Sub(a, b) => {
            collect_sum_terms(a, sign, out, depth + 1);
            collect_sum_terms(b, -sign, out, depth + 1);
        }
        Expr::Neg(inner) => collect_sum_terms(inner, -sign, out, depth + 1),
        _ => out.push((sign, expr)),
    }
}

fn collect_product_terms<'a>(
    expr: &'a Expr,
    sign: i32,
    negated: &mut bool,
    out: &mut Vec<(i32, &'a Expr)>,
    depth: u32,
) {
    if depth > 200 {
        out.push((sign, expr));
        return;
    }
    match expr {
        Expr::Mul(a, b) => {
            collect_product_terms(a, sign, negated, out, depth + 1);
            collect_product_terms(b, sign, negated, out, depth + 1);
        }
        Expr::Div(a, b) => {
            collect_product_terms(a, sign, negated, out, depth + 1);
            collect_product_terms(b, -sign, negated, out, depth + 1);
        }
        Expr::Neg(inner) => {
            *negated = !*negated;
            collect_product_terms(inner, sign, negated, out, depth + 1);
        }
        _ => out.push((sign, expr)),
    }
}

/// Rebuild a flat sum from signed, already normalized terms: numbers
/// fold into one, the rest stand in rendered order.
fn rebuild_sum(terms: Vec<(i32, Expr)>) -> Expr {
    let mut number_sum = Rational::ZERO;
    let mut have_number = false;
    let mut rest: Vec<(i32, Expr)> = Vec::new();
    for (sign, term) in terms {
        match term {
            Expr::Number(v) => {
                let add = if sign < 0 {
                    v.negated()
                } else {
                    Some(v)
                };
                let folded = add.and_then(|x| number_sum.plus(x));
                match folded {
                    Some(s) => {
                        number_sum = s;
                        have_number = true;
                    }
                    None => rest.push((sign, Expr::Number(v))),
                }
            }
            Expr::Neg(inner) => rest.push((-sign, *inner)),
            other => rest.push((sign, other)),
        }
    }
    if have_number && (!number_sum.is_zero() || rest.is_empty()) {
        rest.push((1, Expr::Number(number_sum)));
    }
    if rest.is_empty() {
        return Expr::Number(Rational::ZERO);
    }
    rest.sort_by_key(|a| render_const(&a.1, 0));
    let mut iter = rest.into_iter();
    let (first_sign, first) = iter.next().unwrap_or((1, Expr::Number(Rational::ZERO)));
    let mut acc = if first_sign < 0 {
        Expr::Neg(Box::new(first))
    } else {
        first
    };
    for (sign, term) in iter {
        acc = if sign < 0 {
            Expr::Sub(Box::new(acc), Box::new(term))
        } else {
            Expr::Add(Box::new(acc), Box::new(term))
        };
    }
    acc
}

/// Split `q^r` for a positive rational base and exponent into the
/// whole-power factor and the fractional remainder, so that
/// `2^(4/3)` and `2*2^(1/3)` land on the same written form.
fn exp_split_pieces(q: Rational, r: Rational) -> Vec<Expr> {
    let whole = Expr::Exp(
        Box::new(Expr::Number(q)),
        Box::new(Expr::Number(r)),
    );
    let int_part = floor_rat(r);
    let frac = match r.minus(Rational::from_int(int_part)) {
        Some(v) => v,
        None => return vec![whole],
    };
    let mut pieces: Vec<Expr> = Vec::new();
    if int_part != 0 {
        match rational_power(q, Rational::from_int(int_part)) {
            Some(v) => pieces.push(Expr::Number(v)),
            None => return vec![whole],
        }
    }
    if frac.is_zero() {
        if pieces.is_empty() {
            pieces.push(whole);
        }
    } else if frac.numer() == 1 && frac.denom() == 2 {
        pieces.push(Expr::Sqrt(Box::new(Expr::Number(q))));
    } else {
        pieces.push(Expr::Exp(
            Box::new(Expr::Number(q)),
            Box::new(Expr::Number(frac)),
        ));
    }
    pieces
}

fn add_group(atom: Expr, delta: i64, groups: &mut Vec<(Expr, i64)>) -> bool {
    if delta == 0 {
        return true;
    }
    for g in groups.iter_mut() {
        if g.0 == atom {
            return match g.1.checked_add(delta) {
                Some(v) if v.abs() <= 128 => {
                    g.1 = v;
                    true
                }
                _ => false,
            };
        }
    }
    groups.push((atom, delta));
    true
}

/// Fold one normalized factor into a product being rebuilt. Returns
/// false when a bound is exceeded and the caller must fall back to
/// the merely child-normalized product.
fn absorb_factor(
    expr: Expr,
    sign: i32,
    coeff: &mut Rational,
    groups: &mut Vec<(Expr, i64)>,
    depth: u32,
) -> bool {
    if depth > 40 {
        return false;
    }
    match expr {
        Expr::Number(v) => {
            let c = if sign < 0 {
                match Rational::ONE.over(v) {
                    Some(x) => x,
                    None => return false,
                }
            } else {
                v
            };
            match coeff.times(c) {
                Some(x) => {
                    *coeff = x;
                    true
                }
                None => false,
            }
        }
        Expr::Neg(inner) => match coeff.negated() {
            Some(x) => {
                *coeff = x;
                absorb_factor(*inner, sign, coeff, groups, depth + 1)
            }
            None => false,
        },
        Expr::Mul(a, b) => {
            absorb_factor(*a, sign, coeff, groups, depth + 1)
                && absorb_factor(*b, sign, coeff, groups, depth + 1)
        }
        Expr::Div(a, b) => {
            absorb_factor(*a, sign, coeff, groups, depth + 1)
                && absorb_factor(*b, -sign, coeff, groups, depth + 1)
        }
        Expr::Pow(b, k) => match i64::from(k).checked_mul(i64::from(sign)) {
            Some(d) => add_group(*b, d, groups),
            None => false,
        },
        Expr::Exp(b, e) => {
            if let (Expr::Number(q), Expr::Number(r)) = (&*b, &*e) {
                if q.numer() > 0 {
                    let (q, r) = (*q, *r);
                    for piece in exp_split_pieces(q, r) {
                        if !absorb_factor(piece, sign, coeff, groups, depth + 1) {
                            return false;
                        }
                    }
                    return true;
                }
            }
            add_group(Expr::Exp(b, e), i64::from(sign), groups)
        }
        other => add_group(other, i64::from(sign), groups),
    }
}

fn rebuild_product(coeff: Rational, groups: Vec<(Expr, i64)>) -> Expr {
    if coeff.is_zero() {
        return Expr::Number(Rational::ZERO);
    }
    let mut kept: Vec<(Expr, i64)> = groups.into_iter().filter(|(_, e)| *e != 0).collect();
    kept.sort_by_key(|a| render_const(&a.0, 0));
    let mut num: Vec<Expr> = Vec::new();
    let mut den: Vec<Expr> = Vec::new();
    if coeff != Rational::ONE {
        num.push(Expr::Number(coeff));
    }
    for (atom, exp) in kept {
        let mag = exp.unsigned_abs();
        let factor = if mag == 1 {
            atom
        } else {
            match i32::try_from(mag) {
                Ok(k) => Expr::Pow(Box::new(atom), k),
                Err(_) => atom,
            }
        };
        if exp > 0 {
            num.push(factor);
        } else {
            den.push(factor);
        }
    }
    let chain = |factors: Vec<Expr>| -> Expr {
        let mut iter = factors.into_iter();
        let first = iter.next().unwrap_or(Expr::Number(Rational::ONE));
        iter.fold(first, |acc, f| Expr::Mul(Box::new(acc), Box::new(f)))
    };
    if den.is_empty() {
        if num.is_empty() {
            Expr::Number(Rational::ONE)
        } else {
            chain(num)
        }
    } else {
        let numerator = if num.is_empty() {
            Expr::Number(Rational::ONE)
        } else {
            chain(num)
        };
        Expr::Div(Box::new(numerator), Box::new(chain(den)))
    }
}

fn normalize_sum_raw(expr: &Expr, depth: u32) -> Expr {
    let mut raw: Vec<(i32, &Expr)> = Vec::new();
    collect_sum_terms(expr, 1, &mut raw, 0);
    let terms: Vec<(i32, Expr)> = raw
        .into_iter()
        .map(|(s, t)| (s, const_normalize(t, depth + 1)))
        .collect();
    rebuild_sum(terms)
}

/// Whether a product tree (through negations) has a plain zero
/// factor. A zero in a denominator does not count: the walk never
/// descends into a division.
fn product_has_zero_factor(expr: &Expr) -> bool {
    match expr {
        Expr::Number(v) => v.is_zero(),
        Expr::Neg(inner) => product_has_zero_factor(inner),
        Expr::Mul(a, b) => product_has_zero_factor(a) || product_has_zero_factor(b),
        _ => false,
    }
}

fn normalize_product_raw(expr: &Expr, depth: u32) -> Expr {
    let mut raw: Vec<(i32, &Expr)> = Vec::new();
    let mut negated = false;
    collect_product_terms(expr, 1, &mut negated, &mut raw, 0);
    let mut coeff = Rational::ONE;
    let mut groups: Vec<(Expr, i64)> = Vec::new();
    for (sign, factor) in raw {
        let nf = const_normalize(factor, depth + 1);
        if !absorb_factor(nf, sign, &mut coeff, &mut groups, 0) {
            return normalize_children_only(expr, depth + 1);
        }
    }
    if negated {
        match coeff.negated() {
            Some(c) => coeff = c,
            None => return normalize_children_only(expr, depth + 1),
        }
    }
    rebuild_product(coeff, groups)
}

fn normalize_children_only(expr: &Expr, depth: u32) -> Expr {
    match expr {
        Expr::Neg(a) => Expr::Neg(Box::new(const_normalize(a, depth + 1))),
        Expr::Mul(a, b) => Expr::Mul(
            Box::new(const_normalize(a, depth + 1)),
            Box::new(const_normalize(b, depth + 1)),
        ),
        Expr::Div(a, b) => Expr::Div(
            Box::new(const_normalize(a, depth + 1)),
            Box::new(const_normalize(b, depth + 1)),
        ),
        other => const_normalize(other, depth + 1),
    }
}

fn normalize_neg(node: Expr, depth: u32) -> Expr {
    if depth > 48 {
        return Expr::Neg(Box::new(node));
    }
    match &node {
        Expr::Number(v) => match v.negated() {
            Some(x) => Expr::Number(x),
            None => Expr::Neg(Box::new(node)),
        },
        Expr::Neg(inner) => (**inner).clone(),
        Expr::Add(..) | Expr::Sub(..) => {
            let mut raw: Vec<(i32, &Expr)> = Vec::new();
            collect_sum_terms(&node, -1, &mut raw, 0);
            rebuild_sum(raw.into_iter().map(|(s, t)| (s, t.clone())).collect())
        }
        Expr::Mul(..) | Expr::Div(..) => {
            normalize_product_raw(&Expr::Neg(Box::new(node)), depth + 1)
        }
        _ => Expr::Neg(Box::new(node)),
    }
}

fn fold_atom_value(node: &Expr) -> Option<Expr> {
    const_value(node)
        .and_then(|v| v.as_rational())
        .map(Expr::Number)
}

fn trig_node(kind: u8, arg: Expr) -> Expr {
    let boxed = Box::new(arg);
    match kind {
        0 => Expr::Sin(boxed),
        1 => Expr::Cos(boxed),
        2 => Expr::Tan(boxed),
        3 => Expr::Sec(boxed),
        4 => Expr::Csc(boxed),
        _ => Expr::Cot(boxed),
    }
}

/// Normalize one trig application on an already normalized argument:
/// exact special angles fold, and a negated argument drops out of an
/// even function or moves outside an odd one.
fn normalize_trig(kind: u8, arg: Expr) -> Expr {
    let even = matches!(kind, 1 | 3);
    let node = trig_node(kind, arg.clone());
    if let Some(folded) = fold_atom_value(&node) {
        return folded;
    }
    match &arg {
        Expr::Number(v) if v.numer() < 0 => {
            let mag = match v.negated() {
                Some(m) => m,
                None => return node,
            };
            let inner = trig_node(kind, Expr::Number(mag));
            if even {
                inner
            } else {
                Expr::Neg(Box::new(inner))
            }
        }
        Expr::Neg(inner) => {
            let inner_node = trig_node(kind, (**inner).clone());
            if even {
                inner_node
            } else {
                Expr::Neg(Box::new(inner_node))
            }
        }
        Expr::Number(v) if v.is_zero() => match kind {
            0 | 2 => Expr::Number(Rational::ZERO),
            1 | 3 => Expr::Number(Rational::ONE),
            _ => node,
        },
        _ => node,
    }
}

/// The canonical form of a constant expression. Only rewrites that
/// preserve the real value are applied, and the entry folds any
/// exactly rational value outright.
fn const_normalize(expr: &Expr, depth: u32) -> Expr {
    if depth > 40 {
        return expr.clone();
    }
    if let Some(r) = expr.constant() {
        return Expr::Number(r);
    }
    match expr {
        Expr::Number(_) | Expr::Pi | Expr::E | Expr::X => expr.clone(),
        Expr::Neg(inner) => normalize_neg(const_normalize(inner, depth + 1), depth + 1),
        Expr::Add(..) | Expr::Sub(..) => normalize_sum_raw(expr, depth),
        Expr::Mul(..) | Expr::Div(..) => {
            let out = normalize_product_raw(expr, depth);
            if product_has_zero_factor(&out) {
                Expr::Number(Rational::ZERO)
            } else {
                out
            }
        }
        Expr::Pow(base, by) => {
            let b = const_normalize(base, depth + 1);
            if *by == 0 {
                return match &b {
                    Expr::Number(v) if v.is_zero() => Expr::Pow(Box::new(b), 0),
                    _ => Expr::Number(Rational::ONE),
                };
            }
            if let Expr::Pow(inner, k) = &b {
                if let Some(p) = k.checked_mul(*by) {
                    let combined = Expr::Pow(inner.clone(), p);
                    return const_normalize(&combined, depth + 1);
                }
            }
            if *by == 2 {
                if let Expr::Sqrt(inner) = &b {
                    return (**inner).clone();
                }
            }
            let node = Expr::Pow(Box::new(b), *by);
            fold_atom_value(&node).unwrap_or(node)
        }
        Expr::Exp(base, by) => {
            let b = const_normalize(base, depth + 1);
            let e = const_normalize(by, depth + 1);
            if matches!(&e, Expr::Number(v) if v.is_zero()) {
                return match &b {
                    Expr::Number(v) if v.is_zero() => Expr::Exp(Box::new(b), Box::new(e)),
                    _ => Expr::Number(Rational::ONE),
                };
            }
            if let (Expr::Number(q), Expr::Number(r)) = (&b, &e) {
                if q.numer() > 0 {
                    let pieces = exp_split_pieces(*q, *r);
                    let split = pieces.len() != 1
                        || !matches!(&pieces[0], Expr::Exp(b2, e2) if matches!(b2.as_ref(), Expr::Number(q2) if *q2 == *q) && matches!(e2.as_ref(), Expr::Number(r2) if *r2 == *r));
                    if split {
                        let mut iter = pieces.into_iter();
                        let first = iter.next().unwrap_or(Expr::Number(Rational::ONE));
                        let chain = iter.fold(first, |acc, f| {
                            Expr::Mul(Box::new(acc), Box::new(f))
                        });
                        return const_normalize(&chain, depth + 1);
                    }
                    return Expr::Exp(Box::new(b), Box::new(e));
                }
            }
            if matches!(&e, Expr::Number(v) if v.numer() == 1 && v.denom() == 2) {
                let root = Expr::Sqrt(Box::new(b));
                return const_normalize(&root, depth + 1);
            }
            if matches!(&e, Expr::Number(v) if v.numer() == 2 && v.denom() == 1) {
                if let Expr::Sqrt(inner) = &b {
                    return (**inner).clone();
                }
            }
            // `e^(r*ln B)` is `B^r`; constants compared here have
            // already passed the domain check that needs `B > 0`.
            if matches!(&b, Expr::E) {
                let scaled: Option<(Expr, Rational)> = match &e {
                    Expr::Log { base, arg } if matches!(base.as_ref(), Expr::E) => {
                        Some(((**arg).clone(), Rational::ONE))
                    }
                    Expr::Mul(x, y) => match (&**x, &**y) {
                        (Expr::Number(r), Expr::Log { base, arg })
                        | (Expr::Log { base, arg }, Expr::Number(r))
                            if matches!(base.as_ref(), Expr::E) =>
                        {
                            Some(((**arg).clone(), *r))
                        }
                        _ => None,
                    },
                    Expr::Div(x, y) => match (&**x, &**y) {
                        (Expr::Log { base, arg }, Expr::Number(t))
                            if matches!(base.as_ref(), Expr::E) && !t.is_zero() =>
                        {
                            Rational::ONE.over(*t).map(|r| ((**arg).clone(), r))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((base_arg, r)) = scaled {
                    let rewritten =
                        Expr::Exp(Box::new(base_arg), Box::new(Expr::Number(r)));
                    return const_normalize(&rewritten, depth + 1);
                }
            }
            let node = Expr::Exp(Box::new(b), Box::new(e));
            fold_atom_value(&node).unwrap_or(node)
        }
        Expr::Sqrt(inner) => {
            let n = const_normalize(inner, depth + 1);
            if let Expr::Pow(b, 2) = &n {
                let abs = Expr::Abs(b.clone());
                return const_normalize(&abs, depth + 1);
            }
            let node = Expr::Sqrt(Box::new(n));
            fold_atom_value(&node).unwrap_or(node)
        }
        Expr::Abs(inner) => {
            let n = const_normalize(inner, depth + 1);
            if let Some(iv) = const_interval(&n) {
                if iv.0.numer() > 0 {
                    return n;
                }
                if iv.1.numer() < 0 {
                    return normalize_neg(n, depth + 1);
                }
            }
            let node = Expr::Abs(Box::new(n));
            fold_atom_value(&node).unwrap_or(node)
        }
        Expr::Sin(a) => normalize_trig(0, const_normalize(a, depth + 1)),
        Expr::Cos(a) => normalize_trig(1, const_normalize(a, depth + 1)),
        Expr::Tan(a) => normalize_trig(2, const_normalize(a, depth + 1)),
        Expr::Sec(a) => normalize_trig(3, const_normalize(a, depth + 1)),
        Expr::Csc(a) => normalize_trig(4, const_normalize(a, depth + 1)),
        Expr::Cot(a) => normalize_trig(5, const_normalize(a, depth + 1)),
        Expr::Asin(a) => {
            let n = const_normalize(a, depth + 1);
            let node = Expr::Asin(Box::new(n.clone()));
            if let Some(folded) = fold_atom_value(&node) {
                return folded;
            }
            match &n {
                Expr::Neg(inner) => {
                    Expr::Neg(Box::new(Expr::Asin(inner.clone())))
                }
                _ => node,
            }
        }
        Expr::Acos(a) => {
            let n = const_normalize(a, depth + 1);
            let node = Expr::Acos(Box::new(n));
            fold_atom_value(&node).unwrap_or(node)
        }
        Expr::Atan(a) => {
            let n = const_normalize(a, depth + 1);
            let node = Expr::Atan(Box::new(n.clone()));
            if let Some(folded) = fold_atom_value(&node) {
                return folded;
            }
            match &n {
                Expr::Neg(inner) => {
                    Expr::Neg(Box::new(Expr::Atan(inner.clone())))
                }
                _ => node,
            }
        }
        Expr::Log { base, arg } => {
            let b = const_normalize(base, depth + 1);
            let a = const_normalize(arg, depth + 1);
            if matches!(b, Expr::E) {
                if let Expr::Exp(eb, ee) = &a {
                    if matches!(eb.as_ref(), Expr::E) {
                        return (**ee).clone();
                    }
                }
            }
            let node = Expr::Log {
                base: Box::new(b),
                arg: Box::new(a),
            };
            fold_atom_value(&node).unwrap_or(node)
        }
        Expr::Angle(inner, unit) => {
            Expr::Angle(Box::new(const_normalize(inner, depth + 1)), *unit)
        }
    }
}

/// The limit value for a normalized constant, when it can be written
/// within the reported length: a rational, an exact constant, or the
/// canonical text itself.
fn limit_value_from_normalized(norm: &Expr) -> Option<LimitValue> {
    match norm {
        Expr::Number(v) => Some(LimitValue::Finite(*v)),
        _ => match ExactConst::from_expr(norm) {
            Some(value) => Some(constant_limit_value(value)),
            None => {
                let text = render_const(norm, 0);
                if !text.is_empty() && text.chars().count() <= 48 {
                    LimitSymbolic::new(&text).map(LimitValue::Symbolic)
                } else {
                    None
                }
            }
        },
    }
}

fn const_equal_proved(a_norm: &Expr, b_norm: &Expr, a_raw: &Expr, b_raw: &Expr) -> bool {
    if a_norm == b_norm {
        return true;
    }
    if let (Some(x), Some(y)) = (
        ExactConst::from_expr(a_norm),
        ExactConst::from_expr(b_norm),
    ) {
        if x == y {
            return true;
        }
    }
    calc_exprs_equal(a_norm, b_norm) || calc_exprs_equal(a_raw, b_raw)
}

fn const_unequal_proved(a_raw: &Expr, b_raw: &Expr, a_iv: Option<Iv>) -> bool {
    if let (Some(x), Some(y)) = (ExactConst::from_expr(a_raw), ExactConst::from_expr(b_raw)) {
        if x.proved_ne(&y) {
            return true;
        }
    }
    let ia = match a_iv {
        Some(v) => v,
        None => match const_interval(a_raw) {
            Some(v) => v,
            None => return false,
        },
    };
    let ib = match const_interval(b_raw) {
        Some(v) => v,
        None => return false,
    };
    iv_disjoint(ia, ib)
}

/// Parses a claimed constant value. The shared parser refuses a
/// literal base with a fractional exponent (`2^(1/3)`); such a power
/// of a positive literal is rewritten through `e^(ln B * r)`, which
/// the interval evaluator and the normalizer both read back exactly.
fn parse_claimed(written: &str, variable: char) -> Option<Expr> {
    if let Ok(expr) = parse_var(written, variable) {
        return Some(expr);
    }
    let rewritten = rewrite_literal_frac_powers(written)?;
    parse_var(&rewritten, variable).ok()
}

fn decimal_literal_value(text: &str) -> Option<Rational> {
    let (whole, frac) = match text.split_once('.') {
        Some((w, f)) => (w, f),
        None => (text, ""),
    };
    if whole.len() + frac.len() > 18 {
        return None;
    }
    if whole.is_empty() && frac.is_empty() {
        return None;
    }
    if !whole.chars().all(|c| c.is_ascii_digit())
        || !frac.chars().all(|c| c.is_ascii_digit())
    {
        return None;
    }
    let digits = format!("{}{}", if whole.is_empty() { "0" } else { whole }, frac);
    let numer: i128 = digits.parse().ok()?;
    let scale: i128 = 10i128.checked_pow(frac.len() as u32)?;
    Rational::new(numer, scale)
}

fn fraction_text_ok(text: &str) -> bool {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let body = compact.strip_prefix('-').unwrap_or(&compact);
    let digits = |t: &str| !t.is_empty() && t.chars().all(|c| c.is_ascii_digit());
    if let Some((num, den)) = body.split_once('/') {
        return digits(num) && digits(den) && !den.contains('/');
    }
    match body.split_once('.') {
        Some((whole, frac)) => digits(whole) && digits(frac),
        None => false,
    }
}

fn rewrite_literal_frac_powers(text: &str) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    if chars.len() > 4096 {
        return None;
    }
    let mut out: Vec<char> = Vec::new();
    let mut i = 0usize;
    let mut changed = false;
    while i < chars.len() {
        if chars[i] != '^' {
            out.push(chars[i]);
            i += 1;
            continue;
        }
        let (exp_text, exp_len): (String, usize) = if chars.get(i + 1) == Some(&'(') {
            let mut j = i + 2;
            let mut depth = 1usize;
            let mut content = String::new();
            while j < chars.len() && depth > 0 {
                match chars[j] {
                    '(' => {
                        depth += 1;
                        content.push(chars[j]);
                    }
                    ')' => {
                        depth -= 1;
                        if depth > 0 {
                            content.push(chars[j]);
                        }
                    }
                    c => content.push(c),
                }
                j += 1;
            }
            if depth != 0 {
                out.push(chars[i]);
                i += 1;
                continue;
            }
            (content, j - (i + 1))
        } else {
            let mut j = i + 1;
            let start = j;
            let mut seen_dot = false;
            while j < chars.len() && (chars[j].is_ascii_digit() || chars[j] == '.') {
                if chars[j] == '.' {
                    if seen_dot {
                        break;
                    }
                    seen_dot = true;
                }
                j += 1;
            }
            if !seen_dot || j == start {
                out.push(chars[i]);
                i += 1;
                continue;
            }
            (chars[start..j].iter().collect(), j - (i + 1))
        };
        if !fraction_text_ok(&exp_text) {
            out.push(chars[i]);
            i += 1;
            continue;
        }
        let mut start = out.len();
        while start > 0 && out[start - 1].is_ascii_digit() {
            start -= 1;
        }
        if start == out.len() {
            out.push(chars[i]);
            i += 1;
            continue;
        }
        if start >= 2 && out[start - 1] == '.' && out[start - 2].is_ascii_digit() {
            start -= 1;
            while start > 0 && out[start - 1].is_ascii_digit() {
                start -= 1;
            }
        } else if start >= 1 && out[start - 1] == '.' {
            start -= 1;
        }
        let base_text: String = out[start..].iter().collect();
        match decimal_literal_value(&base_text) {
            Some(v) if v.numer() > 0 => {}
            _ => {
                out.push(chars[i]);
                i += 1;
                continue;
            }
        }
        out.truncate(start);
        out.extend(format!("e^(ln({base_text})*({exp_text}))").chars());
        changed = true;
        i += 1 + exp_len;
    }
    if changed {
        Some(out.into_iter().collect())
    } else {
        None
    }
}

/// Plain continuity at one point: the body substituted there, with
/// every domain condition holding strictly at the point by exact or
/// interval proof, is the limit from either side. The substituted
/// value is compared with the claimed constant: proved equal is
/// green, proved different by interval separation is red, anything
/// else stays grey.
fn continuity_limit_claim(
    body: &Expr,
    point_expr: &Expr,
    _side: LimitSide,
    written: &str,
    variable: char,
    claimed_parsed: Option<LimitValue>,
    at_rational: Option<Rational>,
) -> Option<LimitClaim> {
    let subst = subst_x(body, point_expr);
    if subst.names_x() {
        return None;
    }
    let (iv, ok) = const_eval(&subst, 0);
    if !ok {
        return None;
    }
    let actual_norm = const_normalize(&subst, 0);
    let actual_value = limit_value_from_normalized(&actual_norm)?;
    let continuity = match at_rational {
        Some(at) => Continuity::ContinuousAt(at),
        None => Continuity::AtInfinity,
    };
    if let Some(parsed) = claimed_parsed {
        if matches!(
            parsed,
            LimitValue::PositiveInfinity | LimitValue::NegativeInfinity | LimitValue::DoesNotExist
        ) {
            return Some(LimitClaim {
                actual: actual_value,
                claimed: parsed,
                continuity,
            });
        }
    }
    let claimed_expr = parse_claimed(written, variable)?;
    if claimed_expr.names_x() {
        return None;
    }
    let (_, claimed_ok) = const_eval(&claimed_expr, 0);
    if !claimed_ok {
        return None;
    }
    let claimed_norm = const_normalize(&claimed_expr, 0);
    if const_equal_proved(&actual_norm, &claimed_norm, &subst, &claimed_expr) {
        return Some(LimitClaim {
            actual: actual_value,
            claimed: actual_value,
            continuity,
        });
    }
    if const_unequal_proved(&subst, &claimed_expr, iv) {
        let claimed_value = match claimed_parsed {
            Some(v) => v,
            None => limit_value_from_normalized(&claimed_norm)?,
        };
        return Some(LimitClaim {
            actual: actual_value,
            claimed: claimed_value,
            continuity,
        });
    }
    None
}

/// The plain-continuity value of a body at a rational point, for the
/// shared body-limit evaluator.
fn continuity_value(expr: &Expr, at: Rational) -> Option<LimitValue> {
    let point = Expr::Number(at);
    let subst = subst_x(expr, &point);
    if subst.names_x() {
        return None;
    }
    let (_, ok) = const_eval(&subst, 0);
    if !ok {
        return None;
    }
    let norm = const_normalize(&subst, 0);
    limit_value_from_normalized(&norm)
}

/// When the value was decided by an older lane but the claimed side
/// could not be read as an exact constant, a rigorous interval
/// separation against the claimed constant expression is still a
/// proof that the claim is wrong.
fn interval_red_claim(
    actual: LimitValue,
    continuity: Continuity,
    written: &str,
    variable: char,
) -> Option<LimitClaim> {
    let actual_iv = match actual {
        LimitValue::Finite(v) => iv_point(v),
        LimitValue::Constant(c) => c.bounds()?,
        _ => return None,
    };
    let claimed_expr = parse_claimed(written, variable)?;
    if claimed_expr.names_x() {
        return None;
    }
    let (_, ok) = const_eval(&claimed_expr, 0);
    if !ok {
        return None;
    }
    let claimed_iv = const_interval(&claimed_expr)?;
    if !iv_disjoint(actual_iv, claimed_iv) {
        return None;
    }
    let norm = const_normalize(&claimed_expr, 0);
    let claimed_value = limit_value_from_normalized(&norm)?;
    Some(LimitClaim {
        actual,
        claimed: claimed_value,
        continuity,
    })
}

// ---------------------------------------------------------------------
// Sums at an infinite end, decided by growth. Each additive term is
// classified on its own; the term of strictly largest growth decides
// the limit, a bounded oscillation on top of a finite rest has no
// limit, and any tie that could cancel hides lower-order terms the
// classifications do not see, so it stays grey.

enum Growth {
    ExpInf(i32),
    Pow(Rational, ExactConst),
    Log(i64, Rational),
    Const(ExactConst),
    Zero,
    OscBounded,
    OscUnbounded,
    /// A power times a proven unit oscillation (`x sin(x)`): the term lies
    /// between `bound * x^exp` and its negation at the positive end, so a
    /// same-order power with a larger coefficient still decides the sign.
    OscPow { exp: Rational, bound: ExactConst },
}

fn growth_of(kind: InfKind, positive_end: bool) -> Option<Growth> {
    Some(match kind {
        InfKind::Const(v) => Growth::Const(v),
        InfKind::Zero => Growth::Zero,
        InfKind::Power { exp, coeff, sign } => {
            if exp.is_zero() {
                let _ = sign;
                Growth::Const(coeff)
            } else if exp.numer() > 0 {
                Growth::Pow(exp, coeff)
            } else {
                Growth::Zero
            }
        }
        InfKind::Log { m, d, sign } => {
            if m > 0 {
                let mag = d.pow(i32::try_from(m).ok()?)?;
                let coeff = if sign < 0 { mag.negated()? } else { mag };
                Growth::Log(m, coeff)
            } else if m < 0 {
                Growth::Zero
            } else {
                Growth::Const(ExactConst::rational(Rational::from_int(i128::from(sign))))
            }
        }
        InfKind::Exp { group, poly, sign } => match poly_end_behavior(&poly, positive_end) {
            PolyEnd::Const(c) => {
                let mut value = inf_const_exp(&group, c)?;
                if sign < 0 {
                    value = value.neg()?;
                }
                Growth::Const(value)
            }
            PolyEnd::ToInf | PolyEnd::ToNegInf => {
                let to_inf = poly_end_behavior(&poly, positive_end) == PolyEnd::ToInf;
                let grows = match &group {
                    InfExpGroup::E => to_inf,
                    InfExpGroup::Base(b) => (b.numer() > b.denom()) == to_inf && *b != Rational::ONE,
                };
                if grows {
                    Growth::ExpInf(sign)
                } else {
                    Growth::Zero
                }
            }
        },
        InfKind::Osc { bounded } => {
            if bounded {
                Growth::OscBounded
            } else {
                Growth::OscUnbounded
            }
        }
    })
}

/// Whether a term classified as a bounded oscillation really is a
/// sine or cosine of something growing without bound, possibly under
/// negations, absolute values and positive powers. Only then does it
/// attain separated values on and on, which is what the no-limit
/// verdict rests on.
fn osc_term_trusted(term: &Expr, positive_end: bool) -> bool {
    let mut cur = term;
    loop {
        match cur {
            Expr::Neg(inner) => cur = inner,
            Expr::Abs(inner) => cur = inner,
            Expr::Pow(base, by) if *by > 0 => cur = base,
            Expr::Sin(arg) | Expr::Cos(arg) => {
                return match inf_classify(arg, positive_end) {
                    Some(InfKind::Power { exp, .. }) => exp.numer() > 0,
                    Some(InfKind::Exp { .. }) => true,
                    Some(InfKind::Log { m, .. }) => m != 0,
                    Some(InfKind::Osc { .. }) => true,
                    _ => false,
                };
            }
            _ => return false,
        }
    }
}

fn growth_negate(growth: Growth) -> Option<Growth> {
    Some(match growth {
        Growth::ExpInf(group_sign) => Growth::ExpInf(-group_sign),
        Growth::Pow(exp, coeff) => Growth::Pow(exp, coeff.neg()?),
        Growth::Log(m, coeff) => Growth::Log(m, coeff.negated()?),
        Growth::Const(value) => Growth::Const(value.neg()?),
        Growth::Zero | Growth::OscBounded | Growth::OscUnbounded | Growth::OscPow { .. } => growth,
    })
}

/// Whether every value of this factor lies between -1 and 1 wherever it
/// is defined: a sine or cosine, possibly under absolute values,
/// negations, nonnegative powers and products of such factors. A sum
/// like `2 + sin(x)` is bounded but not a unit factor, so it fails here.
fn unit_bounded_factor(expr: &Expr) -> bool {
    match expr {
        Expr::Sin(_) | Expr::Cos(_) => true,
        Expr::Abs(inner) | Expr::Neg(inner) => unit_bounded_factor(inner),
        Expr::Pow(base, by) if *by >= 0 => unit_bounded_factor(base),
        Expr::Mul(a, b) => unit_bounded_factor(a) && unit_bounded_factor(b),
        _ => false,
    }
}

/// Growth of a product term such as `x*sqrt(x)`, by adding the power
/// orders of its factors. Anything beyond powers, constants, zeroes
/// and one bounded oscillation is declined.
fn growth_of_product(term: &Expr, positive_end: bool) -> Option<Growth> {
    let (negated, factors) = collect_product(term);
    if factors.len() < 2 {
        return None;
    }
    let mut total_exp = Rational::ZERO;
    let mut coeff: Option<ExactConst> = None;
    let mut any_pow = false;
    let mut osc = false;
    let mut osc_unit = true;
    let mut has_zero = false;
    for (sign, factor) in &factors {
        let kind = inf_classify(factor, positive_end)?;
        let kind = if *sign < 0 { inf_invert(kind)? } else { kind };
        match growth_of(kind, positive_end)? {
            Growth::Pow(exp, c) => {
                any_pow = true;
                total_exp = total_exp.plus(exp)?;
                coeff = Some(match coeff {
                    None => c,
                    Some(prev) => prev.mul(&c)?,
                });
            }
            Growth::Const(c) => {
                coeff = Some(match coeff {
                    None => c,
                    Some(prev) => prev.mul(&c)?,
                });
            }
            Growth::Zero => {
                has_zero = true;
            }
            Growth::OscBounded => {
                osc = true;
                // An inverted factor is no longer the written unit factor,
                // and a bounded sum such as `2 + sin(x)` exceeds one.
                if *sign < 0 || !unit_bounded_factor(factor) {
                    osc_unit = false;
                }
            }
            Growth::OscUnbounded | Growth::OscPow { .. } | Growth::ExpInf(_) | Growth::Log(..) => {
                return None;
            }
        }
    }
    if negated {
        coeff = Some(match coeff {
            None => ExactConst::rational(Rational::from_int(-1)),
            Some(prev) => prev.neg()?,
        });
    }
    let coeff = coeff.unwrap_or_else(|| ExactConst::rational(Rational::ONE));
    // A factor that tends to zero against a power: which wins is not known.
    if coeff.is_zero() && total_exp.numer() > 0 {
        return None;
    }
    if has_zero {
        if any_pow || osc {
            return None;
        }
        return Some(Growth::Zero);
    }
    if osc {
        if total_exp.numer() < 0 {
            return Some(Growth::Zero);
        }
        if total_exp.is_zero() {
            return Some(Growth::OscBounded);
        }
        if !osc_unit {
            return Some(Growth::OscUnbounded);
        }
        // The term is the coefficient times a power times a factor in
        // [-1, 1], so its magnitude is at most the coefficient's.
        return Some(match coeff.sign()? {
            s if s < 0 => Growth::OscPow {
                exp: total_exp,
                bound: coeff.neg()?,
            },
            s if s > 0 => Growth::OscPow {
                exp: total_exp,
                bound: coeff,
            },
            _ => Growth::Zero,
        });
    }
    if total_exp.is_zero() {
        return Some(Growth::Const(coeff));
    }
    if total_exp.numer() < 0 {
        return Some(Growth::Zero);
    }
    Some(Growth::Pow(total_exp, coeff))
}

fn sum_inf_limit(expr: &Expr, positive_end: bool) -> Option<LimitValue> {
    // A lone product that is one trusted oscillation times constants
    // has no limit either.
    let is_sum = matches!(expr, Expr::Add(..) | Expr::Sub(..) | Expr::Neg(..));
    if !is_sum {
        let (negated, factors) = collect_product(expr);
        let mut osc_count = 0usize;
        for (sign, factor) in factors {
            let kind = inf_classify(factor, positive_end)?;
            let kind = if sign < 0 { inf_invert(kind)? } else { kind };
            match kind {
                InfKind::Osc { bounded: true } => {
                    if sign < 0 || !osc_term_trusted(factor, positive_end) {
                        return None;
                    }
                    osc_count += 1;
                }
                InfKind::Const(v) if v.sign().is_some_and(|s| s != 0) => {}
                InfKind::Osc { bounded: false } => return None,
                _ => return None,
            }
        }
        let _ = negated;
        return if osc_count == 1 {
            Some(LimitValue::DoesNotExist)
        } else {
            None
        };
    }
    let mut raw: Vec<(i32, &Expr)> = Vec::new();
    collect_sum_terms(expr, 1, &mut raw, 0);
    if raw.is_empty() || raw.len() > 512 {
        return None;
    }
    let mut growths: Vec<Growth> = Vec::new();
    for (sign, term) in &raw {
        let mut growth = inf_classify(term, positive_end)
            .and_then(|kind| {
                let kind = if *sign < 0 {
                    inf_negate(kind)?
                } else {
                    kind
                };
                growth_of(kind, positive_end)
            })
            .or_else(|| {
                let mut g = growth_of_product(term, positive_end)?;
                if *sign < 0 {
                    g = growth_negate(g)?;
                }
                Some(g)
            })?;
        // A product the whole-term classifier only saw as an unbounded
        // oscillation may still be a power times a unit oscillation,
        // which the sum rule below can bound exactly.
        if matches!(growth, Growth::OscUnbounded) {
            if let Some(mut g) = growth_of_product(term, positive_end) {
                if *sign < 0 {
                    g = growth_negate(g)?;
                }
                if matches!(g, Growth::OscPow { .. }) {
                    growth = g;
                }
            }
        }
        growths.push(growth);
    }
    let mut osc_count = 0usize;
    let mut exp_count = 0usize;
    let mut exp_sign = 0i32;
    let mut osc_pows: Vec<(Rational, ExactConst)> = Vec::new();
    let mut best_pow: Option<(Rational, ExactConst)> = None;
    let mut best_log: Option<(i64, Rational)> = None;
    let mut const_sum: Option<ExactConst> = None;
    for (idx, g) in growths.iter().enumerate() {
        match g {
            Growth::OscUnbounded => return None,
            Growth::OscBounded => {
                if !osc_term_trusted(raw[idx].1, positive_end) {
                    return None;
                }
                osc_count += 1;
            }
            Growth::ExpInf(s) => {
                exp_count += 1;
                exp_sign = *s;
            }
            Growth::OscPow { exp, bound } => {
                osc_pows.push((*exp, *bound));
            }
            Growth::Pow(exp, coeff) => {
                best_pow = Some(match &best_pow {
                    None => (*exp, *coeff),
                    Some((be, bc)) => {
                        if rat_cmp(*exp, *be) == Ordering::Greater {
                            (*exp, *coeff)
                        } else if rat_cmp(*exp, *be) == Ordering::Equal {
                            (*be, bc.add(coeff)?)
                        } else {
                            (*be, *bc)
                        }
                    }
                });
            }
            Growth::Log(m, coeff) => {
                best_log = Some(match &best_log {
                    None => (*m, *coeff),
                    Some((bm, bc)) => {
                        if *m > *bm {
                            (*m, *coeff)
                        } else if *m == *bm {
                            (*m, bc.plus(*coeff)?)
                        } else {
                            (*bm, *bc)
                        }
                    }
                });
            }
            Growth::Const(v) => {
                const_sum = Some(match &const_sum {
                    None => *v,
                    Some(acc) => acc.add(v)?,
                });
            }
            Growth::Zero => {}
        }
    }
    if exp_count > 1 {
        return None;
    }
    if exp_count == 1 {
        return Some(if exp_sign > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        });
    }
    // At the positive end a power times a unit oscillation is trapped
    // between plus and minus its bound times the power. When the leading
    // power's true coefficient exceeds the total oscillation bound at
    // that order (or falls short of its negation), every lower term is
    // negligible beside it and the sign decides. A tie or overlap says
    // nothing, and at the negative end the power's sign is not tracked
    // here, so both stay grey exactly as the unbounded refusal did.
    if !osc_pows.is_empty() {
        if !positive_end {
            return None;
        }
        let mut lead: Option<Rational> = None;
        for (exp, _) in &osc_pows {
            lead = Some(match lead {
                None => *exp,
                Some(cur) => {
                    if rat_cmp(*exp, cur) == Ordering::Greater {
                        *exp
                    } else {
                        cur
                    }
                }
            });
        }
        if let Some((pow_exp, _)) = best_pow {
            if pow_exp.numer() > 0 {
                lead = Some(match lead {
                    None => pow_exp,
                    Some(cur) => {
                        if rat_cmp(pow_exp, cur) == Ordering::Greater {
                            pow_exp
                        } else {
                            cur
                        }
                    }
                });
            }
        }
        let lead = lead?;
        let coeff = match best_pow {
            Some((pow_exp, c)) if rat_cmp(pow_exp, lead) == Ordering::Equal => c,
            _ => ExactConst::rational(Rational::ZERO),
        };
        let mut bound = ExactConst::rational(Rational::ZERO);
        for (exp, b) in &osc_pows {
            if rat_cmp(*exp, lead) == Ordering::Equal {
                bound = bound.add(b)?;
            }
        }
        if coeff.sub(&bound)?.sign() == Some(1) {
            return Some(LimitValue::PositiveInfinity);
        }
        if coeff.add(&bound)?.sign() == Some(-1) {
            return Some(LimitValue::NegativeInfinity);
        }
        return None;
    }
    if let Some((_, coeff)) = best_pow {
        if coeff.is_zero() {
            return None;
        }
        return match coeff.sign()? {
            s if s > 0 => Some(LimitValue::PositiveInfinity),
            s if s < 0 => Some(LimitValue::NegativeInfinity),
            _ => None,
        };
    }
    if let Some((_, coeff)) = best_log {
        if coeff.is_zero() {
            return None;
        }
        return Some(if coeff.numer() > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        });
    }
    // The definite part has a finite limit. One trusted oscillation
    // on top of it destroys the limit; two could cancel exactly.
    if osc_count == 1 {
        return Some(LimitValue::DoesNotExist);
    }
    if osc_count > 1 {
        return None;
    }
    match const_sum {
        Some(v) => Some(constant_limit_value(v)),
        None => Some(LimitValue::Finite(Rational::ZERO)),
    }
}

// ---------------------------------------------------------------------
// A pole at a finite point whose other factors are continuous there
// with values the intervals prove nonzero: the rational factors give
// the exact order, the signs give the one-sided infinities, and a
// positive total order gives zero. A factor that vanishes or is not
// proved continuous at the point refuses the whole lane.

fn pole_limit_side(expr: &Expr, at: Rational, from_right: bool) -> Option<LimitValue> {
    let rewritten = rewrite_abs_for_side(expr, at, from_right)?;
    let (negated, factors) = collect_product(&rewritten);
    let mut total_order = Rational::ZERO;
    let mut reduced_sign: i32 = if negated { -1 } else { 1 };
    let point = Expr::Number(at);
    for (sign, factor) in factors {
        if let Ok(function) = RationalFunction::from_expr(factor) {
            if function.numerator.is_zero() {
                return None;
            }
            let (order, reduced, _) = rf_order_at(&function, at)?;
            let factor_sign = side_sign_of(&order, reduced, from_right);
            if sign > 0 {
                total_order = total_order.plus(order)?;
                reduced_sign *= factor_sign;
            } else {
                total_order = total_order.minus(order)?;
                reduced_sign *= factor_sign;
            }
        } else {
            let subst = subst_x(factor, &point);
            if subst.names_x() {
                return None;
            }
            let (iv, ok) = const_eval(&subst, 0);
            let iv = iv?;
            if !ok || iv_contains_zero(iv) {
                return None;
            }
            reduced_sign *= if iv.0.numer() > 0 { 1 } else { -1 };
        }
    }
    if total_order.numer() < 0 {
        // `side_sign_of` has already folded the left-side flip of
        // each odd-order factor into the sign.
        let side_sign = reduced_sign;
        Some(if side_sign > 0 {
            LimitValue::PositiveInfinity
        } else {
            LimitValue::NegativeInfinity
        })
    } else if total_order.numer() > 0 {
        Some(LimitValue::Finite(Rational::ZERO))
    } else {
        None
    }
}

fn finite_side_or_pole(expr: &Expr, at: Rational, from_right: bool) -> Option<SideVal> {
    match finite_side(expr, at, from_right) {
        Some(v) => Some(v),
        None => pole_limit_side(expr, at, from_right).map(SideVal::Val),
    }
}

// ---------------------------------------------------------------------
// One symbolic L'Hopital step for quotients the canonical families do
// not read (square roots, fractional powers, absolute values): the
// derivative is built by the derivative lane's own rules, both parts
// are proved zero at the point, the derivative of the denominator is
// proved nonzero and continuous there, and the derivative quotient
// limit is decided by the shared evaluator. Every precondition is
// checked at the point with the interval evaluator, so the formal
// derivative is the real derivative on a punctured neighbourhood.

fn symbolic_lhopital_limit(
    expr: &Expr,
    at: Rational,
    side: LimitSide,
    depth: u32,
) -> Option<(LimitValue, Continuity)> {
    if depth >= 2 {
        return None;
    }
    let (negated, numerator, denominator) = match expr {
        Expr::Div(a, b) => (false, a.as_ref(), b.as_ref()),
        Expr::Neg(inner) => match inner.as_ref() {
            Expr::Div(a, b) => (true, a.as_ref(), b.as_ref()),
            _ => return None,
        },
        _ => return None,
    };
    let point = Expr::Number(at);
    let exact_zero_at = |e: &Expr| -> Option<()> {
        let subst = subst_x(e, &point);
        if subst.names_x() {
            return None;
        }
        let (iv, ok) = const_eval(&subst, 0);
        if ok && iv == Some(iv_point(Rational::ZERO)) {
            Some(())
        } else {
            None
        }
    };
    exact_zero_at(numerator)?;
    exact_zero_at(denominator)?;
    let d_num = diff_expr(numerator)?;
    let d_den = diff_expr(denominator)?;
    if expr_node_count(&d_num) > 2048 || expr_node_count(&d_den) > 2048 {
        return None;
    }
    let d_den_subst = subst_x(&d_den, &point);
    let (den_iv, den_ok) = const_eval(&d_den_subst, 0);
    if !den_ok || den_iv.is_none_or(iv_contains_zero) {
        return None;
    }
    let d_num_subst = subst_x(&d_num, &point);
    let (_, num_ok) = const_eval(&d_num_subst, 0);
    if !num_ok {
        return None;
    }
    let quotient = Expr::Div(Box::new(d_num), Box::new(d_den));
    let value = body_limit(&quotient, LimitPoint::Finite(at), side, depth + 1)?;
    Some((
        if negated {
            negate_limit(value)?
        } else {
            value
        },
        Continuity::NotContinuousAt(at),
    ))
}
