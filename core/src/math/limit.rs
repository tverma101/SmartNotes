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
pub(super) enum LimitPoint {
    Finite(Rational),
    PositiveInfinity,
    NegativeInfinity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LimitSide {
    Both,
    Left,
    Right,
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
pub fn limit_claim(input: &str) -> Result<LimitClaim, StepError> {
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
    let claimed = parse_limit_value(written)?;
    let (actual, continuity) = if let Some(value) = special_limit(body, point)
        .or_else(|| special_sin_over_var(body, variable, point))
    {
        (value, Continuity::NotContinuousAt(Rational::ZERO))
    } else {
        let expression = parse_var(body, variable).map_err(|_| StepError::UnsupportedLimit)?;
        if !expression.has_special() {
            match RationalFunction::from_expr(&expression) {
                Ok(function) => evaluate_limit(&function, point, side)?,
                Err(CanonError::NotPolynomial) => match widened_limit(&expression, point, side)
                    .or_else(|| exp_limit(&expression, point, side, 0))
                {
                    Some(pair) => pair,
                    None => return Err(StepError::UnsupportedLimit),
                },
                Err(other) => return Err(StepError::Canon(other)),
            }
        } else if let LimitPoint::Finite(at) = point {
            match radical_limit(&expression, at, side) {
                Some(pair) => pair,
                None => match lhopital_limit(&expression, at, side) {
                    Some(pair) => pair,
                    None => match widened_finite_limit(&expression, at, side)
                        .or_else(|| exp_limit(&expression, point, side, 0))
                    {
                        Some(pair) => pair,
                        None => return Err(StepError::UnsupportedLimit),
                    },
                },
            }
        } else {
            match widened_limit(&expression, point, side)
                .or_else(|| exp_limit(&expression, point, side, 0))
            {
                Some(pair) => pair,
                None => return Err(StepError::UnsupportedLimit),
            }
        }
    };
    Ok(LimitClaim {
        actual,
        claimed,
        continuity,
    })
}

/// The variable letter, the point text, and the side of a written
/// approach target, before the point text is read as a value. A
/// bare trailing sign is read as a side only when what remains is
/// an exact constant, so `pi/2+` is one-sided but `inf+` is not.
fn limit_target_parts(target: &str) -> Option<(char, String, LimitSide)> {
    let target = target.trim();
    let (at, arrow) = if let Some(at) = target.find("\\rightarrow") {
        (at, "\\rightarrow".len())
    } else if let Some(at) = target.find("\\to") {
        (at, "\\to".len())
    } else if let Some(at) = target.find("->") {
        (at, "->".len())
    } else if let Some(at) = target.find('→') {
        (at, '→'.len_utf8())
    } else {
        return None;
    };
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

pub(super) fn parse_limit_target(target: &str) -> Result<(char, LimitPoint, LimitSide), StepError> {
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
    let (variable, point_text, _side) =
        limit_target_parts(target).ok_or(StepError::LimitPoint)?;
    let point_expr = parse(point_text.trim()).map_err(|_| StepError::LimitPoint)?;
    const_value(&point_expr).ok_or(StepError::LimitPoint)?;
    let claimed = parse_limit_value(written)?;
    let expression = parse_var(body, variable).map_err(|_| StepError::UnsupportedLimit)?;
    let value = const_value(&subst_x(&expression, &point_expr))
        .ok_or(StepError::UnsupportedLimit)?;
    Ok(LimitClaim {
        actual: constant_limit_value(value),
        claimed,
        continuity: Continuity::AtInfinity,
    })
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
    let word = text.trim().to_ascii_lowercase().replace('∞', "inf");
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
    let word = text.trim().to_ascii_lowercase().replace('∞', "inf");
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
                if replace_standalone_letter(body.trim(), candidate, "pi") != body.trim() {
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
    let parked = replace_standalone_letter(body.trim(), free, "pi");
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
    let value = eval_at_point(inner, at)?;
    value.sign()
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
            if let Ok(function) = RationalFunction::from_expr(expr) {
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
                return Some(InfKind::Power {
                    exp: Rational::from_int(diff as i128),
                    coeff: ExactConst::rational(if sign < 0 { size.negated()? } else { size }),
                    sign,
                });
            }
            None
        }
    }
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
            let expr = if sine {
                Expr::Asin(Box::new(Expr::Number(q)))
            } else {
                Expr::Acos(Box::new(Expr::Number(q)))
            };
            const_value(&expr).map(InfKind::Const)
        }
        InfKind::Const(value) => {
            let q = value.as_rational()?;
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
    // A constant factor that is exactly zero makes the whole product
    // identically zero, whatever the other factors do.
    if kinds
        .iter()
        .any(|k| matches!(k, InfKind::Const(value) if value.is_zero()))
    {
        return Some(LimitValue::Finite(Rational::ZERO));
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
                let (order, reduced, _) = rf_order_at(&function, at)?;
                let sign = side_sign_of(&order, reduced, from_right);
                return Some(FinKind::Power {
                    order,
                    reduced: ExactConst::rational(reduced),
                    sign,
                });
            }
            None
        }
    }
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
                let (order, reduced_value, _) = rf_order_at(&minus_one, at)?;
                let sign = side_sign_of(&order, reduced_value, from_right);
                Some(FinKind::Power {
                    order,
                    reduced: ExactConst::rational(reduced_value),
                    sign,
                })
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
            let magnitude = if q.numer() < 0 { q.negated()? } else { q };
            if magnitude.numer() <= 0 {
                return None;
            }
            Some(FinKind::Power {
                order: order.times(power)?,
                reduced: ExactConst::pow_of(magnitude, power)?,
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
            let expr = if sine {
                Expr::Asin(Box::new(Expr::Number(q)))
            } else {
                Expr::Acos(Box::new(Expr::Number(q)))
            };
            const_value(&expr).map(FinKind::Const)
        }
        FinKind::Const(value) => {
            let q = value.as_rational()?;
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
    // A constant factor that is exactly zero makes the whole product
    // identically zero on this side, whatever the other factors do.
    if kinds
        .iter()
        .any(|k| matches!(k, FinKind::Const(value) if value.is_zero()))
    {
        return Some(SideVal::Val(LimitValue::Finite(Rational::ZERO)));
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
fn expr_children(expr: &Expr) -> Vec<&Expr> {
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
            .or_else(|| widened_finite_limit(expr, at, side).map(|pair| pair.0))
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
            let left = finite_side(expr, at, false)?;
            let right = finite_side(expr, at, true)?;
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
        LimitSide::Left => finite_side(expr, at, false).map(|v| (to_value(v), continuity)),
        LimitSide::Right => finite_side(expr, at, true).map(|v| (to_value(v), continuity)),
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
            .or_else(|| radical_inf_limit(expr, true))
            .map(|value| (value, Continuity::AtInfinity)),
        LimitPoint::NegativeInfinity => infinity_limit_value(expr, false)
            .or_else(|| radical_inf_limit(expr, false))
            .map(|value| (value, Continuity::AtInfinity)),
    }
}
