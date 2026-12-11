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
    let (variable, point, side) = parse_limit_target(target)?;
    if variable != 'x' {
        return Err(StepError::LimitVariable);
    }
    if matches!(
        point,
        LimitPoint::PositiveInfinity | LimitPoint::NegativeInfinity
    ) && side != LimitSide::Both
    {
        return Err(StepError::LimitForm);
    }
    let claim = tail.trim();
    if claim.is_empty() {
        return Err(StepError::LimitForm);
    }
    let (body, written) = split_exact_equality(claim).ok_or(StepError::LimitForm)?;
    let claimed = parse_limit_value(written)?;
    let (actual, continuity) = if let Some(value) = special_limit(body, point) {
        (value, Continuity::NotContinuousAt(Rational::ZERO))
    } else {
        let expression = parse(body).map_err(|_| StepError::UnsupportedLimit)?;
        if !expression.has_special() {
            let function = RationalFunction::from_expr(&expression).map_err(|error| match error {
                CanonError::NotPolynomial => StepError::UnsupportedLimit,
                other => StepError::Canon(other),
            })?;
            evaluate_limit(&function, point, side)?
        } else if let LimitPoint::Finite(at) = point {
            match radical_limit(&expression, at, side) {
                Some(pair) => pair,
                None => match lhopital_limit(&expression, at, side) {
                    Some(pair) => pair,
                    None => return Err(StepError::UnsupportedLimit),
                },
            }
        } else {
            return Err(StepError::UnsupportedLimit);
        }
    };
    Ok(LimitClaim {
        actual,
        claimed,
        continuity,
    })
}

pub(super) fn parse_limit_target(target: &str) -> Result<(char, LimitPoint, LimitSide), StepError> {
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
        return Err(StepError::LimitForm);
    };
    let variable = target[..at].trim();
    let mut name = variable.chars();
    let variable = name.next().ok_or(StepError::LimitForm)?;
    if name.next().is_some() {
        return Err(StepError::LimitForm);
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
        if let Some(base) = point_text.strip_suffix('+') {
            if matches!(parse_limit_point(base), Ok(LimitPoint::Finite(_))) {
                point_text = base.trim();
                side = LimitSide::Right;
            }
        } else if let Some(base) = point_text.strip_suffix('-') {
            if matches!(parse_limit_point(base), Ok(LimitPoint::Finite(_))) {
                point_text = base.trim();
                side = LimitSide::Left;
            }
        }
    }
    Ok((variable, parse_limit_point(point_text)?, side))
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
            let value = expression.constant().ok_or(StepError::LimitValue)?;
            Ok(LimitValue::Finite(value))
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
