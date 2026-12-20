use super::*;

pub(super) fn has_trig_word(text: &str) -> bool {
    [
        "sin", "cos", "tan", "sec", "csc", "cot", "asin", "acos", "atan", "arcsin", "arccos",
        "arctan",
    ]
        .iter()
        .any(|name| {
            text.match_indices(name).any(|(at, _)| {
                let before = text[..at].chars().next_back();
                let after = text[at + name.len()..].chars().next();
                !before.is_some_and(char::is_alphabetic) && !after.is_some_and(char::is_alphabetic)
            })
        })
}

/// Counts top-level variable terms that contain trig. This distinguishes a
/// single quotient such as `sin(x)/cos(x)` from a sum such as
/// `sin(x)^2 + cos(x)^2`, so a trig equation is not mistaken for an identity.
pub(super) fn trig_top_terms(expr: &Expr) -> usize {
    match expr {
        Expr::Add(a, b) | Expr::Sub(a, b) => trig_top_terms(a) + trig_top_terms(b),
        Expr::Neg(inner) => trig_top_terms(inner),
        _ if expr.names_x() && expr.contains_trig() => 1,
        _ => 0,
    }
}

pub(super) const MAX_TRIG_TERMS: usize = 48;

pub(super) fn trim(mut values: Vec<Algebraic>) -> Vec<Algebraic> {
    while values.last().is_some_and(|value| value.is_zero()) {
        values.pop();
    }
    values
}

pub(super) fn poly_add(a: &[Algebraic], b: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    let n = a.len().max(b.len());
    if n > MAX_TRIG_TERMS {
        return Err(StepError::UnsupportedTrig);
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let left = a.get(i).copied().unwrap_or(Algebraic::ZERO);
        let right = b.get(i).copied().unwrap_or(Algebraic::ZERO);
        out.push(left.add(right).ok_or(StepError::Overflow)?);
    }
    Ok(trim(out))
}

pub(super) fn poly_sub(a: &[Algebraic], b: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let left = a.get(i).copied().unwrap_or(Algebraic::ZERO);
        let right = b.get(i).copied().unwrap_or(Algebraic::ZERO);
        out.push(left.sub(right).ok_or(StepError::Overflow)?);
    }
    Ok(trim(out))
}

pub(super) fn poly_mul(a: &[Algebraic], b: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    if a.len() + b.len() - 1 > MAX_TRIG_TERMS {
        return Err(StepError::UnsupportedTrig);
    }
    let mut out = vec![Algebraic::ZERO; a.len() + b.len() - 1];
    for (i, left) in a.iter().enumerate() {
        for (j, right) in b.iter().enumerate() {
            let term = left.mul(*right).ok_or(StepError::Overflow)?;
            out[i + j] = out[i + j].add(term).ok_or(StepError::Overflow)?;
        }
    }
    Ok(trim(out))
}

pub(super) fn poly_eval(poly: &[Algebraic], at: Algebraic) -> Result<Algebraic, StepError> {
    let mut out = Algebraic::ZERO;
    for coefficient in poly.iter().rev() {
        out = out.mul(at).ok_or(StepError::Overflow)?;
        out = out.add(*coefficient).ok_or(StepError::Overflow)?;
    }
    Ok(out)
}

pub(super) fn poly_derivative(poly: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    if poly.len() < 2 {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(poly.len() - 1);
    for (i, value) in poly.iter().enumerate().skip(1) {
        let degree = Algebraic::from_rat(Rational::from_int(i as i128));
        out.push(value.mul(degree).ok_or(StepError::Overflow)?);
    }
    Ok(trim(out))
}

pub(super) fn poly_times_s(poly: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    if poly.is_empty() {
        return Ok(Vec::new());
    }
    if poly.len() + 1 > MAX_TRIG_TERMS {
        return Err(StepError::UnsupportedTrig);
    }
    let mut out = vec![Algebraic::ZERO; poly.len() + 1];
    out[1..].copy_from_slice(poly);
    Ok(trim(out))
}

pub(super) fn poly_times_one_minus_s2(poly: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    if poly.is_empty() {
        return Ok(Vec::new());
    }
    if poly.len() + 2 > MAX_TRIG_TERMS {
        return Err(StepError::UnsupportedTrig);
    }
    let mut shifted = vec![Algebraic::ZERO; poly.len() + 2];
    shifted[2..].copy_from_slice(poly);
    poly_sub(poly, &shifted)
}

/// A polynomial in `s = sin(x)` and `c = cos(x)`, reduced with `c² = 1 - s²`
/// so every equivalent polynomial has one canonical `A(s) + c B(s)` form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TrigPoly {
    pub(super) a: Vec<Algebraic>,
    pub(super) b: Vec<Algebraic>,
}

impl TrigPoly {
    pub(super) fn zero() -> Self {
        Self {
            a: Vec::new(),
            b: Vec::new(),
        }
    }

    pub(super) fn one() -> Self {
        Self {
            a: vec![Algebraic::ONE],
            b: Vec::new(),
        }
    }

    pub(super) fn constant(value: Algebraic) -> Self {
        Self {
            a: trim(vec![value]),
            b: Vec::new(),
        }
    }

    pub(super) fn s() -> Self {
        Self {
            a: vec![Algebraic::ZERO, Algebraic::ONE],
            b: Vec::new(),
        }
    }

    pub(super) fn c() -> Self {
        Self {
            a: Vec::new(),
            b: vec![Algebraic::ONE],
        }
    }

    pub(super) fn add(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            a: poly_add(&self.a, &o.a)?,
            b: poly_add(&self.b, &o.b)?,
        })
    }

    pub(super) fn sub(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            a: poly_sub(&self.a, &o.a)?,
            b: poly_sub(&self.b, &o.b)?,
        })
    }

    pub(super) fn mul(&self, o: &Self) -> Result<Self, StepError> {
        let ac = poly_mul(&self.a, &o.a)?;
        let bd = poly_mul(&self.b, &o.b)?;
        let mut shifted = vec![Algebraic::ZERO; bd.len() + 2];
        shifted[2..].copy_from_slice(&bd);
        let a = poly_sub(&poly_add(&ac, &bd)?, &shifted)?;
        let ad = poly_mul(&self.a, &o.b)?;
        let bc = poly_mul(&self.b, &o.a)?;
        let b = poly_add(&ad, &bc)?;
        Ok(Self { a, b })
    }

    pub(super) fn pow(&self, by: u32) -> Result<Self, StepError> {
        if by > 16 {
            return Err(StepError::UnsupportedTrig);
        }
        let mut n = by;
        let mut base = self.clone();
        let mut out = Self::one();
        while n > 0 {
            if n & 1 == 1 {
                out = out.mul(&base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base)?;
            }
        }
        Ok(out)
    }

    pub(super) fn neg(&self) -> Result<Self, StepError> {
        let neg = |values: &[Algebraic]| {
            values
                .iter()
                .map(|value| value.neg().ok_or(StepError::Overflow))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(Self {
            a: trim(neg(&self.a)?),
            b: trim(neg(&self.b)?),
        })
    }

    /// The exact derivative with respect to `x`, keeping the canonical
    /// `A(sin x) + cos x B(sin x)` form. No float or sample is involved.
    pub(super) fn derivative(&self) -> Result<Self, StepError> {
        let a_prime = poly_derivative(&self.a)?;
        let b_prime = poly_derivative(&self.b)?;
        let b_shift = poly_times_one_minus_s2(&b_prime)?;
        let s_b = poly_times_s(&self.b)?;
        Ok(Self {
            a: poly_sub(&b_shift, &s_b)?,
            b: a_prime,
        })
    }

    pub(super) fn is_zero(&self) -> bool {
        self.a.is_empty() && self.b.is_empty()
    }

    pub(super) fn is_constant(&self) -> bool {
        self.b.is_empty() && self.a.len() <= 1
    }

    pub(super) fn proportional(&self, o: &Self) -> Result<bool, StepError> {
        let first = self
            .a
            .iter()
            .position(|value| !value.is_zero())
            .map(|at| (true, at))
            .or_else(|| {
                self.b
                    .iter()
                    .position(|value| !value.is_zero())
                    .map(|at| (false, at))
            });
        let Some((in_a, at)) = first else {
            return Ok(o.is_zero());
        };
        let mine = if in_a { self.a[at] } else { self.b[at] };
        let theirs = if in_a {
            o.a.get(at).copied().unwrap_or(Algebraic::ZERO)
        } else {
            o.b.get(at).copied().unwrap_or(Algebraic::ZERO)
        };
        if theirs.is_zero() {
            return Ok(false);
        }
        let scale = theirs.div(mine).ok_or(StepError::Overflow)?;
        for i in 0..self.a.len().max(o.a.len()) {
            let mine = self.a.get(i).copied().unwrap_or(Algebraic::ZERO);
            let theirs = o.a.get(i).copied().unwrap_or(Algebraic::ZERO);
            if theirs != scale.mul(mine).ok_or(StepError::Overflow)? {
                return Ok(false);
            }
        }
        for i in 0..self.b.len().max(o.b.len()) {
            let mine = self.b.get(i).copied().unwrap_or(Algebraic::ZERO);
            let theirs = o.b.get(i).copied().unwrap_or(Algebraic::ZERO);
            if theirs != scale.mul(mine).ok_or(StepError::Overflow)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn evaluate(&self, angle: TrigAngle) -> Result<Algebraic, StepError> {
        let sin = sin_value(angle.turns)?;
        let cos = cos_value(angle.turns)?;
        let a = poly_eval(&self.a, sin)?;
        let b = poly_eval(&self.b, sin)?;
        a.add(cos.mul(b).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)
    }
}

/// A rational function of `sin(x)` and `cos(x)`. Its denominator carries the
/// written domain, so cancelling a factor never silently widens it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RationalTrig {
    pub(super) numerator: TrigPoly,
    pub(super) denominator: TrigPoly,
}

impl RationalTrig {
    pub(super) fn one() -> Self {
        Self {
            numerator: TrigPoly::one(),
            denominator: TrigPoly::one(),
        }
    }

    pub(super) fn constant(value: Algebraic) -> Self {
        Self {
            numerator: TrigPoly::constant(value),
            denominator: TrigPoly::one(),
        }
    }

    pub(super) fn from_poly(poly: TrigPoly) -> Self {
        Self {
            numerator: poly,
            denominator: TrigPoly::one(),
        }
    }

    pub(super) fn add(&self, o: &Self) -> Result<Self, StepError> {
        if self.denominator == o.denominator {
            return Ok(Self {
                numerator: self.numerator.add(&o.numerator)?,
                denominator: self.denominator.clone(),
            });
        }
        Ok(Self {
            numerator: self
                .numerator
                .mul(&o.denominator)?
                .add(&o.numerator.mul(&self.denominator)?)?,
            denominator: self.denominator.mul(&o.denominator)?,
        })
    }

    pub(super) fn sub(&self, o: &Self) -> Result<Self, StepError> {
        if self.denominator == o.denominator {
            return Ok(Self {
                numerator: self.numerator.sub(&o.numerator)?,
                denominator: self.denominator.clone(),
            });
        }
        Ok(Self {
            numerator: self
                .numerator
                .mul(&o.denominator)?
                .sub(&o.numerator.mul(&self.denominator)?)?,
            denominator: self.denominator.mul(&o.denominator)?,
        })
    }

    pub(super) fn mul(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self.numerator.mul(&o.numerator)?,
            denominator: self.denominator.mul(&o.denominator)?,
        })
    }

    pub(super) fn div(&self, o: &Self) -> Result<Self, StepError> {
        if o.numerator.is_zero() {
            return Err(StepError::Undefined);
        }
        Ok(Self {
            numerator: self.numerator.mul(&o.denominator)?,
            denominator: self.denominator.mul(&o.numerator)?,
        })
    }

    pub(super) fn neg(&self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self.numerator.neg()?,
            denominator: self.denominator.clone(),
        })
    }

    /// The exact quotient-rule derivative. The denominator is squared, so the
    /// original written exclusions stay in the derivative's denominator.
    pub(super) fn derivative(&self) -> Result<Self, StepError> {
        let numerator = self.numerator.derivative()?;
        let denominator = self.denominator.derivative()?;
        Ok(Self {
            numerator: numerator
                .mul(&self.denominator)?
                .sub(&self.numerator.mul(&denominator)?)?,
            denominator: self.denominator.mul(&self.denominator)?,
        })
    }

    pub(super) fn pow(&self, by: i32) -> Result<Self, StepError> {
        let n = by.unsigned_abs();
        if n > 16 {
            return Err(StepError::UnsupportedTrig);
        }
        if by == 0 {
            // The constant 1 with the base's holes kept in both parts, so
            // the value is 1 wherever the base is defined and nonzero.
            let denominator = self.numerator.mul(&self.denominator)?;
            if denominator.is_zero() {
                return Err(StepError::Undefined);
            }
            return Ok(Self {
                numerator: denominator.clone(),
                denominator,
            });
        }
        if by > 0 {
            return Ok(Self {
                numerator: self.numerator.pow(n)?,
                denominator: self.denominator.pow(n)?,
            });
        }
        if self.numerator.is_zero() {
            return Err(StepError::Undefined);
        }
        // The reciprocal quotient raised to `n`, with the base
        // denominator kept in both parts so its holes stay holes.
        Ok(Self {
            numerator: self.denominator.pow(n)?.mul(&self.denominator)?,
            denominator: self.numerator.pow(n)?.mul(&self.denominator)?,
        })
    }

    pub(super) fn value_at(&self, angle: TrigAngle) -> Result<Option<Algebraic>, StepError> {
        let denominator = self.denominator.evaluate(angle)?;
        if denominator.is_zero() {
            return Ok(None);
        }
        let numerator = self.numerator.evaluate(angle)?;
        Ok(Some(numerator.div(denominator).ok_or(StepError::Overflow)?))
    }

    pub(super) fn has_exclusions(&self) -> bool {
        !self.denominator.is_constant()
    }
}

pub(super) fn trig_argument(arg: &Expr) -> Result<(i32, Rational), StepError> {
    let (x, p, c) = linear_argument(arg).ok_or(StepError::UnsupportedTrig)?;
    if !c.is_zero() || x.denom() != 1 {
        return Err(StepError::UnsupportedTrig);
    }
    let multiple = i32::try_from(x.numer()).map_err(|_| StepError::UnsupportedTrig)?;
    if multiple.unsigned_abs() > 3 {
        return Err(StepError::UnsupportedTrig);
    }
    Ok((multiple, p))
}

pub(super) fn sin_cos_m(
    multiple: i32,
    offset: Rational,
) -> Result<(TrigPoly, TrigPoly), StepError> {
    let (sinq, cosq) = special_sin_cos(offset).ok_or(StepError::UnsupportedTrig)?;
    if multiple == 0 {
        return Ok((TrigPoly::constant(sinq), TrigPoly::constant(cosq)));
    }
    let s = TrigPoly::s();
    let c = TrigPoly::c();
    let sinq = TrigPoly::constant(sinq);
    let cosq = TrigPoly::constant(cosq);
    if multiple < 0 {
        let n = multiple.unsigned_abs();
        let (sin_n, cos_n) = sin_cos_m(n as i32, Rational::ZERO)?;
        let sin = sinq.mul(&cos_n)?.sub(&cosq.mul(&sin_n)?)?;
        let cos = cosq.mul(&cos_n)?.add(&sinq.mul(&sin_n)?)?;
        return Ok((sin, cos));
    }
    let mut sin = s.mul(&cosq)?.add(&c.mul(&sinq)?)?;
    let mut cos = c.mul(&cosq)?.sub(&s.mul(&sinq)?)?;
    for _ in 1..multiple {
        let next_sin = sin.mul(&c)?.add(&cos.mul(&s)?)?;
        let next_cos = cos.mul(&c)?.sub(&sin.mul(&s)?)?;
        sin = next_sin;
        cos = next_cos;
    }
    Ok((sin, cos))
}

pub(super) fn trig_sin(arg: &Expr) -> Result<TrigPoly, StepError> {
    let (multiple, offset) = trig_argument(arg)?;
    Ok(sin_cos_m(multiple, offset)?.0)
}

pub(super) fn trig_cos(arg: &Expr) -> Result<TrigPoly, StepError> {
    let (multiple, offset) = trig_argument(arg)?;
    Ok(sin_cos_m(multiple, offset)?.1)
}

/// Deepest expression the recursive trig walkers may take. Their frames are
/// the largest in the checker in the test profile (measured overflowing a
/// 1 MiB thread near depth 108 for `trig_rational` and 64 for `trig_form`,
/// against about depth 218 for the algebra lanes), so each entry refuses
/// past its own bound instead of shrinking the shared parser budget that
/// every other lane uses.
const MAX_TRIG_RATIONAL_DEPTH: usize = 80;
const MAX_TRIG_FORM_DEPTH: usize = 48;

pub(super) fn trig_rational(expr: &Expr) -> Result<RationalTrig, StepError> {
    if depth_over(expr, MAX_TRIG_RATIONAL_DEPTH) {
        return Err(StepError::UnsupportedTrig);
    }
    trig_rational_inner(expr)
}

pub(super) fn trig_rational_inner(expr: &Expr) -> Result<RationalTrig, StepError> {
    match expr {
        Expr::Number(value) => Ok(RationalTrig::constant(Algebraic::from_rat(*value))),
        Expr::X
        | Expr::Pi
        | Expr::E
        | Expr::Angle(_, _)
        | Expr::Exp(_, _)
        | Expr::Abs(_)
        | Expr::Log { .. }
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_) => Err(StepError::UnsupportedTrig),
        // Walk the operand once: two walks per minus sign doubled the work
        // at every level, so a run of minus signs never finished.
        Expr::Neg(inner) => {
            let inner = trig_rational_inner(inner)?;
            Ok(RationalTrig {
                numerator: TrigPoly::zero().sub(&inner.numerator)?,
                denominator: inner.denominator,
            })
        }
        Expr::Add(a, b) => trig_rational_inner(a)?.add(&trig_rational_inner(b)?),
        Expr::Sub(a, b) => trig_rational_inner(a)?.sub(&trig_rational_inner(b)?),
        Expr::Mul(a, b) => trig_rational_inner(a)?.mul(&trig_rational_inner(b)?),
        Expr::Div(a, b) => trig_rational_inner(a)?.div(&trig_rational_inner(b)?),
        Expr::Pow(base, by) => trig_rational_inner(base)?.pow(*by),
        Expr::Sqrt(_) => Ok(RationalTrig::constant(eval_constant(expr)?)),
        Expr::Sin(arg) => Ok(RationalTrig::from_poly(trig_sin(arg)?)),
        Expr::Cos(arg) => Ok(RationalTrig::from_poly(trig_cos(arg)?)),
        Expr::Tan(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            let (sin, cos) = sin_cos_m(multiple, offset)?;
            RationalTrig::from_poly(sin).div(&RationalTrig::from_poly(cos))
        }
        Expr::Sec(arg) => {
            let cos = RationalTrig::from_poly(trig_cos(arg)?);
            RationalTrig::one().div(&cos)
        }
        Expr::Csc(arg) => {
            let sin = RationalTrig::from_poly(trig_sin(arg)?);
            RationalTrig::one().div(&sin)
        }
        Expr::Cot(arg) => {
            let sin = RationalTrig::from_poly(trig_sin(arg)?);
            RationalTrig::from_poly(trig_cos(arg)?).div(&sin)
        }
    }
}

/// One written factor whose zeros can make an expression undefined. Products
/// are split so a power such as `cos(x)^3` still matches the same zero set as
/// `cos(x)`; sums stay whole because their zero set is not a union.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TrigFactor {
    Sin(i32, Rational),
    Cos(i32, Rational),
    Poly(TrigPoly),
}

impl TrigFactor {
    pub(super) fn poly(&self) -> Result<TrigPoly, StepError> {
        match self {
            TrigFactor::Sin(multiple, offset) => Ok(sin_cos_m(*multiple, *offset)?.0),
            TrigFactor::Cos(multiple, offset) => Ok(sin_cos_m(*multiple, *offset)?.1),
            TrigFactor::Poly(poly) => Ok(poly.clone()),
        }
    }

    pub(super) fn is_constant(&self) -> bool {
        matches!(self, TrigFactor::Poly(poly) if poly.is_constant())
    }

    /// Whether every zero of `other` is also a zero of this factor. Proportional
    /// trig polynomials have the same zero set; equal function factors are an
    /// exact shortcut. A power of either factor is proportional too, and a
    /// power has the same zeros as its base (as `1 - sin(x)^2 = cos(x)^2`
    /// shows), so proportionality to a power proves it exactly as well.
    /// This is a proof, not a sampled check.
    pub(super) fn covers(&self, other: &Self) -> Result<bool, StepError> {
        if self == other {
            return Ok(true);
        }
        let known = self.poly()?;
        let claimed = other.poly()?;
        if known.is_constant() || claimed.is_constant() {
            return known.proportional(&claimed);
        }
        if known.proportional(&claimed)? {
            return Ok(true);
        }
        for power in 2..=8 {
            if let Ok(raised) = known.pow(power) {
                if raised.proportional(&claimed)? {
                    return Ok(true);
                }
            }
            if let Ok(raised) = claimed.pow(power) {
                if raised.proportional(&known)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

pub(super) fn merge_factors(mut left: Vec<TrigFactor>, right: Vec<TrigFactor>) -> Vec<TrigFactor> {
    for factor in right {
        if !left.contains(&factor) {
            left.push(factor);
        }
    }
    left
}

/// The exact value of a trigonometric expression together with the written
/// factors that make it undefined (`poles`) and the factors that make it zero
/// (`zeros`). The value is still the single-angle rational trig form, so all
/// arithmetic stays exact.
pub(super) struct TrigForm {
    pub(super) value: RationalTrig,
    pub(super) poles: Vec<TrigFactor>,
    pub(super) zeros: Vec<TrigFactor>,
}

pub(super) fn trig_form(expr: &Expr) -> Result<TrigForm, StepError> {
    if depth_over(expr, MAX_TRIG_FORM_DEPTH) {
        return Err(StepError::UnsupportedTrig);
    }
    trig_form_inner(expr)
}

pub(super) fn trig_form_inner(expr: &Expr) -> Result<TrigForm, StepError> {
    match expr {
        Expr::Number(_) | Expr::Sqrt(_) => Ok(TrigForm {
            value: trig_rational(expr)?,
            poles: Vec::new(),
            zeros: Vec::new(),
        }),
        Expr::X
        | Expr::Pi
        | Expr::E
        | Expr::Angle(_, _)
        | Expr::Exp(_, _)
        | Expr::Abs(_)
        | Expr::Log { .. }
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_) => Err(StepError::UnsupportedTrig),
        Expr::Neg(inner) => {
            let form = trig_form_inner(inner)?;
            Ok(TrigForm {
                value: form.value.neg()?,
                poles: form.poles,
                zeros: form.zeros,
            })
        }
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let left = trig_form_inner(a)?;
            let right = trig_form_inner(b)?;
            let value = if matches!(expr, Expr::Add(_, _)) {
                left.value.add(&right.value)?
            } else {
                left.value.sub(&right.value)?
            };
            let zeros = if value.numerator.is_zero() || value.numerator.is_constant() {
                Vec::new()
            } else {
                vec![TrigFactor::Poly(value.numerator.clone())]
            };
            Ok(TrigForm {
                value,
                poles: merge_factors(left.poles, right.poles),
                zeros,
            })
        }
        Expr::Mul(a, b) => {
            let left = trig_form_inner(a)?;
            let right = trig_form_inner(b)?;
            Ok(TrigForm {
                value: left.value.mul(&right.value)?,
                poles: merge_factors(left.poles, right.poles),
                zeros: merge_factors(left.zeros, right.zeros),
            })
        }
        Expr::Div(a, b) => {
            let left = trig_form_inner(a)?;
            let right = trig_form_inner(b)?;
            let value = left.value.div(&right.value)?;
            Ok(TrigForm {
                value,
                poles: merge_factors(merge_factors(left.poles, right.poles), right.zeros),
                // A quotient's zeros are a subset of its numerator's zeros.
                // Keeping the numerator factors is a conservative overestimate.
                zeros: left.zeros,
            })
        }
        Expr::Pow(base, by) => {
            let form = trig_form_inner(base)?;
            let value = form.value.pow(*by)?;
            let base_zeros = form.zeros;
            let poles = if *by <= 0 {
                merge_factors(form.poles, base_zeros.clone())
            } else {
                form.poles
            };
            let zeros = if *by > 0 { base_zeros } else { Vec::new() };
            Ok(TrigForm {
                value,
                poles,
                zeros,
            })
        }
        Expr::Sin(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            Ok(TrigForm {
                value: trig_rational(expr)?,
                poles: Vec::new(),
                zeros: vec![TrigFactor::Sin(multiple, offset)],
            })
        }
        Expr::Cos(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            Ok(TrigForm {
                value: trig_rational(expr)?,
                poles: Vec::new(),
                zeros: vec![TrigFactor::Cos(multiple, offset)],
            })
        }
        Expr::Tan(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            Ok(TrigForm {
                value: trig_rational(expr)?,
                poles: vec![TrigFactor::Cos(multiple, offset)],
                zeros: vec![TrigFactor::Sin(multiple, offset)],
            })
        }
        Expr::Sec(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            Ok(TrigForm {
                value: trig_rational(expr)?,
                poles: vec![TrigFactor::Cos(multiple, offset)],
                zeros: Vec::new(),
            })
        }
        Expr::Csc(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            Ok(TrigForm {
                value: trig_rational(expr)?,
                poles: vec![TrigFactor::Sin(multiple, offset)],
                zeros: Vec::new(),
            })
        }
        Expr::Cot(arg) => {
            let (multiple, offset) = trig_argument(arg)?;
            Ok(TrigForm {
                value: trig_rational(expr)?,
                poles: vec![TrigFactor::Sin(multiple, offset)],
                zeros: vec![TrigFactor::Cos(multiple, offset)],
            })
        }
    }
}

pub(super) fn poles_covered(
    claimed: &[TrigFactor],
    original: &[TrigFactor],
) -> Result<bool, StepError> {
    for factor in claimed {
        if factor.is_constant() {
            continue;
        }
        let mut covered = false;
        for known in original {
            if known.covers(factor)? {
                covered = true;
                break;
            }
        }
        if !covered {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn derivative_trig_error(error: StepError) -> StepError {
    match error {
        StepError::UnsupportedTrig | StepError::TrigEquation => StepError::UnsupportedDerivative,
        other => other,
    }
}

/// Check a derivative claim whose body or written side uses trigonometric
/// functions. The derivative is symbolic and exact; a wrong claim needs an
/// exact special-angle witness, and a claim that is only narrower on its
/// written domain stays grey rather than borrowing an angle it cannot prove.
pub(super) fn trig_derivative_claim(
    expression: &Expr,
    written: &Expr,
) -> Result<DerivativeCheck, StepError> {
    let function = trig_form(expression).map_err(derivative_trig_error)?;
    let claimed = trig_form(written).map_err(derivative_trig_error)?;
    if function.value.denominator.is_zero() || claimed.value.denominator.is_zero() {
        return Err(StepError::Undefined);
    }
    let derivative = function.value.derivative().map_err(derivative_trig_error)?;
    let domain = if function.poles.is_empty() {
        DerivativeDomain::AllReals
    } else {
        DerivativeDomain::Unlisted
    };
    let difference = derivative
        .numerator
        .mul(&claimed.value.denominator)
        .map_err(derivative_trig_error)?
        .sub(
            &claimed
                .value
                .numerator
                .mul(&derivative.denominator)
                .map_err(derivative_trig_error)?,
        )
        .map_err(derivative_trig_error)?;
    if difference.is_zero() {
        if poles_covered(&claimed.poles, &function.poles)? {
            return Ok(DerivativeCheck::Right { domain });
        }
        for angle in trig_witness_angles() {
            if derivative.value_at(angle)?.is_some() && claimed.value.value_at(angle)?.is_none() {
                return Ok(DerivativeCheck::undefined_at(angle.display()));
            }
        }
        return Err(StepError::UnprovenTrigDomain);
    }
    for angle in trig_witness_angles() {
        if let (Some(actual), Some(shown)) =
            (derivative.value_at(angle)?, claimed.value.value_at(angle)?)
        {
            if actual != shown {
                return Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::TrigValue {
                        at: angle,
                        actual: Box::new(actual),
                        claimed: Box::new(shown),
                    },
                });
            }
        }
    }
    Err(StepError::UnprovenTrig)
}

pub(super) fn trig_witness_angles() -> Vec<TrigAngle> {
    [
        (0, 1),
        (1, 6),
        (1, 4),
        (1, 3),
        (1, 2),
        (2, 3),
        (3, 4),
        (5, 6),
        (1, 1),
        (7, 6),
        (5, 4),
        (4, 3),
        (3, 2),
        (5, 3),
        (7, 4),
        (11, 6),
    ]
    .into_iter()
    .filter_map(|(n, d)| {
        Some(TrigAngle {
            turns: Rational::new(n, d)?,
            unit: AngleUnit::Radians,
        })
    })
    .collect()
}

pub(super) fn trig_parse_error(error: ParseError) -> StepError {
    match error {
        ParseError::Empty | ParseError::UnexpectedEnd | ParseError::Unexpected(_) => {
            StepError::TrigForm
        }
        _ => StepError::UnsupportedTrig,
    }
}

pub(super) fn has_decimal(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    chars
        .windows(3)
        .any(|w| w[0].is_ascii_digit() && w[1] == '.' && w[2].is_ascii_digit())
}

/// One exact constant value: an algebraic number, or an angle. Inverse
/// trigonometric values are angles, so a claim such as `asin(1/2) = pi/6`
/// compares two angles and never pretends an angle is an algebraic number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ConstValue {
    Num(Algebraic),
    Angle(TrigAngle),
}

/// The exact constant value of an expression, when the bounded forms can
/// prove one. An inverse trigonometric form counts only at an exactly
/// special principal angle; every other inverse value is None and the claim
/// stays grey.
fn const_value(expr: &Expr) -> Option<ConstValue> {
    if let Ok(value) = eval_constant(expr) {
        return Some(ConstValue::Num(value));
    }
    match expr {
        Expr::Asin(arg) => {
            inverse_angle_value(InvKind::Asin, eval_constant(arg).ok()?).map(ConstValue::Angle)
        }
        Expr::Acos(arg) => {
            inverse_angle_value(InvKind::Acos, eval_constant(arg).ok()?).map(ConstValue::Angle)
        }
        Expr::Atan(arg) => {
            inverse_angle_value(InvKind::Atan, eval_constant(arg).ok()?).map(ConstValue::Angle)
        }
        Expr::Neg(inner) => match const_value(inner)? {
            ConstValue::Num(value) => value.neg().map(ConstValue::Num),
            ConstValue::Angle(angle) => Some(ConstValue::Angle(TrigAngle {
                turns: angle.turns.negated()?,
                unit: angle.unit,
            })),
        },
        Expr::Add(a, b) => angle_sum(const_value(a)?, const_value(b)?, false),
        Expr::Sub(a, b) => angle_sum(const_value(a)?, const_value(b)?, true),
        Expr::Mul(a, b) => angle_scale(const_value(a)?, const_value(b)?),
        Expr::Div(a, b) => angle_quotient(const_value(a)?, const_value(b)?),
        Expr::Pow(base, 1) => const_value(base),
        _ => const_angle(expr).ok().map(ConstValue::Angle),
    }
}

fn angle_sum(left: ConstValue, right: ConstValue, subtract: bool) -> Option<ConstValue> {
    let (ConstValue::Angle(left), ConstValue::Angle(right)) = (left, right) else {
        return None;
    };
    let turns = if subtract {
        left.turns.minus(right.turns)?
    } else {
        left.turns.plus(right.turns)?
    };
    Some(ConstValue::Angle(TrigAngle {
        turns,
        unit: left.unit,
    }))
}

fn angle_scale(left: ConstValue, right: ConstValue) -> Option<ConstValue> {
    let scaled = |angle: TrigAngle, factor: Algebraic| {
        let factor = factor.rational()?;
        Some(ConstValue::Angle(TrigAngle {
            turns: angle.turns.times(factor)?,
            unit: angle.unit,
        }))
    };
    match (left, right) {
        (ConstValue::Angle(angle), ConstValue::Num(factor)) => scaled(angle, factor),
        (ConstValue::Num(factor), ConstValue::Angle(angle)) => scaled(angle, factor),
        _ => None,
    }
}

fn angle_quotient(left: ConstValue, right: ConstValue) -> Option<ConstValue> {
    let (ConstValue::Angle(angle), ConstValue::Num(factor)) = (left, right) else {
        return None;
    };
    Some(ConstValue::Angle(TrigAngle {
        turns: angle.turns.over(factor.rational()?)?,
        unit: angle.unit,
    }))
}

/// The angle a constant side denotes, when it denotes one at all. A bare
/// numeric zero is the zero angle; any other number is not an angle.
fn angle_of(value: Option<ConstValue>) -> Option<TrigAngle> {
    match value {
        Some(ConstValue::Angle(angle)) => Some(angle),
        Some(ConstValue::Num(value)) if value.is_zero() => Some(TrigAngle {
            turns: Rational::ZERO,
            unit: AngleUnit::Radians,
        }),
        _ => None,
    }
}

/// Whether two sides meet at a sampled angle, or cross between two of them.
/// This only ever turns a red line grey, so a crossing at a pole is harmless.
fn holds_somewhere(left: &RationalTrig, right: &RationalTrig) -> Result<bool, StepError> {
    let mut seen = [false; 2];
    for angle in trig_witness_angles() {
        let (Some(a), Some(b)) = (left.value_at(angle)?, right.value_at(angle)?) else {
            continue;
        };
        let gap = a.sub(b).ok_or(StepError::Overflow)?;
        if gap.is_zero() {
            return Ok(true);
        }
        seen[usize::from(gap.roughly() > 0.0)] = true;
    }
    Ok(seen == [true; 2])
}

/// Whether `line` says again the trig equation of the line above it: the same
/// difference of sides up to a number (`cos(x) - sin(x) = 0`, `cos(x) = sin(x)`),
/// or the derivative above it set to zero.
pub(crate) fn same_trig_equation(above: &str, line: &str) -> bool {
    let gap = |text: &str, alone: bool| {
        let (left, right) = split_exact_equality(text)?;
        let right = trig_rational(&parse(right).ok()?).ok()?;
        if alone {
            return Some(right.numerator);
        }
        let left = trig_rational(&parse(left).ok()?).ok()?;
        let (a, b) = (left.numerator.mul(&right.denominator), right.numerator.mul(&left.denominator));
        a.ok()?.sub(&b.ok()?).ok()
    };
    let Some(here) = gap(line, false).filter(|gap| !gap.is_zero()) else {
        return false;
    };
    [false, true]
        .into_iter()
        .filter_map(|alone| gap(above, alone))
        .any(|known| !known.is_zero() && known.proportional(&here) == Ok(true))
}

/// Checks one trig value or identity claim. A variable equality is treated as
/// an identity claim only when both sides carry trig structure, or one side is
/// a constant and the other has at least two trig terms. That leaves a single
/// trig term equal to a constant in the grey equation lane instead of calling
/// an equation false. Every red verdict carries an exact special angle or
/// exact algebraic value; anything else is refused.
pub fn trig_claim(input: &str) -> Result<TrigCheck, StepError> {
    // A claim naming the second angle belongs to the two-angle lane: the
    // shared parser accepts `x` only, so every such line was grey before
    // that lane existed. The routing stays inside this one trig entry
    // point, so a trig line is still judged by exactly one lane.
    if super::trig_two::has_standalone_y(input) {
        return super::trig_two::two_angle_claim(input);
    }
    let (left_text, right_text) = split_exact_equality(input).ok_or(StepError::TrigForm)?;
    let left = parse(left_text).map_err(trig_parse_error)?;
    let right = parse(right_text).map_err(trig_parse_error)?;
    if !left.contains_trig() && !right.contains_trig() {
        return Err(StepError::UnsupportedTrig);
    }
    if !left.names_x() && !right.names_x() {
        let left_value = const_value(&left);
        let right_value = const_value(&right);
        let angle_claim = matches!(left_value, Some(ConstValue::Angle(_)))
            || matches!(right_value, Some(ConstValue::Angle(_)));
        if angle_claim {
            let (Some(actual), Some(claimed)) = (angle_of(left_value), angle_of(right_value))
            else {
                return Err(StepError::UnsupportedTrig);
            };
            if actual.turns == claimed.turns {
                return Ok(TrigCheck::Right(TrigProof::Angle(actual)));
            }
            return Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Angle { actual, claimed },
            });
        }
        let actual = eval_constant(&left)?;
        let claimed = eval_constant(&right)?;
        if actual == claimed {
            return Ok(TrigCheck::Right(TrigProof::Value(actual)));
        }
        // A decimal against an irrational exact value is an approximation, not
        // a proof that the line is wrong. Leave it grey.
        if (has_decimal(left_text) || has_decimal(right_text))
            && (actual.rational().is_none() || claimed.rational().is_none())
        {
            return Err(StepError::UnsupportedTrig);
        }
        return Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Value { actual, claimed },
        });
    }
    let left_terms = trig_top_terms(&left);
    let right_terms = trig_top_terms(&right);
    let left = trig_rational(&left)?;
    let right = trig_rational(&right)?;
    if left.denominator.is_zero() || right.denominator.is_zero() {
        return Err(StepError::Undefined);
    }
    let difference = left
        .numerator
        .mul(&right.denominator)?
        .sub(&right.numerator.mul(&left.denominator)?)?;
    let same = difference.is_zero();
    let same_domain = left.denominator.proportional(&right.denominator)?
        || (2..=4u32).any(|k| {
            left.denominator
                .pow(k)
                .ok()
                .and_then(|p| p.proportional(&right.denominator).ok())
                .unwrap_or(false)
                || right
                    .denominator
                    .pow(k)
                    .ok()
                    .and_then(|p| left.denominator.proportional(&p).ok())
                    .unwrap_or(false)
        });
    let both_sides = left_terms > 0 && right_terms > 0;
    let one_sum = (left_terms >= 2 && right_terms == 0) || (left_terms == 0 && right_terms >= 2);
    // A quotient such as sin(x)/sin(x) is a domain-only rewrite: it is already
    // an identity away from its written holes. A single trig term against a
    // different constant is an equation, not an identity claim.
    let domain_only = (left_terms > 0 || right_terms > 0) && same && !same_domain;
    if !(both_sides || one_sum || domain_only) {
        return Err(StepError::TrigEquation);
    }
    if same && same_domain {
        return Ok(TrigCheck::Right(TrigProof::Identity {
            exclusions: left.has_exclusions(),
        }));
    }
    // A sum set to zero that holds at some angles is an equation to solve,
    // as in `cos(x) - sin(x) = 0`. Nobody states an identity that way.
    let zero = left.numerator.is_zero() || right.numerator.is_zero();
    if one_sum && zero && !same && holds_somewhere(&left, &right)? {
        return Err(StepError::TrigEquation);
    }
    let mut domain_witness = None;
    for angle in trig_witness_angles() {
        let left_value = left.value_at(angle)?;
        let right_value = right.value_at(angle)?;
        match (left_value, right_value) {
            (Some(a), Some(b)) if a != b => {
                return Ok(TrigCheck::Wrong {
                    evidence: TrigEvidence::Identity {
                        at: angle,
                        left: a,
                        right: b,
                    },
                });
            }
            (Some(a), None) if domain_witness.is_none() => {
                domain_witness = Some((angle, Some(a), None));
            }
            (None, Some(b)) if domain_witness.is_none() => {
                domain_witness = Some((angle, None, Some(b)));
            }
            _ => {}
        }
    }
    if let Some((at, left, right)) = domain_witness {
        let evidence = TrigEvidence::Domain { at, left, right };
        // Proven equal on the common domain, with an exact point where
        // exactly one side is undefined: a domain-only rewrite, yellow and
        // never red. A difference the loop never witnessed as differing
        // values stays red on this same domain witness, exactly as before.
        return Ok(if same {
            TrigCheck::DomainOnly(Box::new(evidence))
        } else {
            TrigCheck::Wrong { evidence }
        });
    }
    if same {
        Err(StepError::UnprovenTrigDomain)
    } else {
        Err(StepError::UnprovenTrig)
    }
}
