use super::*;

/// An exact fraction, kept reduced with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    pub(super) n: i128,
    pub(super) d: i128,
}

impl Rational {
    pub const ZERO: Rational = Rational { n: 0, d: 1 };
    pub const ONE: Rational = Rational { n: 1, d: 1 };

    /// A reduced fraction. None for a zero denominator or an overflowing value.
    pub fn new(n: i128, d: i128) -> Option<Self> {
        // Fast paths with the same refusal results as the gcd path below:
        // `i128::MIN` has no representable absolute value, so it is refused.
        if n == 0 {
            return if d == 0 || d == i128::MIN { None } else { Some(Rational::ZERO) };
        }
        if d == 1 {
            return if n == i128::MIN { None } else { Some(Rational { n, d: 1 }) };
        }
        if d == -1 {
            return n.checked_neg().map(|v| Rational { n: v, d: 1 });
        }
        let (mut a, mut b) = (n.checked_abs()?, d.checked_abs()?);
        if b == 0 {
            return None;
        }
        while b != 0 {
            (a, b) = (b, a % b);
        }
        let g = a.max(1) * d.signum();
        Some(Rational { n: n / g, d: d / g })
    }

    pub fn from_int(n: i128) -> Self {
        Rational { n, d: 1 }
    }

    pub fn numer(self) -> i128 {
        self.n
    }

    pub fn denom(self) -> i128 {
        self.d
    }

    pub fn is_zero(self) -> bool {
        self.n == 0
    }

    pub fn negated(self) -> Option<Self> {
        Some(Rational {
            n: self.n.checked_neg()?,
            d: self.d,
        })
    }

    pub fn plus(self, o: Self) -> Option<Self> {
        // Integer fast path. A sum of `i128::MIN` is refused, matching
        // `Rational::new`, whose absolute-value step cannot represent it.
        if self.d == 1 && o.d == 1 {
            let s = self.n.checked_add(o.n)?;
            return if s == i128::MIN { None } else { Some(Rational { n: s, d: 1 }) };
        }
        if self.n == 0 && self.d == 1 && o.n != i128::MIN {
            return Some(o);
        }
        if o.n == 0 && o.d == 1 && self.n != i128::MIN {
            return Some(self);
        }
        Rational::new(
            self.n
                .checked_mul(o.d)?
                .checked_add(o.n.checked_mul(self.d)?)?,
            self.d.checked_mul(o.d)?,
        )
    }

    pub fn minus(self, o: Self) -> Option<Self> {
        self.plus(o.negated()?)
    }

    pub fn times(self, o: Self) -> Option<Self> {
        if self.n == 0 || o.n == 0 {
            return match self.d.checked_mul(o.d) {
                Some(p) if p != i128::MIN => Some(Rational::ZERO),
                _ => None,
            };
        }
        if o.n == 1 && o.d == 1 && self.n != i128::MIN {
            return Some(self);
        }
        if self.n == 1 && self.d == 1 && o.n != i128::MIN {
            return Some(o);
        }
        if self.d == 1 && o.d == 1 {
            let p = self.n.checked_mul(o.n)?;
            return if p == i128::MIN { None } else { Some(Rational { n: p, d: 1 }) };
        }
        Rational::new(self.n.checked_mul(o.n)?, self.d.checked_mul(o.d)?)
    }

    pub fn over(self, o: Self) -> Option<Self> {
        if o.is_zero() {
            return None;
        }
        if self.d == 1 && o.d == 1 {
            return Rational::new(self.n, o.n);
        }
        if self.n == 0 {
            return match self.d.checked_mul(o.n) {
                Some(p) if p != 0 && p != i128::MIN => Some(Rational::ZERO),
                _ => None,
            };
        }
        Rational::new(self.n.checked_mul(o.d)?, self.d.checked_mul(o.n)?)
    }

    pub fn pow(self, by: i32) -> Option<Self> {
        let mut n = by.unsigned_abs();
        let mut base = self;
        let mut out = Rational::ONE;
        while n > 0 {
            if n & 1 == 1 {
                out = out.times(base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.times(base)?;
            }
        }
        if by < 0 {
            Rational::ONE.over(out)
        } else {
            Some(out)
        }
    }

    /// The exact square root, or None when it is irrational or negative.
    pub(super) fn exact_sqrt(self) -> Option<Self> {
        self.exact_root(2)
    }

    /// The exact `k`th root, or None when it is irrational or negative under
    /// an even root. Binary search, never a float.
    pub(super) fn exact_root(self, k: u32) -> Option<Self> {
        if k == 0 {
            return None;
        }
        let (n, d) = (self.n, self.d);
        if n < 0 && k.is_multiple_of(2) {
            return None;
        }
        let rn = integer_root(n.unsigned_abs(), k)?;
        let rd = integer_root(d as u128, k)?;
        Rational::new(
            i128::try_from(rn).ok()?.checked_mul(n.signum())?,
            i128::try_from(rd).ok()?,
        )
    }
}

/// The exact `k`th root of a nonnegative integer, or None when it is not a
/// perfect power of that degree.
pub(super) fn integer_root(n: u128, k: u32) -> Option<u128> {
    if k == 1 {
        return Some(n);
    }
    let mut lo = 0u128;
    let mut hi = (1u128 << 64).min(n.saturating_add(1));
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        match pow_u128(mid, k) {
            Some(power) if power <= n => lo = mid,
            _ => hi = mid,
        }
    }
    if pow_u128(lo, k) == Some(n) {
        Some(lo)
    } else {
        None
    }
}

pub(super) fn pow_u128(base: u128, mut by: u32) -> Option<u128> {
    let mut out = 1u128;
    let mut square = base;
    while by > 0 {
        if by & 1 == 1 {
            out = out.checked_mul(square)?;
        }
        by >>= 1;
        if by > 0 {
            square = square.checked_mul(square)?;
        }
    }
    Some(out)
}

/// Greatest common divisor, always nonnegative. None when it cannot be
/// represented as an `i128`; Euclid runs on unsigned values so `i128::MIN`
/// cannot overflow it.
pub(super) fn gcd(a: i128, b: i128) -> Option<i128> {
    let (mut x, mut y) = (a.unsigned_abs(), b.unsigned_abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    i128::try_from(x).ok()
}

/// Least common multiple, always nonnegative. None on overflow.
pub(super) fn lcm(a: i128, b: i128) -> Option<i128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    (a / gcd(a, b)?).checked_mul(b)?.checked_abs()
}

/// The unit written on a trigonometric angle. Radians are the default when no
/// unit is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AngleUnit {
    Radians,
    Degrees,
}

/// A parsed expression. Division and subtraction stay visible so a later
/// checker can reject forms this parser accepts but cannot prove.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Number(Rational),
    X,
    Neg(Box<Expr>),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    Pow(Box<Expr>, i32),
    /// A power whose exponent is written, as in `2^x`.
    Exp(Box<Expr>, Box<Expr>),
    /// A principal square root.
    Sqrt(Box<Expr>),
    /// A logarithm with a written base, as in `log_2(x)`.
    Log {
        base: Box<Expr>,
        arg: Box<Expr>,
    },
    Sin(Box<Expr>),
    Cos(Box<Expr>),
    Tan(Box<Expr>),
    Sec(Box<Expr>),
    Csc(Box<Expr>),
    Cot(Box<Expr>),
    /// The principal arcsine of the argument.
    Asin(Box<Expr>),
    /// The principal arccosine of the argument.
    Acos(Box<Expr>),
    /// The principal arctangent of the argument.
    Atan(Box<Expr>),
    /// The constant pi. It is exact only inside a supported trig angle.
    Pi,
    /// Euler's number. It is not a rational, so it is exact only as an
    /// exponential base or inside a natural logarithm.
    E,
    /// A trig argument with an explicit unit, as in `30°` or `30 deg`.
    Angle(Box<Expr>, AngleUnit),
}

impl Expr {
    /// The exact value, when there is no variable. None on overflow or
    /// undefined arithmetic; this is evaluation, not solving. Trig values are
    /// evaluated by the trig lane, not this generic rational evaluator.
    pub fn constant(&self) -> Option<Rational> {
        match self {
            Expr::Number(v) => Some(*v),
            Expr::X => None,
            Expr::Neg(v) => v.constant()?.negated(),
            Expr::Add(a, b) => a.constant()?.plus(b.constant()?),
            Expr::Sub(a, b) => a.constant()?.minus(b.constant()?),
            Expr::Mul(a, b) => a.constant()?.times(b.constant()?),
            Expr::Div(a, b) => a.constant()?.over(b.constant()?),
            Expr::Pow(a, by) => rational_power(a.constant()?, Rational::from_int(i128::from(*by))),
            Expr::Exp(a, b) => rational_power(a.constant()?, b.constant()?),
            Expr::Sqrt(a) => a.constant()?.exact_sqrt(),
            Expr::Log { base, arg } => exact_log(base.constant()?, arg.constant()?),
            Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Asin(_)
            | Expr::Acos(_)
            | Expr::Atan(_)
            | Expr::Pi
            | Expr::E
            | Expr::Angle(_, _) => None,
        }
    }

    pub(super) fn contains_sqrt(&self) -> bool {
        match self {
            Expr::Sqrt(_) => true,
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => a.contains_sqrt(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_sqrt() || b.contains_sqrt(),
            Expr::Log { base, arg } => base.contains_sqrt() || arg.contains_sqrt(),
        }
    }

    pub(super) fn contains_written_exponent(&self) -> bool {
        match self {
            Expr::Exp(_, _) => true,
            Expr::Number(_) | Expr::X | Expr::Sqrt(_) | Expr::Pi | Expr::E => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => a.contains_written_exponent(),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
                a.contains_written_exponent() || b.contains_written_exponent()
            }
            Expr::Log { base, arg } => {
                base.contains_written_exponent() || arg.contains_written_exponent()
            }
        }
    }

    pub(super) fn contains_log(&self) -> bool {
        match self {
            Expr::Log { .. } => true,
            Expr::Number(_) | Expr::X | Expr::Sqrt(_) | Expr::Pi | Expr::E => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => a.contains_log(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_log() || b.contains_log(),
        }
    }

    pub(super) fn contains_trig(&self) -> bool {
        match self {
            Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Asin(_)
            | Expr::Acos(_)
            | Expr::Atan(_) => true,
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
            Expr::Neg(a) | Expr::Pow(a, _) | Expr::Sqrt(a) | Expr::Angle(a, _) => a.contains_trig(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_trig() || b.contains_trig(),
            Expr::Log { base, arg } => base.contains_trig() || arg.contains_trig(),
        }
    }

    pub(super) fn has_pi(&self) -> bool {
        match self {
            Expr::Pi => true,
            Expr::E | Expr::Number(_) | Expr::X => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sqrt(a)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => a.has_pi(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.has_pi() || b.has_pi(),
            Expr::Log { base, arg } => base.has_pi() || arg.has_pi(),
        }
    }

    pub(super) fn contains_e(&self) -> bool {
        match self {
            Expr::E => true,
            Expr::Number(_) | Expr::X | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sqrt(a)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => a.contains_e(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_e() || b.contains_e(),
            Expr::Log { base, arg } => base.contains_e() || arg.contains_e(),
        }
    }

    pub(super) fn has_exp_log(&self) -> bool {
        self.contains_log() || self.contains_written_exponent() || self.contains_e()
    }

    pub(crate) fn has_special(&self) -> bool {
        self.contains_sqrt()
            || self.contains_log()
            || self.contains_written_exponent()
            || self.contains_trig()
            || self.contains_e()
            || self.has_pi()
    }

    /// Whether the expression names the variable `x` at all.
    pub(super) fn names_x(&self) -> bool {
        match self {
            Expr::X => true,
            Expr::Number(_) | Expr::Pi | Expr::E => false,
            Expr::Neg(a)
            | Expr::Sqrt(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Asin(a)
            | Expr::Acos(a)
            | Expr::Atan(a)
            | Expr::Angle(a, _) => a.names_x(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.names_x() || b.names_x(),
            Expr::Log { base, arg } => base.names_x() || arg.names_x(),
        }
    }

    /// A written division, or a nonpositive power whose base is not a proven
    /// nonzero constant, excludes points that the special solver does not
    /// model. It refuses instead of dropping those exclusions.
    pub(crate) fn has_hidden_domain(&self) -> bool {
        match self {
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
            Expr::Neg(a) | Expr::Sqrt(a) | Expr::Sin(a) | Expr::Cos(a) | Expr::Angle(a, _) => {
                a.has_hidden_domain()
            }
            Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_) | Expr::Cot(_) => true,
            // Arcsine and arccosine restrict their argument to [-1, 1]; the
            // special solver does not model that interval.
            Expr::Asin(_) | Expr::Acos(_) => true,
            Expr::Atan(a) => a.has_hidden_domain(),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Exp(a, b) => {
                a.has_hidden_domain() || b.has_hidden_domain()
            }
            Expr::Div(a, b) => {
                !b.constant().is_some_and(|v| !v.is_zero())
                    || a.has_hidden_domain()
                    || b.has_hidden_domain()
            }
            Expr::Pow(base, by) => {
                (*by <= 0 && !base.constant().is_some_and(|value| !value.is_zero()))
                    || base.has_hidden_domain()
            }
            Expr::Log { base, arg } => base.has_hidden_domain() || arg.has_hidden_domain(),
        }
    }
}

/// An exact number in `Q(√2, √3)`: `a + b√2 + c√3 + d√6`. This is the smallest
/// field that holds every special-angle sine and cosine used by the bounded
/// trig lane. All arithmetic is exact rational arithmetic, never a float.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Algebraic {
    pub(super) c: [Rational; 4],
}

impl Algebraic {
    pub(super) const ZERO: Self = Self {
        c: [Rational::ZERO; 4],
    };
    pub(super) const ONE: Self = Self {
        c: [
            Rational::ONE,
            Rational::ZERO,
            Rational::ZERO,
            Rational::ZERO,
        ],
    };

    pub(super) fn from_rat(value: Rational) -> Self {
        Self {
            c: [value, Rational::ZERO, Rational::ZERO, Rational::ZERO],
        }
    }

    pub(super) fn rational(self) -> Option<Rational> {
        (self.c[1..].iter().all(|value| value.is_zero())).then_some(self.c[0])
    }

    pub(super) fn is_zero(self) -> bool {
        self.c.iter().all(|value| value.is_zero())
    }

    /// Exact sign of `a + b*sqrt(2) + c*sqrt(3) + d*sqrt(6)` in `Q(sqrt(2), sqrt(3))`,
    /// using zero-float exact rational squaring. Returns `None` only on rational overflow.
    pub(super) fn sign(self) -> Option<Ordering> {
        /// Exact sign of `a + b*sqrt(2)` in `Q(sqrt(2))`.
        fn sign_q_sqrt2(a: Rational, b: Rational) -> Option<Ordering> {
            let sa = a.numer().cmp(&0);
            let sb = b.numer().cmp(&0);
            match (sa, sb) {
                (Ordering::Equal, Ordering::Equal) => Some(Ordering::Equal),
                (Ordering::Greater | Ordering::Equal, Ordering::Greater | Ordering::Equal) => {
                    Some(Ordering::Greater)
                }
                (Ordering::Less | Ordering::Equal, Ordering::Less | Ordering::Equal) => {
                    Some(Ordering::Less)
                }
                _ => {
                    // Opposite signs: compare a^2 vs 2*b^2 (never equal since b != 0 and sqrt(2) is irrational).
                    let two = Rational::from_int(2);
                    let diff = a.times(a)?.minus(two.times(b.times(b)?)?)?;
                    Some(if diff.numer() > 0 { sa } else { sb })
                }
            }
        }
        let (a, b, c, d) = (self.c[0], self.c[1], self.c[2], self.c[3]);
        let su = sign_q_sqrt2(a, b)?;
        let sv = sign_q_sqrt2(c, d)?;
        match (su, sv) {
            (Ordering::Equal, Ordering::Equal) => Some(Ordering::Equal),
            (Ordering::Greater | Ordering::Equal, Ordering::Greater | Ordering::Equal) => {
                Some(Ordering::Greater)
            }
            (Ordering::Less | Ordering::Equal, Ordering::Less | Ordering::Equal) => {
                Some(Ordering::Less)
            }
            _ => {
                // Opposite signs for u + v*sqrt(3) with u = a + b*sqrt(2), v = c + d*sqrt(2):
                // compare u^2 vs 3*v^2 inside Q(sqrt(2)) (never equal since v != 0 and sqrt(3) not in Q(sqrt(2))).
                let two = Rational::from_int(2);
                let three = Rational::from_int(3);
                let six = Rational::from_int(6);
                let u2_0 = a.times(a)?.plus(two.times(b.times(b)?)?)?;
                let u2_1 = two.times(a.times(b)?)?;
                let three_v2_0 = three.times(c.times(c)?)?.plus(six.times(d.times(d)?)?)?;
                let three_v2_1 = six.times(c.times(d)?)?;
                let delta_0 = u2_0.minus(three_v2_0)?;
                let delta_1 = u2_1.minus(three_v2_1)?;
                let sd = sign_q_sqrt2(delta_0, delta_1)?;
                Some(if sd == Ordering::Greater { su } else { sv })
            }
        }
    }

    pub(super) fn add(self, o: Self) -> Option<Self> {
        let mut c = [Rational::ZERO; 4];
        for (i, slot) in c.iter_mut().enumerate() {
            *slot = self.c[i].plus(o.c[i])?;
        }
        Some(Self { c })
    }

    pub(super) fn sub(self, o: Self) -> Option<Self> {
        self.add(o.neg()?)
    }

    pub(super) fn neg(self) -> Option<Self> {
        let mut c = [Rational::ZERO; 4];
        for (i, slot) in c.iter_mut().enumerate() {
            *slot = self.c[i].negated()?;
        }
        Some(Self { c })
    }

    pub(super) fn mul(self, o: Self) -> Option<Self> {
        let (a, b) = (self.c, o.c);
        let two = Rational::from_int(2);
        let three = Rational::from_int(3);
        let six = Rational::from_int(6);
        let c0 = a[0]
            .times(b[0])?
            .plus(two.times(a[1].times(b[1])?)?)?
            .plus(three.times(a[2].times(b[2])?)?)?
            .plus(six.times(a[3].times(b[3])?)?)?;
        let c1 = a[0]
            .times(b[1])?
            .plus(a[1].times(b[0])?)?
            .plus(three.times(a[2].times(b[3])?)?)?
            .plus(three.times(a[3].times(b[2])?)?)?;
        let c2 = a[0]
            .times(b[2])?
            .plus(a[2].times(b[0])?)?
            .plus(two.times(a[1].times(b[3])?)?)?
            .plus(two.times(a[3].times(b[1])?)?)?;
        let c3 = a[0]
            .times(b[3])?
            .plus(a[3].times(b[0])?)?
            .plus(a[1].times(b[2])?)?
            .plus(a[2].times(b[1])?)?;
        Some(Self {
            c: [c0, c1, c2, c3],
        })
    }

    pub(super) fn inverse(self) -> Option<Self> {
        let (u0, u1, v0, v1) = (self.c[0], self.c[1], self.c[2], self.c[3]);
        let two = Rational::from_int(2);
        let three = Rational::from_int(3);
        let six = Rational::from_int(6);
        // Norm from Q(√3): (u + v√3)(u - v√3) = u² - 3v², in Q(√2).
        let p = u0
            .times(u0)?
            .plus(two.times(u1.times(u1)?)?)?
            .minus(three.times(v0.times(v0)?)?)?
            .minus(six.times(v1.times(v1)?)?)?;
        let q = two.times(u0.times(u1)?)?.minus(six.times(v0.times(v1)?)?)?;
        // Norm from Q(√2): p² - 2q², a rational.
        let den = p.times(p)?.minus(two.times(q.times(q)?)?)?;
        if den.is_zero() {
            return None;
        }
        let inv = Rational::ONE.over(den)?;
        let c0 = u0.times(p)?.minus(two.times(u1.times(q)?)?)?.times(inv)?;
        let c1 = u1.times(p)?.minus(u0.times(q)?)?.times(inv)?;
        let c2 = v1.times(two.times(q)?)?.minus(v0.times(p)?)?.times(inv)?;
        let c3 = v0.times(q)?.minus(v1.times(p)?)?.times(inv)?;
        Some(Self {
            c: [c0, c1, c2, c3],
        })
    }

    pub(super) fn div(self, o: Self) -> Option<Self> {
        self.mul(o.inverse()?)
    }

    pub(super) fn pow(self, by: i32) -> Option<Self> {
        if by < 0 {
            return self.inverse()?.pow(by.checked_neg()?);
        }
        let mut n = by as u32;
        let mut base = self;
        let mut out = Self::ONE;
        while n > 0 {
            if n & 1 == 1 {
                out = out.mul(base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(base)?;
            }
        }
        Some(out)
    }

    /// The exact square root of a rational in `Q(√2, √3)`, or None when the
    /// square-free part is outside this field.
    pub(super) fn sqrt_rational(value: Rational) -> Option<Self> {
        let n = value.numer();
        if n < 0 || value.denom() <= 0 {
            return None;
        }
        let m = u128::try_from(n)
            .ok()?
            .checked_mul(u128::try_from(value.denom()).ok()?)?;
        let (mut square, mut rest) = (1u128, m);
        let mut p = 2u128;
        while p <= 1000 && p.saturating_mul(p) <= rest {
            let p2 = p * p;
            while rest % p2 == 0 {
                rest /= p2;
                square = square.checked_mul(p)?;
            }
            p += 1;
        }
        let coeff = Rational::new(i128::try_from(square).ok()?, value.denom())?;
        let mut c = [Rational::ZERO; 4];
        match rest {
            1 => c[0] = coeff,
            2 => c[1] = coeff,
            3 => c[2] = coeff,
            6 => c[3] = coeff,
            _ => return None,
        }
        Some(Self { c })
    }

    pub fn display(self) -> String {
        let terms = [
            (self.c[0], ""),
            (self.c[1], "√2"),
            (self.c[2], "√3"),
            (self.c[3], "√6"),
        ];
        let mut out = String::new();
        for (value, radical) in terms {
            if value.is_zero() {
                continue;
            }
            let text = radical_term(value, radical);
            if out.is_empty() {
                out = text;
            } else if let Some(rest) = text.strip_prefix('-') {
                out.push_str(" - ");
                out.push_str(rest);
            } else {
                out.push_str(" + ");
                out.push_str(&text);
            }
        }
        if out.is_empty() {
            "0".into()
        } else {
            out
        }
    }
}

pub(super) fn rational_text(value: Rational) -> String {
    if value.denom() == 1 {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

pub(super) fn radical_term(value: Rational, radical: &str) -> String {
    if radical.is_empty() {
        return rational_text(value);
    }
    let negative = value.numer() < 0;
    let value = if negative {
        value.negated().unwrap()
    } else {
        value
    };
    let (n, d) = (value.numer(), value.denom());
    let body = if n == 1 && d == 1 {
        radical.to_string()
    } else if n == 1 {
        format!("{radical}/{d}")
    } else if d == 1 {
        format!("{n}{radical}")
    } else {
        format!("{n}{radical}/{d}")
    };
    if negative {
        format!("-{body}")
    } else {
        body
    }
}

/// One exact angle written as a number of half-turns of pi, plus the unit the
/// writer used. `turns` is radians divided by pi.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrigAngle {
    pub(super) turns: Rational,
    pub(super) unit: AngleUnit,
}

impl TrigAngle {
    pub fn turns(self) -> Rational {
        self.turns
    }

    pub fn unit(self) -> AngleUnit {
        self.unit
    }

    pub fn display(self) -> String {
        match self.unit {
            AngleUnit::Degrees => {
                let degrees = self
                    .turns
                    .times(Rational::from_int(180))
                    .unwrap_or(self.turns);
                format!("{}°", rational_text(degrees))
            }
            AngleUnit::Radians => {
                let negative = self.turns.numer() < 0;
                let value = if negative {
                    self.turns.negated().unwrap()
                } else {
                    self.turns
                };
                let (n, d) = (value.numer(), value.denom());
                let body = if d == 1 {
                    if n == 1 {
                        "π".to_string()
                    } else {
                        format!("{n}π")
                    }
                } else if n == 1 {
                    format!("π/{d}")
                } else {
                    format!("{n}π/{d}")
                };
                if negative {
                    format!("-{body}")
                } else {
                    body
                }
            }
        }
    }
}

/// The exact rational tangent of a special angle, or None when the cosine is
/// zero and the written function is undefined.
pub(super) fn special_sin_cos(turns: Rational) -> Option<(Algebraic, Algebraic)> {
    let full_turn = Rational::from_int(2);
    let two_denom = turns.denom().checked_mul(2)?;
    let whole = turns.numer().div_euclid(two_denom);
    let at = turns.minus(full_turn.times(Rational::from_int(whole))?)?;
    let degree = at.times(Rational::from_int(180))?;
    let zero = Rational::ZERO;
    let ninety = Rational::from_int(90);
    let one_eighty = Rational::from_int(180);
    let two_seventy = Rational::from_int(270);
    let three_sixty = Rational::from_int(360);
    let (sin, cos) = if compare(degree, zero).ok()? == Ordering::Equal {
        (Algebraic::ZERO, Algebraic::ONE)
    } else if compare(degree, ninety).ok()? == Ordering::Equal {
        (Algebraic::ONE, Algebraic::ZERO)
    } else if compare(degree, one_eighty).ok()? == Ordering::Equal {
        (Algebraic::ZERO, Algebraic::ONE.neg()?)
    } else if compare(degree, two_seventy).ok()? == Ordering::Equal {
        (Algebraic::ONE.neg()?, Algebraic::ZERO)
    } else {
        let (quadrant, reference) = if compare(degree, ninety).ok()? == Ordering::Less {
            (1, degree)
        } else if compare(degree, one_eighty).ok()? == Ordering::Less {
            (2, one_eighty.minus(degree)?)
        } else if compare(degree, two_seventy).ok()? == Ordering::Less {
            (3, degree.minus(one_eighty)?)
        } else {
            if compare(degree, three_sixty).ok()? != Ordering::Less {
                return None;
            }
            (4, three_sixty.minus(degree)?)
        };
        let (s, c) = if reference == Rational::from_int(30) {
            (
                Algebraic::from_rat(Rational::new(1, 2)?),
                Algebraic::from_rat(Rational::new(1, 2)?)
                    .mul(Algebraic::sqrt_rational(Rational::from_int(3))?)?,
            )
        } else if reference == Rational::from_int(45) {
            let s = Algebraic::sqrt_rational(Rational::new(1, 2)?)?;
            (s, s)
        } else if reference == Rational::from_int(60) {
            (
                Algebraic::from_rat(Rational::new(1, 2)?)
                    .mul(Algebraic::sqrt_rational(Rational::from_int(3))?)?,
                Algebraic::from_rat(Rational::new(1, 2)?),
            )
        } else {
            return None;
        };
        match quadrant {
            1 => (s, c),
            2 => (s, c.neg()?),
            3 => (s.neg()?, c.neg()?),
            _ => (s.neg()?, c),
        }
    };
    Some((sin, cos))
}

/// An exact power at a rational exponent, or None when the result is not
/// rational. Negative bases are only allowed under an odd root.
pub(super) fn rational_power(base: Rational, exponent: Rational) -> Option<Rational> {
    if base == Rational::ZERO && exponent == Rational::ZERO {
        return None;
    }
    let by = exponent.numer();
    let by = i32::try_from(by).ok()?;
    if exponent.denom() == 1 {
        return base.pow(by);
    }
    let root = u32::try_from(exponent.denom()).ok()?;
    base.exact_root(root)?.pow(by)
}

/// A rational logarithm, or None when the value is not an exact power of the
/// base. The search is bounded; beyond it the caller abstains.
pub(super) fn rational_log(base: Rational, value: Rational) -> Option<Rational> {
    if base.numer() <= 0 || value.numer() <= 0 || base == Rational::ONE {
        return None;
    }
    for q in 1i128..=8 {
        for p in -64i128..=64 {
            let left = base.pow(i32::try_from(p).ok()?);
            let right = value.pow(i32::try_from(q).ok()?);
            if let (Some(left), Some(right)) = (left, right) {
                if left == right {
                    return Rational::new(p, q);
                }
            }
        }
    }
    None
}

/// A written logarithm whose exact rational value exists, and whose base and
/// argument are in their domains.
pub(super) fn exact_log(base: Rational, arg: Rational) -> Option<Rational> {
    if base.numer() <= 0 || base == Rational::ONE || arg.numer() <= 0 {
        return None;
    }
    rational_log(base, arg)
}

pub(super) fn scale_linear(
    (x, p, c): (Rational, Rational, Rational),
    k: Rational,
) -> Option<(Rational, Rational, Rational)> {
    Some((x.times(k)?, p.times(k)?, c.times(k)?))
}

/// Reads `a*x + p*pi + c` with exact rational coefficients. Every other shape
/// is refused; that is what keeps the trig lane bounded.
pub(super) fn linear_argument(expr: &Expr) -> Option<(Rational, Rational, Rational)> {
    match expr {
        Expr::Number(value) => Some((Rational::ZERO, Rational::ZERO, *value)),
        Expr::X => Some((Rational::ONE, Rational::ZERO, Rational::ZERO)),
        Expr::Pi => Some((Rational::ZERO, Rational::ONE, Rational::ZERO)),
        Expr::E => None,
        Expr::Neg(inner) => {
            let (x, p, c) = linear_argument(inner)?;
            Some((x.negated()?, p.negated()?, c.negated()?))
        }
        Expr::Add(a, b) => {
            let (ax, ap, ac) = linear_argument(a)?;
            let (bx, bp, bc) = linear_argument(b)?;
            Some((ax.plus(bx)?, ap.plus(bp)?, ac.plus(bc)?))
        }
        Expr::Sub(a, b) => {
            let (ax, ap, ac) = linear_argument(a)?;
            let (bx, bp, bc) = linear_argument(b)?;
            Some((ax.minus(bx)?, ap.minus(bp)?, ac.minus(bc)?))
        }
        Expr::Mul(a, b) => {
            if let Some(k) = rational_constant(a) {
                return scale_linear(linear_argument(b)?, k);
            }
            if let Some(k) = rational_constant(b) {
                return scale_linear(linear_argument(a)?, k);
            }
            None
        }
        Expr::Div(a, b) => {
            let k = rational_constant(b)?;
            if k.is_zero() {
                return None;
            }
            scale_linear(linear_argument(a)?, Rational::ONE.over(k)?)
        }
        Expr::Pow(base, by) => match by {
            0 => {
                let (x, p, c) = linear_argument(base)?;
                if !x.is_zero() || (p.is_zero() && c.is_zero()) {
                    return None;
                }
                Some((Rational::ZERO, Rational::ZERO, Rational::ONE))
            }
            1 => linear_argument(base),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn rational_constant(expr: &Expr) -> Option<Rational> {
    if expr.has_special() {
        return None;
    }
    expr.constant()
}

pub(super) fn const_angle(expr: &Expr) -> Result<TrigAngle, StepError> {
    match expr {
        Expr::Angle(inner, AngleUnit::Degrees) => {
            let degrees = inner.constant().ok_or(StepError::UnsupportedTrig)?;
            let turns = degrees
                .over(Rational::from_int(180))
                .ok_or(StepError::Overflow)?;
            Ok(TrigAngle {
                turns,
                unit: AngleUnit::Degrees,
            })
        }
        Expr::Angle(inner, AngleUnit::Radians) => {
            let (x, p, c) = linear_argument(inner).ok_or(StepError::UnsupportedTrig)?;
            if !x.is_zero() || !c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok(TrigAngle {
                turns: p,
                unit: AngleUnit::Radians,
            })
        }
        _ => {
            let (x, p, c) = linear_argument(expr).ok_or(StepError::UnsupportedTrig)?;
            if !x.is_zero() || !c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok(TrigAngle {
                turns: p,
                unit: AngleUnit::Radians,
            })
        }
    }
}

pub(super) fn sin_value(turns: Rational) -> Result<Algebraic, StepError> {
    special_sin_cos(turns)
        .map(|(sin, _)| sin)
        .ok_or(StepError::UnsupportedTrig)
}

pub(super) fn cos_value(turns: Rational) -> Result<Algebraic, StepError> {
    special_sin_cos(turns)
        .map(|(_, cos)| cos)
        .ok_or(StepError::UnsupportedTrig)
}

pub(super) fn tan_value(turns: Rational) -> Result<Algebraic, StepError> {
    let (sin, cos) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    if cos.is_zero() {
        return Err(StepError::Undefined);
    }
    sin.div(cos).ok_or(StepError::Overflow)
}

pub(super) fn sec_value(turns: Rational) -> Result<Algebraic, StepError> {
    let cos = cos_value(turns)?;
    if cos.is_zero() {
        return Err(StepError::Undefined);
    }
    Algebraic::ONE.div(cos).ok_or(StepError::Overflow)
}

pub(super) fn csc_value(turns: Rational) -> Result<Algebraic, StepError> {
    let sin = sin_value(turns)?;
    if sin.is_zero() {
        return Err(StepError::Undefined);
    }
    Algebraic::ONE.div(sin).ok_or(StepError::Overflow)
}

pub(super) fn cot_value(turns: Rational) -> Result<Algebraic, StepError> {
    let (sin, cos) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    if sin.is_zero() {
        return Err(StepError::Undefined);
    }
    cos.div(sin).ok_or(StepError::Overflow)
}

/// Which inverse trigonometric function an atom or value belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InvKind {
    Asin,
    Acos,
    Atan,
}

/// The principal exact angle whose sine, cosine or tangent is `value`, when
/// that angle is one of the special angles this checker represents. The
/// candidates are the multiples of a twelfth of a turn inside the principal
/// range, compared exactly in `Q(√2, √3)`. Every other value, including an
/// out-of-domain one, is None: the caller stays grey rather than guessing.
pub(super) fn inverse_angle_value(kind: InvKind, value: Algebraic) -> Option<TrigAngle> {
    // Turns are counted in half-turns (`π` is 1), so twelfths below are
    // twelfths of `π`: the grid hits every multiple of `π/6` and `π/4`, and
    // `special_sin_cos` refuses the in-between steps.
    let range: &[i32] = match kind {
        InvKind::Asin => &[-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6],
        InvKind::Acos => &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
        InvKind::Atan => &[-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5],
    };
    for twelfths in range {
        let turns = Rational::new(i128::from(*twelfths), 12)?;
        let Some((sin, cos)) = special_sin_cos(turns) else {
            continue;
        };
        let hit = match kind {
            InvKind::Asin => sin == value,
            InvKind::Acos => cos == value,
            InvKind::Atan => !cos.is_zero() && sin.div(cos) == Some(value),
        };
        if hit {
            return Some(TrigAngle {
                turns,
                unit: AngleUnit::Radians,
            });
        }
    }
    None
}

/// Whether a derivative claim mixes a bare `x` or a variable square root
/// with trigonometric or inverse-trigonometric forms. Those claims belong
/// to the mixed calculus lane; a pure trigonometric claim, whose `x` occurs
/// only inside trigonometric arguments, stays in the existing trig lane, and
/// a plain rational claim stays in the rational lane.
pub(super) fn needs_mixed_calculus(expr: &Expr) -> bool {
    fn outside(expr: &Expr) -> bool {
        match expr {
            Expr::X | Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => true,
            Expr::Number(_) | Expr::Pi | Expr::E => false,
            Expr::Sqrt(arg) => arg.names_x() || outside(arg),
            Expr::Sin(arg)
            | Expr::Cos(arg)
            | Expr::Tan(arg)
            | Expr::Sec(arg)
            | Expr::Csc(arg)
            | Expr::Cot(arg)
            | Expr::Angle(arg, _) => inside(arg),
            Expr::Neg(arg) | Expr::Pow(arg, _) => outside(arg),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
            | Expr::Exp(a, b) => outside(a) || outside(b),
            Expr::Log { base, arg } => outside(base) || outside(arg),
        }
    }

    fn inside(expr: &Expr) -> bool {
        match expr {
            Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => true,
            Expr::Number(_) | Expr::Pi | Expr::E | Expr::X => false,
            Expr::Sqrt(arg) => arg.names_x() || inside(arg),
            Expr::Sin(arg)
            | Expr::Cos(arg)
            | Expr::Tan(arg)
            | Expr::Sec(arg)
            | Expr::Csc(arg)
            | Expr::Cot(arg)
            | Expr::Angle(arg, _) => inside(arg),
            Expr::Neg(arg) | Expr::Pow(arg, _) => inside(arg),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
            | Expr::Exp(a, b) => inside(a) || inside(b),
            Expr::Log { base, arg } => inside(base) || inside(arg),
        }
    }

    fn has_mixed_atom(expr: &Expr) -> bool {
        match expr {
            Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Asin(_)
            | Expr::Acos(_)
            | Expr::Atan(_) => true,
            Expr::Sqrt(arg) => arg.names_x() || has_mixed_atom(arg),
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
            Expr::Neg(arg) | Expr::Pow(arg, _) | Expr::Angle(arg, _) => has_mixed_atom(arg),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b)
            | Expr::Exp(a, b) => has_mixed_atom(a) || has_mixed_atom(b),
            Expr::Log { base, arg } => has_mixed_atom(base) || has_mixed_atom(arg),
        }
    }

    outside(expr) && has_mixed_atom(expr)
}

/// The exact value of a constant expression, including trig values at special
/// angles. `pi` is only accepted inside a trig angle; a bare `pi` has no place
/// in an exact rational value.
pub(super) fn eval_constant(expr: &Expr) -> Result<Algebraic, StepError> {
    match expr {
        Expr::Number(value) => Ok(Algebraic::from_rat(*value)),
        Expr::Neg(inner) => eval_constant(inner)?.neg().ok_or(StepError::Overflow),
        Expr::Add(a, b) => eval_constant(a)?
            .add(eval_constant(b)?)
            .ok_or(StepError::Overflow),
        Expr::Sub(a, b) => eval_constant(a)?
            .sub(eval_constant(b)?)
            .ok_or(StepError::Overflow),
        Expr::Mul(a, b) => eval_constant(a)?
            .mul(eval_constant(b)?)
            .ok_or(StepError::Overflow),
        Expr::Div(a, b) => {
            let denominator = eval_constant(b)?;
            if denominator.is_zero() {
                return Err(StepError::Undefined);
            }
            eval_constant(a)?
                .div(denominator)
                .ok_or(StepError::Overflow)
        }
        Expr::Pow(base, by) => {
            let value = eval_constant(base)?;
            if *by == 0 && value.is_zero() {
                return Err(StepError::Undefined);
            }
            value.pow(*by).ok_or(StepError::Overflow)
        }
        Expr::Sqrt(inner) => {
            let value = eval_constant(inner)?;
            let rational = value.rational().ok_or(StepError::UnsupportedTrig)?;
            Algebraic::sqrt_rational(rational).ok_or(StepError::UnsupportedTrig)
        }
        Expr::Sin(arg) => sin_value(const_angle(arg)?.turns),
        Expr::Cos(arg) => cos_value(const_angle(arg)?.turns),
        Expr::Tan(arg) => tan_value(const_angle(arg)?.turns),
        Expr::Sec(arg) => sec_value(const_angle(arg)?.turns),
        Expr::Csc(arg) => csc_value(const_angle(arg)?.turns),
        Expr::Cot(arg) => cot_value(const_angle(arg)?.turns),
        Expr::Asin(_) | Expr::Acos(_) | Expr::Atan(_) => Err(StepError::UnsupportedTrig),
        Expr::X | Expr::Exp(_, _) | Expr::Log { .. } | Expr::Pi | Expr::E | Expr::Angle(_, _) => {
            Err(StepError::UnsupportedTrig)
        }
    }
}

#[cfg(test)]
mod sign_tests {
    use super::*;
    use std::cmp::Ordering;

    fn alg(c0: i128, c1: i128, c2: i128, c3: i128) -> Algebraic {
        Algebraic {
            c: [
                Rational::from_int(c0),
                Rational::from_int(c1),
                Rational::from_int(c2),
                Rational::from_int(c3),
            ],
        }
    }

    #[test]
    fn algebraic_exact_sign_in_q_sqrt2_sqrt3() {
        assert_eq!(alg(0, 0, 0, 0).sign(), Some(Ordering::Equal));
        assert_eq!(alg(5, 0, -2, 0).sign(), Some(Ordering::Greater)); // 5 - 2*sqrt(3) > 0
        assert_eq!(alg(0, -1, 1, 0).sign(), Some(Ordering::Greater)); // sqrt(3) - sqrt(2) > 0
        assert_eq!(alg(0, 1, -1, 0).sign(), Some(Ordering::Less)); // sqrt(2) - sqrt(3) < 0
        assert_eq!(alg(1, 1, 1, -1).sign(), Some(Ordering::Greater)); // 1 + sqrt(2) + sqrt(3) - sqrt(6) > 0
        assert_eq!(alg(-1, -1, -1, 1).sign(), Some(Ordering::Less));
        assert_eq!(alg(3, -2, 0, 0).sign(), Some(Ordering::Greater)); // 3 - 2*sqrt(2) > 0
        assert_eq!(alg(0, -2, 0, 1).sign(), Some(Ordering::Less)); // sqrt(6) - 2*sqrt(2) < 0
    }
}
