//! Exact one-variable expressions: rational numbers, canonical polynomials,
//! and step checking. No value is ever a float, and unsupported input is a
//! refusal rather than a guess.

use std::cmp::Ordering;

/// An exact fraction, kept reduced with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    n: i128,
    d: i128,
}

impl Rational {
    pub const ZERO: Rational = Rational { n: 0, d: 1 };
    pub const ONE: Rational = Rational { n: 1, d: 1 };

    /// A reduced fraction. None for a zero denominator or an overflowing value.
    pub fn new(n: i128, d: i128) -> Option<Self> {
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
        Some(Rational { n: self.n.checked_neg()?, d: self.d })
    }

    pub fn plus(self, o: Self) -> Option<Self> {
        Rational::new(self.n.checked_mul(o.d)?.checked_add(o.n.checked_mul(self.d)?)?, self.d.checked_mul(o.d)?)
    }

    pub fn minus(self, o: Self) -> Option<Self> {
        self.plus(o.negated()?)
    }

    pub fn times(self, o: Self) -> Option<Self> {
        Rational::new(self.n.checked_mul(o.n)?, self.d.checked_mul(o.d)?)
    }

    pub fn over(self, o: Self) -> Option<Self> {
        if o.is_zero() {
            return None;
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
        if by < 0 { Rational::ONE.over(out) } else { Some(out) }
    }

    /// The exact square root, or None when it is irrational or negative.
    fn exact_sqrt(self) -> Option<Self> {
        self.exact_root(2)
    }

    /// The exact `k`th root, or None when it is irrational or negative under
    /// an even root. Binary search, never a float.
    fn exact_root(self, k: u32) -> Option<Self> {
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
fn integer_root(n: u128, k: u32) -> Option<u128> {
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

fn pow_u128(base: u128, mut by: u32) -> Option<u128> {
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
fn gcd(a: i128, b: i128) -> Option<i128> {
    let (mut x, mut y) = (a.unsigned_abs(), b.unsigned_abs());
    while y != 0 {
        (x, y) = (y, x % y);
    }
    i128::try_from(x).ok()
}

/// Least common multiple, always nonnegative. None on overflow.
fn lcm(a: i128, b: i128) -> Option<i128> {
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
    Log { base: Box<Expr>, arg: Box<Expr> },
    Sin(Box<Expr>),
    Cos(Box<Expr>),
    Tan(Box<Expr>),
    Sec(Box<Expr>),
    Csc(Box<Expr>),
    Cot(Box<Expr>),
    /// The constant pi. It is exact only inside a supported trig angle.
    Pi,
    /// A trig argument with an explicit unit, as in `30°` or `30 deg`.
    Angle(Box<Expr>, AngleUnit),
}

impl Expr {
    /// The exact value, when there is no variable. None on overflow or
    /// division by zero; this is evaluation, not solving. Trig values are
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
            Expr::Pow(a, by) => a.constant()?.pow(*by),
            Expr::Exp(a, b) => rational_power(a.constant()?, b.constant()?),
            Expr::Sqrt(a) => a.constant()?.exact_sqrt(),
            Expr::Log { base, arg } => exact_log(base.constant()?, arg.constant()?),
            Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Pi
            | Expr::Angle(_, _) => None,
        }
    }

    fn contains_sqrt(&self) -> bool {
        match self {
            Expr::Sqrt(_) => true,
            Expr::Number(_) | Expr::X | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Angle(a, _) => a.contains_sqrt(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_sqrt() || b.contains_sqrt(),
            Expr::Log { base, arg } => base.contains_sqrt() || arg.contains_sqrt(),
        }
    }

    fn contains_written_exponent(&self) -> bool {
        match self {
            Expr::Exp(_, _) => true,
            Expr::Number(_) | Expr::X | Expr::Sqrt(_) | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Angle(a, _) => a.contains_written_exponent(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b) => {
                a.contains_written_exponent() || b.contains_written_exponent()
            }
            Expr::Log { base, arg } => {
                base.contains_written_exponent() || arg.contains_written_exponent()
            }
        }
    }

    fn contains_log(&self) -> bool {
        match self {
            Expr::Log { .. } => true,
            Expr::Number(_) | Expr::X | Expr::Sqrt(_) | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Angle(a, _) => a.contains_log(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_log() || b.contains_log(),
        }
    }

    fn contains_trig(&self) -> bool {
        match self {
            Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_) => true,
            Expr::Number(_) | Expr::X | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sqrt(a)
            | Expr::Angle(a, _) => a.contains_trig(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.contains_trig() || b.contains_trig(),
            Expr::Log { base, arg } => base.contains_trig() || arg.contains_trig(),
        }
    }

    fn has_pi(&self) -> bool {
        match self {
            Expr::Pi => true,
            Expr::Number(_) | Expr::X => false,
            Expr::Neg(a)
            | Expr::Pow(a, _)
            | Expr::Sqrt(a)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
            | Expr::Angle(a, _) => a.has_pi(),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Exp(a, b) => a.has_pi() || b.has_pi(),
            Expr::Log { base, arg } => base.has_pi() || arg.has_pi(),
        }
    }

    pub(crate) fn has_special(&self) -> bool {
        self.contains_sqrt()
            || self.contains_log()
            || self.contains_written_exponent()
            || self.contains_trig()
            || self.has_pi()
    }

    /// Whether the expression names the variable `x` at all.
    fn names_x(&self) -> bool {
        match self {
            Expr::X => true,
            Expr::Number(_) | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Sqrt(a)
            | Expr::Pow(a, _)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Tan(a)
            | Expr::Sec(a)
            | Expr::Csc(a)
            | Expr::Cot(a)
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
            Expr::Number(_) | Expr::X | Expr::Pi => false,
            Expr::Neg(a)
            | Expr::Sqrt(a)
            | Expr::Sin(a)
            | Expr::Cos(a)
            | Expr::Angle(a, _) => a.has_hidden_domain(),
            Expr::Tan(_) | Expr::Sec(_) | Expr::Csc(_) | Expr::Cot(_) => true,
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Exp(a, b) => a.has_hidden_domain() || b.has_hidden_domain(),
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
    c: [Rational; 4],
}

impl Algebraic {
    const ZERO: Self = Self { c: [Rational::ZERO; 4] };
    const ONE: Self = Self { c: [Rational::ONE, Rational::ZERO, Rational::ZERO, Rational::ZERO] };

    fn from_rat(value: Rational) -> Self {
        Self { c: [value, Rational::ZERO, Rational::ZERO, Rational::ZERO] }
    }

    fn rational(self) -> Option<Rational> {
        (self.c[1..].iter().all(|value| value.is_zero())).then_some(self.c[0])
    }

    fn is_zero(self) -> bool {
        self.c.iter().all(|value| value.is_zero())
    }

    fn add(self, o: Self) -> Option<Self> {
        let mut c = [Rational::ZERO; 4];
        for (i, slot) in c.iter_mut().enumerate() {
            *slot = self.c[i].plus(o.c[i])?;
        }
        Some(Self { c })
    }

    fn sub(self, o: Self) -> Option<Self> {
        self.add(o.neg()?)
    }

    fn neg(self) -> Option<Self> {
        let mut c = [Rational::ZERO; 4];
        for (i, slot) in c.iter_mut().enumerate() {
            *slot = self.c[i].negated()?;
        }
        Some(Self { c })
    }

    fn mul(self, o: Self) -> Option<Self> {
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
        Some(Self { c: [c0, c1, c2, c3] })
    }

    fn inverse(self) -> Option<Self> {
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
        let q = two
            .times(u0.times(u1)?)?
            .minus(six.times(v0.times(v1)?)?)?;
        // Norm from Q(√2): p² - 2q², a rational.
        let den = p.times(p)?.minus(two.times(q.times(q)?)?)?;
        if den.is_zero() {
            return None;
        }
        let inv = Rational::ONE.over(den)?;
        let c0 = u0.times(p)?.minus(two.times(u1.times(q)?)?)?.times(inv)?;
        let c1 = u1.times(p)?.minus(u0.times(q)?)?.times(inv)?;
        let c2 = v1
            .times(two.times(q)?)?
            .minus(v0.times(p)?)?
            .times(inv)?;
        let c3 = v0
            .times(q)?
            .minus(v1.times(p)?)?
            .times(inv)?;
        Some(Self { c: [c0, c1, c2, c3] })
    }

    fn div(self, o: Self) -> Option<Self> {
        self.mul(o.inverse()?)
    }

    fn pow(self, by: i32) -> Option<Self> {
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
    fn sqrt_rational(value: Rational) -> Option<Self> {
        let n = value.numer();
        if n < 0 || value.denom() <= 0 {
            return None;
        }
        let m = u128::try_from(n).ok()?.checked_mul(u128::try_from(value.denom()).ok()?)?;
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
        if out.is_empty() { "0".into() } else { out }
    }
}

fn rational_text(value: Rational) -> String {
    if value.denom() == 1 {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

fn radical_term(value: Rational, radical: &str) -> String {
    if radical.is_empty() {
        return rational_text(value);
    }
    let negative = value.numer() < 0;
    let value = if negative { value.negated().unwrap() } else { value };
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
    if negative { format!("-{body}") } else { body }
}

/// One exact angle written as a number of half-turns of pi, plus the unit the
/// writer used. `turns` is radians divided by pi.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrigAngle {
    turns: Rational,
    unit: AngleUnit,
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
                let degrees = self.turns.times(Rational::from_int(180)).unwrap_or(self.turns);
                format!("{}°", rational_text(degrees))
            }
            AngleUnit::Radians => {
                let negative = self.turns.numer() < 0;
                let value = if negative { self.turns.negated().unwrap() } else { self.turns };
                let (n, d) = (value.numer(), value.denom());
                let body = if d == 1 {
                    if n == 1 { "π".to_string() } else { format!("{n}π") }
                } else if n == 1 {
                    format!("π/{d}")
                } else {
                    format!("{n}π/{d}")
                };
                if negative { format!("-{body}") } else { body }
            }
        }
    }
}

/// The exact rational tangent of a special angle, or None when the cosine is
/// zero and the written function is undefined.
fn special_sin_cos(turns: Rational) -> Option<(Algebraic, Algebraic)> {
    let full_turn = Rational::from_int(2);
    let whole = turns.numer().div_euclid(turns.denom() * 2);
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
                Algebraic::from_rat(Rational::new(1, 2)?).mul(Algebraic::sqrt_rational(Rational::from_int(3))?)?,
            )
        } else if reference == Rational::from_int(45) {
            let s = Algebraic::sqrt_rational(Rational::new(1, 2)?)?;
            (s, s)
        } else if reference == Rational::from_int(60) {
            (
                Algebraic::from_rat(Rational::new(1, 2)?).mul(Algebraic::sqrt_rational(Rational::from_int(3))?)?,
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
fn rational_power(base: Rational, exponent: Rational) -> Option<Rational> {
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
fn rational_log(base: Rational, value: Rational) -> Option<Rational> {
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
fn exact_log(base: Rational, arg: Rational) -> Option<Rational> {
    if base.numer() <= 0 || base == Rational::ONE || arg.numer() <= 0 {
        return None;
    }
    rational_log(base, arg)
}

fn scale_linear(
    (x, p, c): (Rational, Rational, Rational),
    k: Rational,
) -> Option<(Rational, Rational, Rational)> {
    Some((x.times(k)?, p.times(k)?, c.times(k)?))
}

/// Reads `a*x + p*pi + c` with exact rational coefficients. Every other shape
/// is refused; that is what keeps the trig lane bounded.
fn linear_argument(expr: &Expr) -> Option<(Rational, Rational, Rational)> {
    match expr {
        Expr::Number(value) => Some((Rational::ZERO, Rational::ZERO, *value)),
        Expr::X => Some((Rational::ONE, Rational::ZERO, Rational::ZERO)),
        Expr::Pi => Some((Rational::ZERO, Rational::ONE, Rational::ZERO)),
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
            0 => Some((Rational::ZERO, Rational::ZERO, Rational::ONE)),
            1 => linear_argument(base),
            _ => None,
        },
        _ => None,
    }
}

fn rational_constant(expr: &Expr) -> Option<Rational> {
    if expr.has_special() {
        return None;
    }
    expr.constant()
}

fn const_angle(expr: &Expr) -> Result<TrigAngle, StepError> {
    match expr {
        Expr::Angle(inner, AngleUnit::Degrees) => {
            let degrees = inner.constant().ok_or(StepError::UnsupportedTrig)?;
            let turns = degrees.over(Rational::from_int(180)).ok_or(StepError::Overflow)?;
            Ok(TrigAngle { turns, unit: AngleUnit::Degrees })
        }
        Expr::Angle(inner, AngleUnit::Radians) => {
            let (x, p, c) = linear_argument(inner).ok_or(StepError::UnsupportedTrig)?;
            if !x.is_zero() || !c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok(TrigAngle { turns: p, unit: AngleUnit::Radians })
        }
        _ => {
            let (x, p, c) = linear_argument(expr).ok_or(StepError::UnsupportedTrig)?;
            if !x.is_zero() || !c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok(TrigAngle { turns: p, unit: AngleUnit::Radians })
        }
    }
}

fn sin_value(turns: Rational) -> Result<Algebraic, StepError> {
    special_sin_cos(turns)
        .map(|(sin, _)| sin)
        .ok_or(StepError::UnsupportedTrig)
}

fn cos_value(turns: Rational) -> Result<Algebraic, StepError> {
    special_sin_cos(turns)
        .map(|(_, cos)| cos)
        .ok_or(StepError::UnsupportedTrig)
}

fn tan_value(turns: Rational) -> Result<Algebraic, StepError> {
    let (sin, cos) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    if cos.is_zero() {
        return Err(StepError::Undefined);
    }
    sin.div(cos).ok_or(StepError::Overflow)
}

fn sec_value(turns: Rational) -> Result<Algebraic, StepError> {
    let cos = cos_value(turns)?;
    if cos.is_zero() {
        return Err(StepError::Undefined);
    }
    Algebraic::ONE.div(cos).ok_or(StepError::Overflow)
}

fn csc_value(turns: Rational) -> Result<Algebraic, StepError> {
    let sin = sin_value(turns)?;
    if sin.is_zero() {
        return Err(StepError::Undefined);
    }
    Algebraic::ONE.div(sin).ok_or(StepError::Overflow)
}

fn cot_value(turns: Rational) -> Result<Algebraic, StepError> {
    let (sin, cos) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    if sin.is_zero() {
        return Err(StepError::Undefined);
    }
    cos.div(sin).ok_or(StepError::Overflow)
}

/// The exact value of a constant expression, including trig values at special
/// angles. `pi` is only accepted inside a trig angle; a bare `pi` has no place
/// in an exact rational value.
fn eval_constant(expr: &Expr) -> Result<Algebraic, StepError> {
    match expr {
        Expr::Number(value) => Ok(Algebraic::from_rat(*value)),
        Expr::Neg(inner) => eval_constant(inner)?.neg().ok_or(StepError::Overflow),
        Expr::Add(a, b) => eval_constant(a)?.add(eval_constant(b)?).ok_or(StepError::Overflow),
        Expr::Sub(a, b) => eval_constant(a)?.sub(eval_constant(b)?).ok_or(StepError::Overflow),
        Expr::Mul(a, b) => eval_constant(a)?.mul(eval_constant(b)?).ok_or(StepError::Overflow),
        Expr::Div(a, b) => {
            let denominator = eval_constant(b)?;
            if denominator.is_zero() {
                return Err(StepError::Undefined);
            }
            eval_constant(a)?.div(denominator).ok_or(StepError::Overflow)
        }
        Expr::Pow(base, by) => eval_constant(base)?.pow(*by).ok_or(StepError::Overflow),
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
        Expr::X
        | Expr::Exp(_, _)
        | Expr::Log { .. }
        | Expr::Pi
        | Expr::Angle(_, _) => Err(StepError::UnsupportedTrig),
    }
}

fn has_trig_word(text: &str) -> bool {
    ["sin", "cos", "tan", "sec", "csc", "cot"].iter().any(|name| {
        text.match_indices(name).any(|(at, _)| {
            let before = text[..at].chars().next_back();
            let after = text[at + name.len()..].chars().next();
            !before.is_some_and(char::is_alphabetic) && !after.is_some_and(char::is_alphabetic)
        })
    })
}

/// Whether a line belongs to the self-contained trig lane. Malformed trig
/// lines still count when they have an equality; they must be refused by this
/// lane rather than fall through to algebra.
pub fn is_trig_claim(input: &str) -> bool {
    !is_limit(input)
        && !is_derivative(input)
        && has_trig_word(input)
        && split_exact_equality(input).is_some()
}

/// Counts top-level additive terms that contain trig. This distinguishes a
/// single quotient such as `sin(x)/cos(x)` from a sum such as
/// `sin(x)^2 + cos(x)^2`, so a trig equation is not mistaken for an identity.
fn trig_top_terms(expr: &Expr) -> usize {
    match expr {
        Expr::Add(a, b) | Expr::Sub(a, b) => trig_top_terms(a) + trig_top_terms(b),
        Expr::Neg(inner) => trig_top_terms(inner),
        _ if expr.contains_trig() => 1,
        _ => 0,
    }
}

const MAX_TRIG_TERMS: usize = 48;

fn trim(mut values: Vec<Algebraic>) -> Vec<Algebraic> {
    while values.last().is_some_and(|value| value.is_zero()) {
        values.pop();
    }
    values
}

fn poly_add(a: &[Algebraic], b: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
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

fn poly_sub(a: &[Algebraic], b: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let left = a.get(i).copied().unwrap_or(Algebraic::ZERO);
        let right = b.get(i).copied().unwrap_or(Algebraic::ZERO);
        out.push(left.sub(right).ok_or(StepError::Overflow)?);
    }
    Ok(trim(out))
}

fn poly_mul(a: &[Algebraic], b: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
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

fn poly_eval(poly: &[Algebraic], at: Algebraic) -> Result<Algebraic, StepError> {
    let mut out = Algebraic::ZERO;
    for coefficient in poly.iter().rev() {
        out = out.mul(at).ok_or(StepError::Overflow)?;
        out = out.add(*coefficient).ok_or(StepError::Overflow)?;
    }
    Ok(out)
}

fn poly_derivative(poly: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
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

fn poly_times_s(poly: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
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

fn poly_times_one_minus_s2(poly: &[Algebraic]) -> Result<Vec<Algebraic>, StepError> {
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
struct TrigPoly {
    a: Vec<Algebraic>,
    b: Vec<Algebraic>,
}

impl TrigPoly {
    fn zero() -> Self {
        Self { a: Vec::new(), b: Vec::new() }
    }

    fn one() -> Self {
        Self { a: vec![Algebraic::ONE], b: Vec::new() }
    }

    fn constant(value: Algebraic) -> Self {
        Self { a: trim(vec![value]), b: Vec::new() }
    }

    fn s() -> Self {
        Self { a: vec![Algebraic::ZERO, Algebraic::ONE], b: Vec::new() }
    }

    fn c() -> Self {
        Self { a: Vec::new(), b: vec![Algebraic::ONE] }
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self { a: poly_add(&self.a, &o.a)?, b: poly_add(&self.b, &o.b)? })
    }

    fn sub(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self { a: poly_sub(&self.a, &o.a)?, b: poly_sub(&self.b, &o.b)? })
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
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

    fn pow(&self, by: u32) -> Result<Self, StepError> {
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

    fn neg(&self) -> Result<Self, StepError> {
        let neg = |values: &[Algebraic]| {
            values
                .iter()
                .map(|value| value.neg().ok_or(StepError::Overflow))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(Self { a: trim(neg(&self.a)?), b: trim(neg(&self.b)?) })
    }

    /// The exact derivative with respect to `x`, keeping the canonical
    /// `A(sin x) + cos x B(sin x)` form. No float or sample is involved.
    fn derivative(&self) -> Result<Self, StepError> {
        let a_prime = poly_derivative(&self.a)?;
        let b_prime = poly_derivative(&self.b)?;
        let b_shift = poly_times_one_minus_s2(&b_prime)?;
        let s_b = poly_times_s(&self.b)?;
        Ok(Self { a: poly_sub(&b_shift, &s_b)?, b: a_prime })
    }

    fn is_zero(&self) -> bool {
        self.a.is_empty() && self.b.is_empty()
    }

    fn is_constant(&self) -> bool {
        self.b.is_empty() && self.a.len() <= 1
    }

    fn proportional(&self, o: &Self) -> Result<bool, StepError> {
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
        let Some((in_a, at)) = first else { return Ok(o.is_zero()) };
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

    fn evaluate(&self, angle: TrigAngle) -> Result<Algebraic, StepError> {
        let sin = sin_value(angle.turns)?;
        let cos = cos_value(angle.turns)?;
        let a = poly_eval(&self.a, sin)?;
        let b = poly_eval(&self.b, sin)?;
        a.add(cos.mul(b).ok_or(StepError::Overflow)?).ok_or(StepError::Overflow)
    }
}

/// A rational function of `sin(x)` and `cos(x)`. Its denominator carries the
/// written domain, so cancelling a factor never silently widens it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RationalTrig {
    numerator: TrigPoly,
    denominator: TrigPoly,
}

impl RationalTrig {
    fn one() -> Self {
        Self { numerator: TrigPoly::one(), denominator: TrigPoly::one() }
    }

    fn constant(value: Algebraic) -> Self {
        Self { numerator: TrigPoly::constant(value), denominator: TrigPoly::one() }
    }

    fn from_poly(poly: TrigPoly) -> Self {
        Self { numerator: poly, denominator: TrigPoly::one() }
    }

    fn add(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self
                .numerator
                .mul(&o.denominator)?
                .add(&o.numerator.mul(&self.denominator)?)?,
            denominator: self.denominator.mul(&o.denominator)?,
        })
    }

    fn sub(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self
                .numerator
                .mul(&o.denominator)?
                .sub(&o.numerator.mul(&self.denominator)?)?,
            denominator: self.denominator.mul(&o.denominator)?,
        })
    }

    fn mul(&self, o: &Self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self.numerator.mul(&o.numerator)?,
            denominator: self.denominator.mul(&o.denominator)?,
        })
    }

    fn div(&self, o: &Self) -> Result<Self, StepError> {
        if o.numerator.is_zero() {
            return Err(StepError::Undefined);
        }
        Ok(Self {
            numerator: self.numerator.mul(&o.denominator)?,
            denominator: self.denominator.mul(&o.numerator)?,
        })
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(Self { numerator: self.numerator.neg()?, denominator: self.denominator.clone() })
    }

    /// The exact quotient-rule derivative. The denominator is squared, so the
    /// original written exclusions stay in the derivative's denominator.
    fn derivative(&self) -> Result<Self, StepError> {
        let numerator = self.numerator.derivative()?;
        let denominator = self.denominator.derivative()?;
        Ok(Self {
            numerator: numerator
                .mul(&self.denominator)?
                .sub(&self.numerator.mul(&denominator)?)?,
            denominator: self.denominator.mul(&self.denominator)?,
        })
    }

    fn pow(&self, by: i32) -> Result<Self, StepError> {
        let n = by.unsigned_abs();
        if n > 16 {
            return Err(StepError::UnsupportedTrig);
        }
        if by == 0 {
            let denominator = self.numerator.mul(&self.denominator)?;
            if denominator.is_zero() {
                return Err(StepError::Undefined);
            }
            return Ok(Self { numerator: TrigPoly::one(), denominator });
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
        Ok(Self {
            numerator: self.denominator.pow(n)?,
            denominator: self.numerator.pow(n)?.mul(&self.denominator)?,
        })
    }

    fn value_at(&self, angle: TrigAngle) -> Result<Option<Algebraic>, StepError> {
        let denominator = self.denominator.evaluate(angle)?;
        if denominator.is_zero() {
            return Ok(None);
        }
        let numerator = self.numerator.evaluate(angle)?;
        Ok(Some(numerator.div(denominator).ok_or(StepError::Overflow)?))
    }

    fn has_exclusions(&self) -> bool {
        !self.denominator.is_constant()
    }
}

fn trig_argument(arg: &Expr) -> Result<(i32, Rational), StepError> {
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

fn sin_cos_m(multiple: i32, offset: Rational) -> Result<(TrigPoly, TrigPoly), StepError> {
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

fn trig_sin(arg: &Expr) -> Result<TrigPoly, StepError> {
    let (multiple, offset) = trig_argument(arg)?;
    Ok(sin_cos_m(multiple, offset)?.0)
}

fn trig_cos(arg: &Expr) -> Result<TrigPoly, StepError> {
    let (multiple, offset) = trig_argument(arg)?;
    Ok(sin_cos_m(multiple, offset)?.1)
}

fn trig_rational(expr: &Expr) -> Result<RationalTrig, StepError> {
    match expr {
        Expr::Number(value) => Ok(RationalTrig::constant(Algebraic::from_rat(*value))),
        Expr::X | Expr::Pi | Expr::Angle(_, _) | Expr::Exp(_, _) | Expr::Log { .. } => {
            Err(StepError::UnsupportedTrig)
        }
        Expr::Neg(inner) => Ok(RationalTrig {
            numerator: TrigPoly::zero().sub(&trig_rational(inner)?.numerator)?,
            denominator: trig_rational(inner)?.denominator,
        }),
        Expr::Add(a, b) => trig_rational(a)?.add(&trig_rational(b)?),
        Expr::Sub(a, b) => trig_rational(a)?.sub(&trig_rational(b)?),
        Expr::Mul(a, b) => trig_rational(a)?.mul(&trig_rational(b)?),
        Expr::Div(a, b) => trig_rational(a)?.div(&trig_rational(b)?),
        Expr::Pow(base, by) => trig_rational(base)?.pow(*by),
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
enum TrigFactor {
    Sin(i32, Rational),
    Cos(i32, Rational),
    Poly(TrigPoly),
}

impl TrigFactor {
    fn poly(&self) -> Result<TrigPoly, StepError> {
        match self {
            TrigFactor::Sin(multiple, offset) => Ok(sin_cos_m(*multiple, *offset)?.0),
            TrigFactor::Cos(multiple, offset) => Ok(sin_cos_m(*multiple, *offset)?.1),
            TrigFactor::Poly(poly) => Ok(poly.clone()),
        }
    }

    fn is_constant(&self) -> bool {
        matches!(self, TrigFactor::Poly(poly) if poly.is_constant())
    }

    /// Whether every zero of `other` is also a zero of this factor. Proportional
    /// trig polynomials have the same zero set; equal function factors are an
    /// exact shortcut. This is a proof, not a sampled check.
    fn covers(&self, other: &Self) -> Result<bool, StepError> {
        if self == other {
            return Ok(true);
        }
        self.poly()?.proportional(&other.poly()?)
    }
}

fn merge_factors(mut left: Vec<TrigFactor>, right: Vec<TrigFactor>) -> Vec<TrigFactor> {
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
struct TrigForm {
    value: RationalTrig,
    poles: Vec<TrigFactor>,
    zeros: Vec<TrigFactor>,
}

fn trig_form(expr: &Expr) -> Result<TrigForm, StepError> {
    match expr {
        Expr::Number(_) | Expr::Sqrt(_) => Ok(TrigForm {
            value: trig_rational(expr)?,
            poles: Vec::new(),
            zeros: Vec::new(),
        }),
        Expr::X | Expr::Pi | Expr::Angle(_, _) | Expr::Exp(_, _) | Expr::Log { .. } => {
            Err(StepError::UnsupportedTrig)
        }
        Expr::Neg(inner) => {
            let form = trig_form(inner)?;
            Ok(TrigForm { value: form.value.neg()?, poles: form.poles, zeros: form.zeros })
        }
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let left = trig_form(a)?;
            let right = trig_form(b)?;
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
            Ok(TrigForm { value, poles: merge_factors(left.poles, right.poles), zeros })
        }
        Expr::Mul(a, b) => {
            let left = trig_form(a)?;
            let right = trig_form(b)?;
            Ok(TrigForm {
                value: left.value.mul(&right.value)?,
                poles: merge_factors(left.poles, right.poles),
                zeros: merge_factors(left.zeros, right.zeros),
            })
        }
        Expr::Div(a, b) => {
            let left = trig_form(a)?;
            let right = trig_form(b)?;
            let value = left.value.div(&right.value)?;
            Ok(TrigForm {
                value,
                poles: merge_factors(
                    merge_factors(left.poles, right.poles),
                    right.zeros,
                ),
                // A quotient's zeros are a subset of its numerator's zeros.
                // Keeping the numerator factors is a conservative overestimate.
                zeros: left.zeros,
            })
        }
        Expr::Pow(base, by) => {
            let form = trig_form(base)?;
            let value = form.value.pow(*by)?;
            let base_zeros = form.zeros;
            let poles = if *by <= 0 {
                merge_factors(form.poles, base_zeros.clone())
            } else {
                form.poles
            };
            let zeros = if *by > 0 { base_zeros } else { Vec::new() };
            Ok(TrigForm { value, poles, zeros })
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

fn poles_covered(claimed: &[TrigFactor], original: &[TrigFactor]) -> Result<bool, StepError> {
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

fn derivative_trig_error(error: StepError) -> StepError {
    match error {
        StepError::UnsupportedTrig | StepError::TrigEquation => StepError::UnsupportedDerivative,
        other => other,
    }
}

/// Check a derivative claim whose body or written side uses trigonometric
/// functions. The derivative is symbolic and exact; a wrong claim needs an
/// exact special-angle witness, and a claim that is only narrower on its
/// written domain stays grey rather than borrowing an angle it cannot prove.
fn trig_derivative_claim(expression: &Expr, written: &Expr) -> Result<DerivativeCheck, StepError> {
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
                return Ok(DerivativeCheck::Wrong {
                    evidence: DerivativeEvidence::TrigDomain { at: angle },
                });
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

fn trig_witness_angles() -> Vec<TrigAngle> {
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
        Some(TrigAngle { turns: Rational::new(n, d)?, unit: AngleUnit::Radians })
    })
    .collect()
}

fn trig_parse_error(error: ParseError) -> StepError {
    match error {
        ParseError::Empty | ParseError::UnexpectedEnd | ParseError::Unexpected(_) => {
            StepError::TrigForm
        }
        _ => StepError::UnsupportedTrig,
    }
}

fn has_decimal(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    chars
        .windows(3)
        .any(|w| w[0].is_ascii_digit() && w[1] == '.' && w[2].is_ascii_digit())
}

/// Checks one trig value or identity claim. A variable equality is treated as
/// an identity claim only when both sides carry trig structure, or one side is
/// a constant and the other has at least two trig terms. That leaves a single
/// trig term equal to a constant in the grey equation lane instead of calling
/// an equation false. Every red verdict carries an exact special angle or
/// exact algebraic value; anything else is refused.
pub fn trig_claim(input: &str) -> Result<TrigCheck, StepError> {
    let (left_text, right_text) = split_exact_equality(input).ok_or(StepError::TrigForm)?;
    let left = parse(left_text).map_err(trig_parse_error)?;
    let right = parse(right_text).map_err(trig_parse_error)?;
    if !left.contains_trig() && !right.contains_trig() {
        return Err(StepError::UnsupportedTrig);
    }
    if !left.names_x() && !right.names_x() {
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
    let same_domain = left.denominator.proportional(&right.denominator)?;
    let both_sides = left_terms > 0 && right_terms > 0;
    let one_sum = (left_terms >= 2 && right_terms == 0)
        || (left_terms == 0 && right_terms >= 2);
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
    let mut domain_witness = None;
    for angle in trig_witness_angles() {
        let left_value = left.value_at(angle)?;
        let right_value = right.value_at(angle)?;
        match (left_value, right_value) {
            (Some(a), Some(b)) if a != b => {
                return Ok(TrigCheck::Wrong {
                    evidence: TrigEvidence::Identity { at: angle, left: a, right: b },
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
        return Ok(TrigCheck::Wrong {
            evidence: TrigEvidence::Domain { at, left, right },
        });
    }
    if same {
        Err(StepError::UnprovenTrigDomain)
    } else {
        Err(StepError::UnprovenTrig)
    }
}

/// A one-variable polynomial in canonical form: coefficients from the constant
/// term up, with trailing zero terms removed. Zero is the empty vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Polynomial {
    coeffs: Vec<Rational>,
}

/// Why an expression could not be put into polynomial form. Every case is a
/// refusal, never a guess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CanonError {
    DivisorHasVariable,
    ZeroDivisor,
    NegativePower,
    PowerTooLarge,
    DegreeTooLarge,
    Overflow,
    /// More distinct written denominator factors than the limit allows.
    DomainTooLarge,
    /// A polynomial division left a remainder; this is an internal invariant.
    NotDivisible,
    /// A Sturm chain ended early; the polynomial was not squarefree.
    NotSquarefree,
    /// The rational-root search space is too large to enumerate.
    RootSearchLimit,
    /// The expression contains a root, logarithm, or written exponent.
    NotPolynomial,
}

const MAX_DEGREE: usize = 16;
const MAX_POWER: u32 = 64;

impl Polynomial {
    pub fn from_expr(e: &Expr) -> Result<Self, CanonError> {
        match e {
            Expr::Number(v) => Ok(Self::constant(*v)),
            Expr::X => Ok(Polynomial { coeffs: vec![Rational::ZERO, Rational::ONE] }),
            Expr::Neg(v) => Self::from_expr(v)?.neg(),
            Expr::Add(a, b) => Self::from_expr(a)?.add(&Self::from_expr(b)?),
            Expr::Sub(a, b) => Self::from_expr(a)?.sub(&Self::from_expr(b)?),
            Expr::Mul(a, b) => Self::from_expr(a)?.mul(&Self::from_expr(b)?),
            Expr::Div(a, b) => {
                let den = Self::from_expr(b)?;
                if den.is_zero() {
                    return Err(CanonError::ZeroDivisor);
                }
                if den.degree().unwrap_or(0) > 0 {
                    return Err(CanonError::DivisorHasVariable);
                }
                Self::from_expr(a)?.divide(den.coeff(0))
            }
            Expr::Pow(base, by) => {
                let base = Self::from_expr(base)?;
                if *by == 0 {
                    return Ok(Self::constant(Rational::ONE));
                }
                if base.is_zero() {
                    return if *by < 0 { Err(CanonError::ZeroDivisor) } else { Ok(Self::constant(Rational::ZERO)) };
                }
                if base.degree() == Some(0) {
                    return base.coeff(0).pow(*by).map(Self::constant).ok_or(CanonError::Overflow);
                }
                if *by < 0 {
                    return Err(CanonError::NegativePower);
                }
                let by = u32::try_from(*by).map_err(|_| CanonError::PowerTooLarge)?;
                if by > MAX_POWER {
                    return Err(CanonError::PowerTooLarge);
                }
                if by as usize * base.degree().unwrap_or(0) > MAX_DEGREE {
                    return Err(CanonError::DegreeTooLarge);
                }
                base.pow(by)
            }
            Expr::Exp(_, _)
            | Expr::Sqrt(_)
            | Expr::Log { .. }
            | Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Pi
            | Expr::Angle(_, _) => Err(CanonError::NotPolynomial),
        }
    }

    /// The coefficient of `power`, or zero beyond the degree.
    pub fn coeff(&self, power: usize) -> Rational {
        self.coeffs.get(power).copied().unwrap_or(Rational::ZERO)
    }

    /// The highest power with a nonzero coefficient, or None for zero.
    pub fn degree(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn constant(v: Rational) -> Self {
        Polynomial { coeffs: if v.is_zero() { Vec::new() } else { vec![v] } }
    }

    fn trimmed(mut coeffs: Vec<Rational>) -> Self {
        while coeffs.last().is_some_and(|c| c.is_zero()) {
            coeffs.pop();
        }
        Polynomial { coeffs }
    }

    fn add(&self, o: &Self) -> Result<Self, CanonError> {
        let len = self.coeffs.len().max(o.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            coeffs.push(self.coeff(i).plus(o.coeff(i)).ok_or(CanonError::Overflow)?);
        }
        Ok(Self::trimmed(coeffs))
    }

    fn sub(&self, o: &Self) -> Result<Self, CanonError> {
        self.add(&o.neg()?)
    }

    fn neg(&self) -> Result<Self, CanonError> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.negated().ok_or(CanonError::Overflow)?);
        }
        Ok(Polynomial { coeffs })
    }

    fn mul(&self, o: &Self) -> Result<Self, CanonError> {
        if self.is_zero() || o.is_zero() {
            return Ok(Self::constant(Rational::ZERO));
        }
        let degree = self.degree().unwrap_or(0) + o.degree().unwrap_or(0);
        if degree > MAX_DEGREE {
            return Err(CanonError::DegreeTooLarge);
        }
        let mut coeffs = vec![Rational::ZERO; degree + 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            for (j, b) in o.coeffs.iter().enumerate() {
                let term = a.times(*b).ok_or(CanonError::Overflow)?;
                coeffs[i + j] = coeffs[i + j].plus(term).ok_or(CanonError::Overflow)?;
            }
        }
        Ok(Self::trimmed(coeffs))
    }

    fn divide(&self, by: Rational) -> Result<Self, CanonError> {
        if by.is_zero() {
            return Err(CanonError::ZeroDivisor);
        }
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.over(by).ok_or(CanonError::Overflow)?);
        }
        Ok(Self::trimmed(coeffs))
    }

    fn pow(&self, by: u32) -> Result<Self, CanonError> {
        let mut n = by;
        let mut base = self.clone();
        let mut out = Self::constant(Rational::ONE);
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

    /// The coefficient of the highest power, or zero for the zero polynomial.
    fn leading(&self) -> Rational {
        self.coeffs.last().copied().unwrap_or(Rational::ZERO)
    }

    fn is_constant(&self) -> bool {
        self.coeffs.len() <= 1
    }

    fn variable() -> Self {
        Polynomial { coeffs: vec![Rational::ZERO, Rational::ONE] }
    }

    /// One term, or zero when the value is zero.
    fn monomial(power: usize, value: Rational) -> Result<Self, CanonError> {
        if value.is_zero() {
            return Ok(Self::constant(Rational::ZERO));
        }
        if power > MAX_DEGREE {
            return Err(CanonError::DegreeTooLarge);
        }
        let mut coeffs = vec![Rational::ZERO; power + 1];
        coeffs[power] = value;
        Ok(Polynomial { coeffs })
    }

    fn derivative(&self) -> Result<Self, CanonError> {
        let mut out = Self::constant(Rational::ZERO);
        for (power, value) in self.coeffs.iter().enumerate() {
            if power == 0 || value.is_zero() {
                continue;
            }
            let factor = Rational::from_int(power as i128);
            let term = value.times(factor).ok_or(CanonError::Overflow)?;
            out = out.add(&Self::monomial(power - 1, term)?)?;
        }
        Ok(out)
    }

    /// Positive rescaling to coprime integer coefficients. Keeps every sign
    /// and root, and keeps Euclid's remainders small.
    fn scaled(&self) -> Result<Self, CanonError> {
        if self.is_zero() {
            return Ok(self.clone());
        }
        let mut denominators = 1i128;
        let mut numerators = 0i128;
        for value in &self.coeffs {
            denominators = lcm(denominators, value.denom()).ok_or(CanonError::Overflow)?;
            numerators = gcd(numerators, value.numer()).ok_or(CanonError::Overflow)?;
        }
        let mut out = Self::constant(Rational::ZERO);
        for (power, value) in self.coeffs.iter().enumerate() {
            if value.is_zero() {
                continue;
            }
            let factor = (value.numer() / numerators.max(1))
                .checked_mul(denominators / value.denom())
                .ok_or(CanonError::Overflow)?;
            out = out.add(&Self::monomial(power, Rational::from_int(factor))?)?;
        }
        Ok(out)
    }

    fn div_rem(&self, by: &Self) -> Result<(Self, Self), CanonError> {
        if by.is_zero() {
            return Err(CanonError::ZeroDivisor);
        }
        let mut remainder = self.clone();
        let mut quotient = Self::constant(Rational::ZERO);
        let divisor_degree = by.degree().unwrap_or(0);
        let divisor_leading = by.leading();
        while let Some(degree) = remainder.degree() {
            if degree < divisor_degree {
                break;
            }
            let shift = degree - divisor_degree;
            let factor = remainder.leading().over(divisor_leading).ok_or(CanonError::Overflow)?;
            quotient = quotient.add(&Self::monomial(shift, factor)?)?;
            for (power, value) in by.coeffs.iter().enumerate() {
                if value.is_zero() {
                    continue;
                }
                let term = factor.times(*value).ok_or(CanonError::Overflow)?;
                remainder = remainder.sub(&Self::monomial(power + shift, term)?)?;
            }
        }
        Ok((quotient, remainder))
    }

    fn div_exact(&self, by: &Self) -> Result<Self, CanonError> {
        let (quotient, remainder) = self.div_rem(by)?;
        if !remainder.is_zero() {
            return Err(CanonError::NotDivisible);
        }
        Ok(quotient)
    }

    /// The monic-up-to-scale greatest common divisor by Euclid's algorithm.
    fn gcd_poly(&self, o: &Self) -> Result<Self, CanonError> {
        let mut a = self.scaled()?;
        let mut b = o.scaled()?;
        while !b.is_zero() {
            let remainder = a.div_rem(&b)?.1.scaled()?;
            a = b;
            b = remainder;
        }
        a.scaled()
    }

    fn squarefree(&self) -> Result<Self, CanonError> {
        if self.degree().unwrap_or(0) < 1 {
            return Ok(self.clone());
        }
        let shared = self.gcd_poly(&self.derivative()?)?;
        self.div_exact(&shared)
    }

    /// Number of distinct real roots (Sturm's theorem). Exact, no root finding.
    fn real_roots(&self) -> Result<usize, CanonError> {
        if self.degree().unwrap_or(0) < 1 {
            return Ok(0);
        }
        let mut chain = vec![self.scaled()?, self.derivative()?.scaled()?];
        while chain.last().and_then(|p| p.degree()).unwrap_or(0) > 0 {
            let n = chain.len();
            let remainder = chain[n - 2].div_rem(&chain[n - 1])?.1;
            if remainder.is_zero() {
                return Err(CanonError::NotSquarefree);
            }
            chain.push(remainder.neg()?.scaled()?);
        }
        let (mut at_minus, mut at_plus, mut last_minus, mut last_plus) = (0, 0, 0, 0);
        for link in &chain {
            let plus = link.leading().numer().signum() as i32;
            let minus = if link.degree().unwrap_or(0) % 2 == 1 { -plus } else { plus };
            if last_plus != 0 && plus != last_plus {
                at_plus += 1;
            }
            if last_minus != 0 && minus != last_minus {
                at_minus += 1;
            }
            last_plus = plus;
            last_minus = minus;
        }
        Ok((at_minus - at_plus) as usize)
    }

    fn evaluate(&self, at: Rational) -> Option<Rational> {
        let mut value = Rational::ZERO;
        for power in (0..self.coeffs.len()).rev() {
            value = value.times(at)?.plus(self.coeffs[power])?;
        }
        Some(value)
    }
}

/// Whether two expressions are the same polynomial. Unsupported input returns
/// an error; callers must keep it grey rather than treating it as unequal.
pub fn equivalent(a: &Expr, b: &Expr) -> Result<bool, CanonError> {
    Ok(Polynomial::from_expr(a)? == Polynomial::from_expr(b)?)
}

const MAX_EXCLUSIONS: usize = 32;
const MAX_DISJUNCTS: usize = 8;
const MAX_ROOT_CANDIDATES: usize = 20_000;

/// A quotient of two polynomials together with every nonzero-domain
/// requirement its written form introduced. A division adds its divisor, and
/// that requirement survives cancellation, multiplication by zero and nested
/// reciprocals, so `x/x` and `1` stay distinguishable.
#[derive(Clone, Debug)]
struct RationalFunction {
    numerator: Polynomial,
    denominator: Polynomial,
    exclusions: Vec<Polynomial>,
}

fn proportional(a: &Polynomial, b: &Polynomial) -> Result<bool, CanonError> {
    if a.is_zero() || b.is_zero() {
        return Ok(a.is_zero() && b.is_zero());
    }
    if a.coeffs.len() != b.coeffs.len() {
        return Ok(false);
    }
    let (a_leading, b_leading) = (a.leading(), b.leading());
    for (power, value) in a.coeffs.iter().enumerate() {
        let left = value.times(b_leading).ok_or(CanonError::Overflow)?;
        let right = b.coeff(power).times(a_leading).ok_or(CanonError::Overflow)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Records that `poly` must be nonzero. A nonzero monomial has the same real
/// zero set as `x`, so `x^-8` and `1/x^8` prove the same domain.
fn add_exclusion(constraints: &mut Vec<Polynomial>, poly: &Polynomial) -> Result<(), CanonError> {
    if poly.is_zero() {
        return Err(CanonError::ZeroDivisor);
    }
    if poly.is_constant() {
        return Ok(());
    }
    let nonzero_terms = poly.coeffs.iter().filter(|c| !c.is_zero()).count();
    let normalized = if nonzero_terms == 1 { Polynomial::variable() } else { poly.clone() };
    for existing in constraints.iter() {
        if proportional(existing, &normalized)? {
            return Ok(());
        }
    }
    if constraints.len() >= MAX_EXCLUSIONS {
        return Err(CanonError::DomainTooLarge);
    }
    constraints.push(normalized);
    Ok(())
}

fn join_exclusions(a: &RationalFunction, b: &RationalFunction) -> Result<Vec<Polynomial>, CanonError> {
    let mut result = a.exclusions.clone();
    for poly in &b.exclusions {
        add_exclusion(&mut result, poly)?;
    }
    Ok(result)
}

impl RationalFunction {
    fn constant(value: Rational) -> Self {
        RationalFunction {
            numerator: Polynomial::constant(value),
            denominator: Polynomial::constant(Rational::ONE),
            exclusions: Vec::new(),
        }
    }

    fn variable() -> Self {
        RationalFunction {
            numerator: Polynomial::variable(),
            denominator: Polynomial::constant(Rational::ONE),
            exclusions: Vec::new(),
        }
    }

    fn from_expr(e: &Expr) -> Result<Self, CanonError> {
        Ok(match e {
            Expr::Number(v) => Self::constant(*v),
            Expr::X => Self::variable(),
            Expr::Neg(v) => {
                let inner = Self::from_expr(v)?;
                RationalFunction {
                    numerator: inner.numerator.neg()?,
                    denominator: inner.denominator,
                    exclusions: inner.exclusions,
                }
            }
            Expr::Add(a, b) => Self::from_expr(a)?.add(&Self::from_expr(b)?, false)?,
            Expr::Sub(a, b) => Self::from_expr(a)?.add(&Self::from_expr(b)?, true)?,
            Expr::Mul(a, b) => Self::from_expr(a)?.mul(&Self::from_expr(b)?)?,
            Expr::Div(a, b) => Self::from_expr(a)?.div(&Self::from_expr(b)?)?,
            Expr::Pow(base, by) => Self::from_expr(base)?.pow(*by)?,
            Expr::Exp(_, _)
            | Expr::Sqrt(_)
            | Expr::Log { .. }
            | Expr::Sin(_)
            | Expr::Cos(_)
            | Expr::Tan(_)
            | Expr::Sec(_)
            | Expr::Csc(_)
            | Expr::Cot(_)
            | Expr::Pi
            | Expr::Angle(_, _) => {
                return Err(CanonError::NotPolynomial);
            }
        })
    }

    fn add(&self, o: &Self, subtract: bool) -> Result<Self, CanonError> {
        let exclusions = join_exclusions(self, o)?;
        let left = self.numerator.mul(&o.denominator)?;
        let right = o.numerator.mul(&self.denominator)?;
        let numerator = if subtract { left.sub(&right)? } else { left.add(&right)? };
        Ok(RationalFunction {
            numerator,
            denominator: self.denominator.mul(&o.denominator)?,
            exclusions,
        })
    }

    fn mul(&self, o: &Self) -> Result<Self, CanonError> {
        Ok(RationalFunction {
            numerator: self.numerator.mul(&o.numerator)?,
            denominator: self.denominator.mul(&o.denominator)?,
            exclusions: join_exclusions(self, o)?,
        })
    }

    fn div(&self, o: &Self) -> Result<Self, CanonError> {
        let mut exclusions = join_exclusions(self, o)?;
        add_exclusion(&mut exclusions, &o.numerator)?;
        Ok(RationalFunction {
            numerator: self.numerator.mul(&o.denominator)?,
            denominator: self.denominator.mul(&o.numerator)?,
            exclusions,
        })
    }

    fn pow(&self, by: i32) -> Result<Self, CanonError> {
        if by.unsigned_abs() > MAX_POWER {
            return Err(CanonError::PowerTooLarge);
        }
        let mut base = self.clone();
        if by == 0 {
            // 0^0 is not universally defined; require a nonzero base.
            add_exclusion(&mut base.exclusions, &base.numerator)?;
        }
        let mut exponent = by;
        if exponent < 0 {
            add_exclusion(&mut base.exclusions, &base.numerator)?;
            std::mem::swap(&mut base.numerator, &mut base.denominator);
            exponent = -exponent;
        }
        let mut result = RationalFunction {
            numerator: Polynomial::constant(Rational::ONE),
            denominator: Polynomial::constant(Rational::ONE),
            exclusions: base.exclusions.clone(),
        };
        for _ in 0..exponent {
            result.numerator = result.numerator.mul(&base.numerator)?;
            result.denominator = result.denominator.mul(&base.denominator)?;
        }
        Ok(result)
    }
}

/// The real solution set of one equation: either exactly the roots of
/// `roots`, or every real except the roots of `roots`.
#[derive(Clone, Debug)]
struct Solutions {
    everything: bool,
    roots: Polynomial,
}

/// The union of several disjuncts. A union of "every real except E" sets keeps
/// only points excluded by all of them.
#[derive(Clone, Debug)]
struct SolutionList {
    everything: bool,
    excluded: Polynomial,
    roots: Polynomial,
}

/// Splits on a top-level `or`, as in `x = 2 or x = -2`. The word must stand
/// alone, so `sqrt` and `error` are not separators.
fn split_disjunction(input: &str) -> Result<Vec<&str>, StepError> {
    let bytes = input.as_bytes();
    let mut pieces = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'o' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'r' => {
                let left = i == 0 || !(bytes[i - 1] as char).is_ascii_alphanumeric();
                let right = i + 2 >= bytes.len() || !(bytes[i + 2] as char).is_ascii_alphanumeric();
                if left && right {
                    pieces.push(&input[start..i]);
                    i += 2;
                    start = i;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    pieces.push(&input[start..]);
    if pieces.len() > MAX_DISJUNCTS {
        return Err(StepError::ListTooLong);
    }
    Ok(pieces)
}

/// Solves one written equation exactly: the real roots of `left - right`,
/// minus every point where a written division is undefined.
fn solve_equation(input: &str) -> Result<Solutions, StepError> {
    let mut equals = None;
    let mut depth = 0i32;
    for (i, c) in input.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '=' if depth == 0 => {
                if equals.is_some() {
                    return Err(StepError::ManyEquals);
                }
                equals = Some(i);
            }
            _ => {}
        }
    }
    let at = equals.ok_or(StepError::NoEquals)?;
    let left = input[..at].trim();
    let right = input[at + 1..].trim();
    if left.is_empty() || right.is_empty() {
        return Err(StepError::EmptySide);
    }
    let left = parse(left).map_err(StepError::Parse)?;
    let right = parse(right).map_err(StepError::Parse)?;
    if left.has_special() || right.has_special() {
        return solve_special(&left, &right);
    }
    let delta = RationalFunction::from_expr(&left)
        .map_err(StepError::Canon)?
        .add(&RationalFunction::from_expr(&right).map_err(StepError::Canon)?, true)
        .map_err(StepError::Canon)?;
    let mut undefined_at = Polynomial::constant(Rational::ONE);
    for poly in &delta.exclusions {
        undefined_at = undefined_at.mul(poly).map_err(StepError::Canon)?;
    }
    let undefined_at = undefined_at.squarefree().map_err(StepError::Canon)?;
    if delta.numerator.is_zero() {
        return Ok(Solutions { everything: true, roots: undefined_at });
    }
    // Drop every root at which a written division is undefined.
    let candidates = delta.numerator.squarefree().map_err(StepError::Canon)?;
    let shared = candidates.gcd_poly(&undefined_at).map_err(StepError::Canon)?;
    let roots = candidates.div_exact(&shared).map_err(StepError::Canon)?;
    Ok(Solutions { everything: false, roots })
}

fn add_finite(list: &mut SolutionList, roots: &Polynomial) -> Result<(), StepError> {
    if !list.everything {
        list.roots = list.roots.mul(roots).map_err(StepError::Canon)?.squarefree().map_err(StepError::Canon)?;
        return Ok(());
    }
    // A finite set only removes excluded points that it actually contains.
    let shared = list.excluded.gcd_poly(roots).map_err(StepError::Canon)?;
    list.excluded = list.excluded.div_exact(&shared).map_err(StepError::Canon)?.squarefree().map_err(StepError::Canon)?;
    Ok(())
}

fn add_everything(list: &mut SolutionList, excluded: &Polynomial) -> Result<(), StepError> {
    if !list.everything {
        // The union covers every x, so the finite roots stop being exclusions.
        let shared = excluded.gcd_poly(&list.roots).map_err(StepError::Canon)?;
        list.excluded = excluded.div_exact(&shared).map_err(StepError::Canon)?.squarefree().map_err(StepError::Canon)?;
        list.everything = true;
        return Ok(());
    }
    // R\E1 adds R\E2, so only points excluded by both stay excluded.
    list.excluded = list.excluded.gcd_poly(excluded).map_err(StepError::Canon)?.squarefree().map_err(StepError::Canon)?;
    Ok(())
}

fn solve_list(input: &str) -> Result<SolutionList, StepError> {
    let mut list = SolutionList {
        everything: false,
        excluded: Polynomial::constant(Rational::ZERO),
        roots: Polynomial::constant(Rational::ONE),
    };
    for piece in split_disjunction(input)? {
        let solved = solve_equation(piece)?;
        if solved.everything {
            add_everything(&mut list, &solved.roots)?;
        } else {
            add_finite(&mut list, &solved.roots)?;
        }
    }
    Ok(list)
}

fn all_solutions() -> Solutions {
    Solutions { everything: true, roots: Polynomial::constant(Rational::ONE) }
}

fn no_solutions() -> Solutions {
    Solutions { everything: false, roots: Polynomial::constant(Rational::ONE) }
}

/// The exact rational roots of one polynomial, or every value when the
/// polynomial is identically zero. A real root that is not rational is not
/// approximated: the caller abstains.
#[derive(Clone, Debug)]
enum RootSet {
    All,
    Finite(Vec<Rational>),
}

fn rational_root_set(poly: &Polynomial) -> Result<RootSet, StepError> {
    if poly.is_zero() {
        return Ok(RootSet::All);
    }
    let mut roots = rational_roots(poly).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    let real = poly.squarefree().map_err(StepError::Canon)?.real_roots().map_err(StepError::Canon)?;
    if real != roots.len() {
        return Err(StepError::NoRationalRoots);
    }
    Ok(RootSet::Finite(roots))
}

fn polynomial_from_roots(roots: &[Rational]) -> Result<Polynomial, StepError> {
    let x = Polynomial::variable();
    let mut out = Polynomial::constant(Rational::ONE);
    for root in roots {
        out = out
            .mul(&x.sub(&Polynomial::constant(*root)).map_err(StepError::Canon)?)
            .map_err(StepError::Canon)?;
    }
    Ok(out)
}

fn solutions_from_polynomial(poly: Polynomial) -> Result<Solutions, StepError> {
    match rational_root_set(&poly)? {
        RootSet::All => Ok(all_solutions()),
        RootSet::Finite(roots) => Ok(Solutions { everything: false, roots: polynomial_from_roots(&roots)? }),
    }
}

fn solutions_with_filter(
    set: RootSet,
    keep: impl Fn(Rational) -> Result<bool, StepError>,
) -> Result<Solutions, StepError> {
    let RootSet::Finite(roots) = set else {
        return Err(StepError::NotLinearOrQuadratic);
    };
    let mut kept = Vec::new();
    for root in roots {
        if keep(root)? {
            kept.push(root);
        }
    }
    Ok(Solutions { everything: false, roots: polynomial_from_roots(&kept)? })
}

fn nonnegative(poly: &Polynomial, at: Rational) -> Result<bool, StepError> {
    let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
    Ok(value.numer() >= 0)
}

fn positive(poly: &Polynomial, at: Rational) -> Result<bool, StepError> {
    let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
    Ok(value.numer() > 0)
}

fn small_polynomial(poly: &Polynomial) -> bool {
    poly.degree().unwrap_or(0) <= 1
}

/// A square root with a constant scale, as in `sqrt(x)` or `-2 sqrt(x+1)`.
#[derive(Clone, Debug)]
struct RadicalForm {
    scale: Rational,
    radicand: Polynomial,
}

fn radical_form(expr: &Expr) -> Option<RadicalForm> {
    match expr {
        Expr::Sqrt(inner) => Some(RadicalForm {
            scale: Rational::ONE,
            radicand: Polynomial::from_expr(inner).ok()?,
        }),
        Expr::Neg(inner) => {
            let form = radical_form(inner)?;
            Some(RadicalForm { scale: form.scale.negated()?, radicand: form.radicand })
        }
        Expr::Mul(a, b) => match (&**a, &**b) {
            (Expr::Number(scale), other) | (other, Expr::Number(scale)) => {
                let form = radical_form(other)?;
                Some(RadicalForm { scale: scale.times(form.scale)?, radicand: form.radicand })
            }
            _ => None,
        },
        _ => None,
    }
}

/// A root equation is bounded to one linear or constant radicand on each side.
/// Two radicals, or one radical against a linear polynomial, are solved by
/// squaring; every candidate is checked in the original domain exactly.
fn solve_radical(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    let l = radical_form(left);
    let r = radical_form(right);
    match (l, r) {
        (Some(l), Some(r)) => {
            if !small_polynomial(&l.radicand) || !small_polynomial(&r.radicand) {
                return Err(StepError::NotLinearOrQuadratic);
            }
            if l.scale.numer().signum() != r.scale.numer().signum() || l.scale.is_zero() || r.scale.is_zero() {
                return Err(StepError::NotLinearOrQuadratic);
            }
            if l.radicand.is_constant() && l.radicand.coeff(0).numer() < 0
                || r.radicand.is_constant() && r.radicand.coeff(0).numer() < 0
            {
                return Err(StepError::NotLinearOrQuadratic);
            }
            let left_square = l
                .radicand
                .mul(&Polynomial::constant(l.scale.times(l.scale).ok_or(StepError::Overflow)?))
                .map_err(StepError::Canon)?;
            let right_square = r
                .radicand
                .mul(&Polynomial::constant(r.scale.times(r.scale).ok_or(StepError::Overflow)?))
                .map_err(StepError::Canon)?;
            let delta = left_square.sub(&right_square).map_err(StepError::Canon)?;
            solutions_with_filter(rational_root_set(&delta)?, |at| {
                Ok(nonnegative(&l.radicand, at)? && nonnegative(&r.radicand, at)?)
            })
        }
        (Some(form), None) => solve_one_radical(form, right),
        (None, Some(form)) => solve_one_radical(form, left),
        (None, None) => Err(StepError::NotLinearOrQuadratic),
    }
}

fn solve_one_radical(form: RadicalForm, other: &Expr) -> Result<Solutions, StepError> {
    if !small_polynomial(&form.radicand) || form.scale.is_zero() {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if form.radicand.is_constant() && form.radicand.coeff(0).numer() < 0 {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let other = Polynomial::from_expr(other).map_err(StepError::Canon)?;
    if !small_polynomial(&other) {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let scaled = form
        .radicand
        .mul(&Polynomial::constant(form.scale.times(form.scale).ok_or(StepError::Overflow)?))
        .map_err(StepError::Canon)?;
    let squared = other.mul(&other).map_err(StepError::Canon)?;
    let delta = scaled.sub(&squared).map_err(StepError::Canon)?;
    solutions_with_filter(rational_root_set(&delta)?, |at| {
        let side = other.evaluate(at).ok_or(StepError::Overflow)?;
        Ok(nonnegative(&form.radicand, at)?
            && form.scale.times(side).ok_or(StepError::Overflow)?.numer() >= 0)
    })
}

/// A power with a written exponent and a positive constant base other than 1.
fn exponent_form(expr: &Expr) -> Option<(Rational, Polynomial)> {
    let Expr::Exp(base, exponent) = expr else { return None };
    let base = base.constant()?;
    if base.numer() <= 0 || base == Rational::ONE {
        return None;
    }
    let exponent = Polynomial::from_expr(exponent).ok()?;
    if !small_polynomial(&exponent) {
        return None;
    }
    Some((base, exponent))
}

fn solve_for_written_exponent(base: Rational, value: Rational, exponent: Polynomial) -> Result<Solutions, StepError> {
    if value.numer() <= 0 {
        return Ok(no_solutions());
    }
    let power = rational_log(base, value).ok_or(StepError::NoRationalRoots)?;
    let delta = exponent.sub(&Polynomial::constant(power)).map_err(StepError::Canon)?;
    solutions_from_polynomial(delta)
}

fn solve_exponent(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    match (exponent_form(left), exponent_form(right)) {
        (Some((a, exponent)), None) | (None, Some((a, exponent))) => {
            let value = if exponent_form(left).is_some() { right } else { left }
                .constant()
                .ok_or(StepError::NotLinearOrQuadratic)?;
            solve_for_written_exponent(a, value, exponent)
        }
        (Some((a, exponent)), Some((b, other))) if a == b => {
            let delta = exponent.sub(&other).map_err(StepError::Canon)?;
            solutions_from_polynomial(delta)
        }
        _ => Err(StepError::NotLinearOrQuadratic),
    }
}

/// A logarithm with a positive constant base other than 1, and a polynomial
/// argument of degree at most two.
fn logarithm_form(expr: &Expr) -> Option<(Rational, Polynomial)> {
    let Expr::Log { base, arg } = expr else { return None };
    let base = base.constant()?;
    if base.numer() <= 0 || base == Rational::ONE {
        return None;
    }
    let arg = Polynomial::from_expr(arg).ok()?;
    if arg.degree().unwrap_or(0) > 2 {
        return None;
    }
    Some((base, arg))
}

fn solve_logarithm(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    match (logarithm_form(left), logarithm_form(right)) {
        (Some((base, arg)), None) | (None, Some((base, arg))) => {
            let value = if logarithm_form(left).is_some() { right } else { left }
                .constant()
                .ok_or(StepError::NotLinearOrQuadratic)?;
            let power = rational_power(base, value).ok_or(StepError::NoRationalRoots)?;
            let delta = arg.sub(&Polynomial::constant(power)).map_err(StepError::Canon)?;
            solutions_with_filter(rational_root_set(&delta)?, |at| positive(&arg, at))
        }
        (Some((a, arg)), Some((b, other))) if a == b => {
            let delta = arg.sub(&other).map_err(StepError::Canon)?;
            solutions_with_filter(rational_root_set(&delta)?, |at| {
                Ok(positive(&arg, at)? && positive(&other, at)?)
            })
        }
        _ => Err(StepError::NotLinearOrQuadratic),
    }
}

/// Equations with roots, logs, or written exponents are solved only in the
/// bounded shapes above. A constant side against a plain polynomial keeps the
/// existing exact polynomial path.
fn solve_special(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    if left.has_hidden_domain() || right.has_hidden_domain() {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if let (Some(a), Some(b)) = (left.constant(), right.constant()) {
        return Ok(if a == b { all_solutions() } else { no_solutions() });
    }
    if let Some(value) = left.constant() {
        if !right.has_special() {
            let poly = Polynomial::from_expr(right).map_err(StepError::Canon)?;
            let delta = poly.sub(&Polynomial::constant(value)).map_err(StepError::Canon)?;
            return solutions_from_polynomial(delta);
        }
    }
    if let Some(value) = right.constant() {
        if !left.has_special() {
            let poly = Polynomial::from_expr(left).map_err(StepError::Canon)?;
            let delta = poly.sub(&Polynomial::constant(value)).map_err(StepError::Canon)?;
            return solutions_from_polynomial(delta);
        }
    }
    let sqrt = left.contains_sqrt() || right.contains_sqrt();
    let log = left.contains_log() || right.contains_log();
    let exponent = left.contains_written_exponent() || right.contains_written_exponent();
    match (sqrt, log, exponent) {
        (true, false, false) => solve_radical(left, right),
        (false, true, false) => solve_logarithm(left, right),
        (false, false, true) => solve_exponent(left, right),
        _ => Err(StepError::NotLinearOrQuadratic),
    }
}

fn same_real_roots(a: &Polynomial, b: &Polynomial) -> Result<bool, StepError> {
    let shared = a.gcd_poly(b).map_err(StepError::Canon)?;
    let a_only = a.div_exact(&shared).map_err(StepError::Canon)?;
    let b_only = b.div_exact(&shared).map_err(StepError::Canon)?;
    Ok(a_only.real_roots().map_err(StepError::Canon)? == 0
        && b_only.real_roots().map_err(StepError::Canon)? == 0)
}

fn same_solution_lists(a: &SolutionList, b: &SolutionList) -> Result<bool, StepError> {
    if a.everything != b.everything {
        return Ok(false);
    }
    let (a_poly, b_poly) = if a.everything {
        (&a.excluded, &b.excluded)
    } else {
        (&a.roots, &b.roots)
    };
    same_real_roots(a_poly, b_poly)
}

fn contains(list: &SolutionList, value: Rational) -> Option<bool> {
    if list.everything {
        Some(!list.excluded.evaluate(value)?.is_zero())
    } else {
        Some(list.roots.evaluate(value)?.is_zero())
    }
}

fn positive_divisors(value: i128) -> Result<Vec<i128>, CanonError> {
    let magnitude = value.unsigned_abs();
    if magnitude == 0 {
        return Ok(Vec::new());
    }
    // A capped scan, not an approximation: beyond the cap the caller abstains.
    if magnitude >= (1u128 << 32) {
        return Err(CanonError::RootSearchLimit);
    }
    let mut divisors = Vec::new();
    let mut divisor = 1u128;
    while divisor * divisor <= magnitude {
        if magnitude.is_multiple_of(divisor) {
            divisors.push(divisor as i128);
            let quotient = magnitude / divisor;
            if quotient != divisor {
                divisors.push(quotient as i128);
            }
        }
        divisor += 1;
    }
    Ok(divisors)
}

/// Every rational root of a polynomial by the rational-root theorem: `u/v`
/// with `u` dividing the constant coefficient and `v` the leading one.
fn rational_roots(poly: &Polynomial) -> Result<Vec<Rational>, CanonError> {
    // Linear and quadratic roots are exact by formula, so large coefficients
    // never reach the capped divisor scan below.
    match poly.degree() {
        None | Some(0) => return Ok(Vec::new()),
        Some(1) => {
            let (a, b) = (poly.coeff(1), poly.coeff(0));
            let root = b.negated().and_then(|b| b.over(a)).ok_or(CanonError::Overflow)?;
            return Ok(vec![root]);
        }
        Some(2) => {
            let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
            let discriminant = b
                .times(b)
                .and_then(|b2| a.times(c).and_then(|ac| ac.times(Rational::from_int(4))).and_then(|ac4| b2.minus(ac4)))
                .ok_or(CanonError::Overflow)?;
            let Some(root) = discriminant.exact_sqrt() else {
                return Ok(Vec::new());
            };
            let two_a = a.times(Rational::from_int(2)).ok_or(CanonError::Overflow)?;
            let negative_b = b.negated().ok_or(CanonError::Overflow)?;
            let one = negative_b.plus(root).and_then(|v| v.over(two_a)).ok_or(CanonError::Overflow)?;
            if root.is_zero() {
                return Ok(vec![one]);
            }
            let two = negative_b.minus(root).and_then(|v| v.over(two_a)).ok_or(CanonError::Overflow)?;
            return Ok(vec![one, two]);
        }
        _ => {}
    }
    let mut poly = poly.scaled()?;
    let mut roots = Vec::new();
    let x = Polynomial::variable();
    while poly.degree().unwrap_or(0) >= 1 && poly.coeff(0).is_zero() {
        roots.push(Rational::ZERO);
        poly = poly.div_exact(&x)?;
    }
    if poly.degree().unwrap_or(0) < 1 {
        return Ok(roots);
    }
    let numerators = positive_divisors(poly.coeff(0).numer())?;
    let denominators = positive_divisors(poly.leading().numer())?;
    if numerators.len().checked_mul(denominators.len()).ok_or(CanonError::Overflow)? > MAX_ROOT_CANDIDATES {
        return Err(CanonError::RootSearchLimit);
    }
    for numerator in numerators {
        for denominator in &denominators {
            for sign in [1i128, -1] {
                let Some(candidate) = Rational::new(sign * numerator, *denominator) else { continue };
                if poly.evaluate(candidate).is_some_and(|value| value.is_zero()) {
                    roots.push(candidate);
                }
            }
        }
    }
    Ok(roots)
}

/// A rational value where the two solution sets disagree, when one is found.
/// The sets are already known to differ, so this only supplies evidence.
fn rational_witness(a: &SolutionList, b: &SolutionList) -> Option<Rational> {
    let mut candidates = Vec::new();
    let a_poly = if a.everything { &a.excluded } else { &a.roots };
    let b_poly = if b.everything { &b.excluded } else { &b.roots };
    if let Ok(roots) = rational_roots(a_poly) {
        candidates.extend(roots);
    }
    if let Ok(roots) = rational_roots(b_poly) {
        candidates.extend(roots);
    }
    // A set that is everything (or empty) has no roots to offer; probe small
    // exact values instead.
    for n in 0..=8i128 {
        for d in [1i128, 2, 3] {
            if let Some(value) = Rational::new(n, d) {
                candidates.push(value);
            }
            if n != 0 {
                if let Some(value) = Rational::new(-n, d) {
                    candidates.push(value);
                }
            }
        }
    }
    for candidate in candidates {
        if let (Some(in_a), Some(in_b)) = (contains(a, candidate), contains(b, candidate)) {
            if in_a != in_b {
                return Some(candidate);
            }
        }
    }
    None
}

/// One exact interval. Missing bounds are unbounded; a closed flag only
/// matters when the bound is present.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    lo: Option<Rational>,
    lo_closed: bool,
    hi: Option<Rational>,
    hi_closed: bool,
}

impl Span {
    fn all() -> Self {
        Span { lo: None, lo_closed: false, hi: None, hi_closed: false }
    }

    fn point(at: Rational) -> Self {
        Span { lo: Some(at), lo_closed: true, hi: Some(at), hi_closed: true }
    }

    fn is_empty(&self) -> Result<bool, StepError> {
        match (self.lo, self.hi) {
            (Some(lo), Some(hi)) => Ok(match compare(lo, hi)? {
                Ordering::Greater => true,
                Ordering::Equal => !(self.lo_closed && self.hi_closed),
                Ordering::Less => false,
            }),
            _ => Ok(false),
        }
    }

    fn contains(&self, at: Rational) -> Result<bool, StepError> {
        if let Some(lo) = self.lo {
            match compare(at, lo)? {
                Ordering::Less => return Ok(false),
                Ordering::Equal if !self.lo_closed => return Ok(false),
                _ => {}
            }
        }
        if let Some(hi) = self.hi {
            match compare(at, hi)? {
                Ordering::Greater => return Ok(false),
                Ordering::Equal if !self.hi_closed => return Ok(false),
                _ => {}
            }
        }
        Ok(true)
    }
}

/// A finite union of exact intervals. Construction normalizes it: empty spans
/// disappear, spans sort by their lower bound, and touching or overlapping
/// spans merge only when every point in the gap is covered.
#[derive(Clone, Debug, PartialEq, Eq)]
struct InequalitySet {
    spans: Vec<Span>,
}

impl InequalitySet {
    fn empty() -> Self {
        InequalitySet { spans: Vec::new() }
    }

    fn all() -> Self {
        InequalitySet { spans: vec![Span::all()] }
    }

    fn new(spans: Vec<Span>) -> Result<Self, StepError> {
        let mut kept = Vec::new();
        for span in spans {
            if !span.is_empty()? {
                kept.push(span);
            }
        }
        sort_spans(&mut kept)?;
        let mut out: Vec<Span> = Vec::new();
        for span in kept {
            if let Some(last) = out.pop() {
                if merges(&last, &span)? {
                    out.push(merge(&last, &span)?);
                } else {
                    out.push(last);
                    out.push(span);
                }
            } else {
                out.push(span);
            }
        }
        Ok(InequalitySet { spans: out })
    }

    fn union(&self, other: &Self) -> Result<Self, StepError> {
        let mut spans = self.spans.clone();
        spans.extend(other.spans.iter().copied());
        Self::new(spans)
    }

    fn intersect(&self, other: &Self) -> Result<Self, StepError> {
        let mut spans = Vec::new();
        for a in &self.spans {
            for b in &other.spans {
                let (lo, lo_closed) = later_lower(a, b)?;
                let (hi, hi_closed) = earlier_upper(a, b)?;
                let span = Span { lo, lo_closed, hi, hi_closed };
                if !span.is_empty()? {
                    spans.push(span);
                }
            }
        }
        Self::new(spans)
    }

    fn contains(&self, at: Rational) -> Result<bool, StepError> {
        for span in &self.spans {
            if span.contains(at)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn compare(a: Rational, b: Rational) -> Result<Ordering, StepError> {
    Ok(a.minus(b).ok_or(StepError::Overflow)?.numer().cmp(&0))
}

fn sort_rationals(values: &mut [Rational]) -> Result<(), StepError> {
    for i in 1..values.len() {
        let mut j = i;
        while j > 0 {
            if compare(values[j - 1], values[j])? != Ordering::Greater {
                break;
            }
            values.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

fn lower_order(a: Option<Rational>, b: Option<Rational>) -> Result<Ordering, StepError> {
    match (a, b) {
        (None, None) => Ok(Ordering::Equal),
        (None, Some(_)) => Ok(Ordering::Less),
        (Some(_), None) => Ok(Ordering::Greater),
        (Some(a), Some(b)) => compare(a, b),
    }
}

fn upper_order(a: Option<Rational>, b: Option<Rational>) -> Result<Ordering, StepError> {
    match (a, b) {
        (None, None) => Ok(Ordering::Equal),
        (None, Some(_)) => Ok(Ordering::Greater),
        (Some(_), None) => Ok(Ordering::Less),
        (Some(a), Some(b)) => compare(a, b),
    }
}

fn span_order(a: &Span, b: &Span) -> Result<Ordering, StepError> {
    let lower = lower_order(a.lo, b.lo)?;
    if lower != Ordering::Equal {
        return Ok(lower);
    }
    if a.lo_closed != b.lo_closed {
        return Ok(if a.lo_closed { Ordering::Less } else { Ordering::Greater });
    }
    upper_order(a.hi, b.hi)
}

fn sort_spans(spans: &mut [Span]) -> Result<(), StepError> {
    for i in 1..spans.len() {
        let mut j = i;
        while j > 0 {
            if span_order(&spans[j - 1], &spans[j])? != Ordering::Greater {
                break;
            }
            spans.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

fn merges(a: &Span, b: &Span) -> Result<bool, StepError> {
    let Some(last_hi) = a.hi else { return Ok(true) };
    let Some(next_lo) = b.lo else { return Ok(true) };
    Ok(match compare(last_hi, next_lo)? {
        Ordering::Less => false,
        Ordering::Greater => true,
        Ordering::Equal => a.hi_closed || b.lo_closed,
    })
}

fn merge(a: &Span, b: &Span) -> Result<Span, StepError> {
    let (lo, lo_closed) = match (a.lo, b.lo) {
        (None, _) | (_, None) => (None, false),
        (Some(x), Some(y)) => match compare(x, y)? {
            Ordering::Less => (Some(x), a.lo_closed),
            Ordering::Greater => (Some(y), b.lo_closed),
            Ordering::Equal => (Some(x), a.lo_closed || b.lo_closed),
        },
    };
    let (hi, hi_closed) = match (a.hi, b.hi) {
        (None, _) | (_, None) => (None, false),
        (Some(x), Some(y)) => match compare(x, y)? {
            Ordering::Less => (Some(y), b.hi_closed),
            Ordering::Greater => (Some(x), a.hi_closed),
            Ordering::Equal => (Some(x), a.hi_closed || b.hi_closed),
        },
    };
    Ok(Span { lo, lo_closed, hi, hi_closed })
}

fn later_lower(a: &Span, b: &Span) -> Result<(Option<Rational>, bool), StepError> {
    match (a.lo, b.lo) {
        (None, None) => Ok((None, false)),
        (None, Some(y)) => Ok((Some(y), b.lo_closed)),
        (Some(x), None) => Ok((Some(x), a.lo_closed)),
        (Some(x), Some(y)) => Ok(match compare(x, y)? {
            Ordering::Less => (Some(y), b.lo_closed),
            Ordering::Greater => (Some(x), a.lo_closed),
            Ordering::Equal => (Some(x), a.lo_closed && b.lo_closed),
        }),
    }
}

fn earlier_upper(a: &Span, b: &Span) -> Result<(Option<Rational>, bool), StepError> {
    match (a.hi, b.hi) {
        (None, None) => Ok((None, false)),
        (None, Some(y)) => Ok((Some(y), b.hi_closed)),
        (Some(x), None) => Ok((Some(x), a.hi_closed)),
        (Some(x), Some(y)) => Ok(match compare(x, y)? {
            Ordering::Less => (Some(x), a.hi_closed),
            Ordering::Greater => (Some(y), b.hi_closed),
            Ordering::Equal => (Some(x), a.hi_closed && b.hi_closed),
        }),
    }
}

fn midpoint(a: Rational, b: Rational) -> Option<Rational> {
    a.plus(b)?.over(Rational::from_int(2))
}

/// An exact rational where two inequality sets disagree. Every span endpoint
/// is tried first, then the outside of the extreme bounds, then a point inside
/// each gap, so the witness is usually a boundary the writer can inspect.
fn inequality_witness(a: &InequalitySet, b: &InequalitySet) -> Result<Option<Rational>, StepError> {
    let mut points = Vec::new();
    for span in a.spans.iter().chain(b.spans.iter()) {
        if let Some(lo) = span.lo {
            points.push(lo);
        }
        if let Some(hi) = span.hi {
            points.push(hi);
        }
    }
    sort_rationals(&mut points)?;
    points.dedup();
    let mut candidates = points.clone();
    if let (Some(first), Some(last)) = (points.first(), points.last()) {
        if let Some(value) = first.minus(Rational::ONE) {
            candidates.push(value);
        }
        if let Some(value) = last.plus(Rational::ONE) {
            candidates.push(value);
        }
    }
    for pair in points.windows(2) {
        if let Some(value) = midpoint(pair[0], pair[1]) {
            candidates.push(value);
        }
    }
    candidates.push(Rational::ZERO);
    for candidate in candidates {
        if a.contains(candidate)? != b.contains(candidate)? {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel {
    Lt,
    Le,
    Gt,
    Ge,
}

impl Rel {
    fn matches(self, order: Ordering) -> bool {
        match self {
            Rel::Lt => order == Ordering::Less,
            Rel::Le => order != Ordering::Greater,
            Rel::Gt => order == Ordering::Greater,
            Rel::Ge => order != Ordering::Less,
        }
    }

    fn closed(self) -> bool {
        matches!(self, Rel::Le | Rel::Ge)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Finds top-level relation operators. Parenthesized text stays one operand,
/// and the `=` in `<=` or `>=` is part of the operator, not a second relation.
fn relation_ops(input: &str) -> Vec<(usize, usize, Op)> {
    let mut ops = Vec::new();
    let mut depth = 0i32;
    let mut chars = input.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        match c {
            '(' => {
                depth += 1;
                continue;
            }
            ')' => {
                depth -= 1;
                continue;
            }
            _ => {}
        }
        if depth != 0 {
            continue;
        }
        match c {
            '<' => {
                if chars.peek().is_some_and(|(_, next)| *next == '=') {
                    chars.next();
                    ops.push((at, 2, Op::Le));
                } else {
                    ops.push((at, 1, Op::Lt));
                }
            }
            '>' => {
                if chars.peek().is_some_and(|(_, next)| *next == '=') {
                    chars.next();
                    ops.push((at, 2, Op::Ge));
                } else {
                    ops.push((at, 1, Op::Gt));
                }
            }
            '≤' => ops.push((at, c.len_utf8(), Op::Le)),
            '≥' => ops.push((at, c.len_utf8(), Op::Ge)),
            '=' => ops.push((at, 1, Op::Eq)),
            _ => {}
        }
    }
    ops
}

fn operands<'a>(input: &'a str, ops: &[(usize, usize, Op)]) -> Result<Vec<&'a str>, StepError> {
    let mut out = Vec::with_capacity(ops.len() + 1);
    let mut start = 0;
    for &(at, len, _) in ops {
        let part = input[start..at].trim();
        if part.is_empty() {
            return Err(StepError::EmptySide);
        }
        out.push(part);
        start = at + len;
    }
    let last = input[start..].trim();
    if last.is_empty() {
        return Err(StepError::EmptySide);
    }
    out.push(last);
    Ok(out)
}

/// A polynomial operand, refusing hidden domain restrictions. A zero power or
/// a written division introduces points where the expression is not defined;
/// those cannot be represented as a closed interval answer here.
fn polynomial_operand(input: &str) -> Result<Polynomial, StepError> {
    let expr = parse(input).map_err(StepError::Parse)?;
    let function = RationalFunction::from_expr(&expr).map_err(StepError::Canon)?;
    if !function.exclusions.is_empty() || function.denominator.degree().unwrap_or(0) > 0 {
        return Err(StepError::Canon(CanonError::DivisorHasVariable));
    }
    function.numerator.divide(function.denominator.coeff(0)).map_err(StepError::Canon)
}

fn sign_at(poly: &Polynomial, at: Rational) -> Result<Ordering, StepError> {
    let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
    if value.is_zero() {
        return Err(StepError::NoRationalBoundary);
    }
    Ok(value.numer().cmp(&0))
}

/// Solves an inequality with a rational-boundary polynomial. Every real
/// boundary must be rational; otherwise the exact answer cannot be written as
/// a finite union of rational intervals and the step is refused.
fn solve_polynomial_inequality(poly: Polynomial, rel: Rel) -> Result<InequalitySet, StepError> {
    if poly.is_zero() {
        return Ok(if rel.closed() { InequalitySet::all() } else { InequalitySet::empty() });
    }
    let mut roots = rational_roots(&poly).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();

    let x = Polynomial::variable();
    let mut residual = poly.clone();
    for root in &roots {
        let factor = x.sub(&Polynomial::constant(*root)).map_err(StepError::Canon)?;
        loop {
            if !residual.evaluate(*root).ok_or(StepError::Overflow)?.is_zero() {
                break;
            }
            residual = residual.div_exact(&factor).map_err(StepError::Canon)?;
        }
    }
    if residual.degree().unwrap_or(0) > 0 {
        let residual = residual.squarefree().map_err(StepError::Canon)?;
        if residual.real_roots().map_err(StepError::Canon)? > 0 {
            return Err(StepError::NoRationalBoundary);
        }
    }

    if roots.is_empty() {
        return Ok(if rel.matches(sign_at(&poly, Rational::ZERO)?) {
            InequalitySet::all()
        } else {
            InequalitySet::empty()
        });
    }

    let mut spans = Vec::new();
    for i in 0..=roots.len() {
        let sample = if i == 0 {
            roots[0].minus(Rational::ONE).ok_or(StepError::Overflow)?
        } else if i == roots.len() {
            roots[roots.len() - 1].plus(Rational::ONE).ok_or(StepError::Overflow)?
        } else {
            midpoint(roots[i - 1], roots[i]).ok_or(StepError::Overflow)?
        };
        if rel.matches(sign_at(&poly, sample)?) {
            let lo = if i != 0 { Some(roots[i - 1]) } else { None };
            let hi = if i != roots.len() { Some(roots[i]) } else { None };
            spans.push(Span { lo, lo_closed: false, hi, hi_closed: false });
        }
    }
    if rel.closed() {
        for root in &roots {
            spans.push(Span::point(*root));
        }
    }
    InequalitySet::new(spans)
}

fn solve_inequality_piece(input: &str, ops: &[(usize, usize, Op)]) -> Result<InequalitySet, StepError> {
    let operands = operands(input, ops)?;
    let mut polys = Vec::with_capacity(operands.len());
    for operand in operands {
        polys.push(polynomial_operand(operand)?);
    }
    let mut set = InequalitySet::all();
    for (i, &(_, _, op)) in ops.iter().enumerate() {
        let rel = match op {
            Op::Lt => Rel::Lt,
            Op::Le => Rel::Le,
            Op::Gt => Rel::Gt,
            Op::Ge => Rel::Ge,
            Op::Eq => return Err(StepError::MixedRelations),
        };
        let poly = polys[i].sub(&polys[i + 1]).map_err(StepError::Canon)?;
        set = set.intersect(&solve_polynomial_inequality(poly, rel)?)?;
    }
    Ok(set)
}

#[derive(Clone, Debug)]
enum LineSet {
    Equation(SolutionList),
    Inequality(InequalitySet),
}

fn parse_relation_line(input: &str) -> Result<LineSet, StepError> {
    let pieces = split_disjunction(input)?;
    let (mut has_equation, mut has_inequality) = (false, false);
    let mut set = InequalitySet::empty();
    for piece in pieces {
        let ops = relation_ops(piece);
        if ops.is_empty() {
            return Err(StepError::NoEquals);
        }
        let equals = ops.iter().filter(|(_, _, op)| *op == Op::Eq).count();
        if equals > 0 {
            if ops.len() != 1 {
                return Err(if equals == ops.len() {
                    StepError::ManyEquals
                } else {
                    StepError::MixedRelations
                });
            }
            has_equation = true;
        } else {
            has_inequality = true;
            set = set.union(&solve_inequality_piece(piece, &ops)?)?;
        }
    }
    if has_equation && has_inequality {
        return Err(StepError::MixedRelations);
    }
    if has_equation {
        return Ok(LineSet::Equation(solve_list(input)?));
    }
    Ok(LineSet::Inequality(set))
}

/// Whether a typed paragraph is a complete relation that belongs in a
/// derivation chain. A sum such as `12 × 4 =` has an empty side and is not.
pub fn is_relation(input: &str) -> bool {
    if is_limit(input) || is_derivative(input) {
        return true;
    }
    if is_trig_claim(input) {
        return true;
    }
    if crate::system::shaped(input) {
        return crate::system::parses(input);
    }
    if crate::numeric::is_relation(input) {
        return true;
    }
    let Ok(pieces) = split_disjunction(input) else { return false };
    pieces.iter().all(|piece| {
        let ops = relation_ops(piece);
        !ops.is_empty() && operands(piece, &ops).is_ok()
    })
}

/// Whether a typed paragraph is one expression, with no relation, that can be
/// compared as an identity rewrite. It must name `x`, so prose and bare
/// numbers do not become math steps.
pub fn is_identity(input: &str) -> bool {
    let s = input.trim();
    if s.is_empty()
        || has_trig_word(s)
        || s.chars().any(|c| matches!(c, '=' | '≈' | '<' | '>' | '≤' | '≥' | '≠'))
    {
        return false;
    }
    parse(s).is_ok_and(|expr| expr.names_x())
}

/// Whether a paragraph is one or more complete equations, with no inequality.
/// This keeps equation-only hints away from inequality lines.
pub fn is_equation(input: &str) -> bool {
    if is_limit(input) || is_derivative(input) || is_trig_claim(input) || crate::system::shaped(input) {
        return false;
    }
    let Ok(pieces) = split_disjunction(input) else { return false };
    pieces.iter().all(|piece| {
        let ops = relation_ops(piece);
        ops.len() == 1 && ops[0].2 == Op::Eq && operands(piece, &ops).is_ok()
    })
}

/// The exact value a limit can have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LimitValue {
    Finite(Rational),
    PositiveInfinity,
    NegativeInfinity,
    DoesNotExist,
}

/// Whether the written expression is defined at a finite approach point.
/// A limit can exist at a hole even when the expression is not continuous
/// there, so continuity is reported separately from the limit's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Continuity {
    ContinuousAt(Rational),
    NotContinuousAt(Rational),
    /// Continuity is not defined at an infinite approach point.
    AtInfinity,
}

/// One checked limit claim. The claim compares the exact actual limit with
/// the written value; both are kept so a wrong claim reports its exact
/// evidence rather than only a boolean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitClaim {
    pub actual: LimitValue,
    pub claimed: LimitValue,
    pub continuity: Continuity,
}

impl LimitClaim {
    pub fn holds(self) -> bool {
        self.actual == self.claimed
    }
}

/// The exact actual limit, the written claim and continuity at the approach
/// point. Boxed inside a counterexample so a limit verdict does not inflate
/// every algebra step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LimitEvidence {
    actual: LimitValue,
    claimed: LimitValue,
    continuity: Continuity,
}

/// The written domain on which a derivative claim was proven. `Excludes` is
/// the exact sorted list of rational points where the original function is
/// undefined; `Unlisted` means some restriction has real but irrational roots,
/// so the domain is known but cannot be written as a finite rational list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivativeDomain {
    AllReals,
    Excludes(Vec<Rational>),
    Unlisted,
}

/// Exact evidence that a derivative claim is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivativeEvidence {
    /// The original function is defined at `at`, but the derivative and the
    /// written side have different exact values there.
    Value { at: Rational, actual: Rational, claimed: Rational },
    /// The written side is undefined at `at`, where the original function is
    /// defined and therefore differentiable.
    Domain { at: Rational },
    /// A special trigonometric angle where the derivative and the written side
    /// have different exact algebraic values.
    TrigValue { at: TrigAngle, actual: Box<Algebraic>, claimed: Box<Algebraic> },
    /// A special trigonometric angle where the written side is undefined but
    /// the original function is differentiable.
    TrigDomain { at: TrigAngle },
}

/// The exact verdict for one derivative claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DerivativeCheck {
    Right { domain: DerivativeDomain },
    Wrong { evidence: DerivativeEvidence },
}

impl DerivativeCheck {
    pub fn holds(&self) -> bool {
        matches!(self, DerivativeCheck::Right { .. })
    }
}

/// What a proven trig claim established. A value is an exact algebraic number;
/// an identity is reported with whether its written domain excludes points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrigProof {
    Value(Algebraic),
    Identity { exclusions: bool },
}

/// Exact evidence that a trig claim is false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrigEvidence {
    /// A constant trig expression has one exact value, not the written one.
    Value { actual: Algebraic, claimed: Algebraic },
    /// At an exact special angle, both sides are defined but differ.
    Identity { at: TrigAngle, left: Algebraic, right: Algebraic },
    /// At an exact special angle, exactly one written side is defined.
    Domain { at: TrigAngle, left: Option<Algebraic>, right: Option<Algebraic> },
}

impl TrigEvidence {
    pub fn is_identity(&self) -> bool {
        matches!(self, TrigEvidence::Identity { .. } | TrigEvidence::Domain { .. })
    }
}

/// The exact verdict for one trig claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TrigCheck {
    Right(TrigProof),
    Wrong { evidence: TrigEvidence },
}

/// Exact values that satisfy one line but not the other. A one-variable line
/// names `x`; a linear system names every variable in sorted order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    values: Vec<(char, Rational)>,
    /// Two exact numeric sides that differ, for arithmetic claims.
    sides: Option<(Rational, Rational)>,
    /// A point the two written expressions cannot both use.
    domain: Option<Rational>,
    /// This evidence is for an identity rewrite, not an equation's solutions.
    identity: bool,
    /// Exact evidence for a false limit claim.
    limit: Option<Box<LimitEvidence>>,
    /// Exact evidence for a false derivative claim.
    derivative: Option<Box<DerivativeEvidence>>,
    /// Exact evidence for a false trig value or identity claim.
    trig: Option<Box<TrigEvidence>>,
}

impl Counterexample {
    pub fn x(value: Rational) -> Self {
        Counterexample {
            values: vec![('x', value)],
            sides: None,
            domain: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
        }
    }

    pub fn point(values: Vec<(char, Rational)>) -> Self {
        Counterexample {
            values,
            sides: None,
            domain: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
        }
    }

    /// Exact evidence for a numeric claim that does not name a variable.
    pub fn numbers(left: Rational, right: Rational) -> Self {
        Counterexample {
            values: Vec::new(),
            sides: Some((left, right)),
            domain: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: None,
        }
    }

    /// A rational point where two rewritten expressions have different values.
    pub fn identity(value: Rational) -> Self {
        Counterexample {
            values: vec![('x', value)],
            sides: None,
            domain: None,
            identity: true,
            limit: None,
            derivative: None,
            trig: None,
        }
    }

    /// A rational point that only one of two rewritten expressions can use.
    pub fn domain(value: Rational) -> Self {
        Counterexample {
            values: Vec::new(),
            sides: None,
            domain: Some(value),
            identity: true,
            limit: None,
            derivative: None,
            trig: None,
        }
    }

    /// Exact evidence for a false limit claim.
    pub fn limit(actual: LimitValue, claimed: LimitValue, continuity: Continuity) -> Self {
        Counterexample {
            values: Vec::new(),
            sides: None,
            domain: None,
            identity: false,
            limit: Some(Box::new(LimitEvidence { actual, claimed, continuity })),
            derivative: None,
            trig: None,
        }
    }

    /// Exact evidence for a false derivative claim.
    pub fn derivative(evidence: DerivativeEvidence) -> Self {
        Counterexample {
            values: Vec::new(),
            sides: None,
            domain: None,
            identity: false,
            limit: None,
            derivative: Some(Box::new(evidence)),
            trig: None,
        }
    }

    /// Exact evidence for a false trig value or identity claim.
    pub fn trig(evidence: TrigEvidence) -> Self {
        Counterexample {
            values: Vec::new(),
            sides: None,
            domain: None,
            identity: false,
            limit: None,
            derivative: None,
            trig: Some(Box::new(evidence)),
        }
    }

    pub fn values(&self) -> &[(char, Rational)] {
        &self.values
    }

    pub fn number_pair(&self) -> Option<(Rational, Rational)> {
        self.sides
    }

    /// Where a rewrite changed the written domain.
    pub fn domain_point(&self) -> Option<Rational> {
        self.domain
    }

    /// Whether this is evidence about an identity rewrite.
    pub fn is_identity(&self) -> bool {
        self.identity
    }

    /// The exact actual limit and the written claim, for a false limit claim.
    pub fn limit_pair(&self) -> Option<(LimitValue, LimitValue)> {
        self.limit.as_ref().map(|evidence| (evidence.actual, evidence.claimed))
    }

    /// Continuity at the approach point of a false limit claim.
    pub fn limit_continuity(&self) -> Option<Continuity> {
        self.limit.as_ref().map(|evidence| evidence.continuity)
    }

    /// Exact evidence for a false derivative claim.
    pub fn derivative_evidence(&self) -> Option<DerivativeEvidence> {
        self.derivative.as_deref().cloned()
    }

    /// Exact evidence for a false trig value or identity claim.
    pub fn trig_evidence(&self) -> Option<&TrigEvidence> {
        self.trig.as_deref()
    }
}

/// The result of checking one written line against the previous line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Right,
    Wrong { counterexample: Counterexample },
    Unsupported(StepError),
}

/// Why a step could not be proven. Every case is a refusal, never a guess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepError {
    NoEquals,
    ManyEquals,
    EmptySide,
    Parse(ParseError),
    Canon(CanonError),
    NotLinearOrQuadratic,
    NoRationalRoots,
    Overflow,
    NoCounterexample,
    /// An equation and an inequality cannot be compared as one step.
    MixedRelations,
    /// A polynomial interval boundary is not rational, so no exact span exists.
    NoRationalBoundary,
    /// A previous unreadable line left no proven line to check against.
    NoContext,
    /// The reader could not produce a confident, well-formed transcript.
    Unreadable,
    /// More disjuncts than the list limit allows.
    ListTooLong,
    /// Two nonempty systems use different variables, so their solution sets
    /// live in different spaces and cannot be compared.
    VariableMismatch,
    /// A numeric claim has no decimal approximation to define its precision.
    UnclearPrecision,
    /// The previous line is an approximation, so it cannot supply exact context.
    ApproximateContext,
    /// An exact operation had no real rational value.
    Undefined,
    /// A numeric line mixes forms that cannot be compared exactly.
    NumericForm,
    /// An identity rewrite was compared with an equation or inequality.
    MixedForms,
    /// Limit notation is incomplete or contains an unsupported relation.
    LimitForm,
    /// A limit names a variable other than `x`.
    LimitVariable,
    /// The approach point is not an exact rational or signed infinity.
    LimitPoint,
    /// The claimed limit is not an exact rational, signed infinity or DNE.
    LimitValue,
    /// The limit's expression or shape is outside the exact rational forms.
    UnsupportedLimit,
    /// Derivative notation is incomplete or contains an unsupported relation.
    DerivativeForm,
    /// A derivative names a variable other than `x`.
    DerivativeVariable,
    /// The derivative's expression or shape is outside the exact rational forms.
    UnsupportedDerivative,
    /// Trig notation is incomplete or mixes relation forms.
    TrigForm,
    /// A trig value, angle or identity is outside the exact bounded forms.
    UnsupportedTrig,
    /// A variable trig equality is an equation, not an identity claim.
    TrigEquation,
    /// No exact special-angle witness could be found for a false identity.
    UnprovenTrig,
    /// The two written trig sides cannot be proven to share a domain.
    UnprovenTrigDomain,
}

/// Checks whether `current` has the same exact solution set as `previous`.
/// `previous` is context, not proof that it is correct; a Right result says
/// nothing about the first line of a derivation on its own.
pub fn check_step(previous: &str, current: &str) -> Step {
    // A limit claim is self-contained: it asserts an exact value, not a step
    // from the previous line. The previous line is only used to refuse a line
    // that mixes a limit with algebra, so two lanes never judge one line.
    if is_limit(previous) || is_limit(current) {
        if !is_limit(current) || is_derivative(previous) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match limit_claim(current) {
            Ok(claim) if claim.holds() => Step::Right,
            Ok(claim) => Step::Wrong {
                counterexample: Counterexample::limit(
                    claim.actual,
                    claim.claimed,
                    claim.continuity,
                ),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    if is_derivative(previous) || is_derivative(current) {
        if !is_derivative(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match derivative_claim(current) {
            Ok(DerivativeCheck::Right { .. }) => Step::Right,
            Ok(DerivativeCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::derivative(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    if is_trig_claim(previous) || is_trig_claim(current) {
        if !is_trig_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match trig_claim(current) {
            Ok(TrigCheck::Right(_)) => Step::Right,
            Ok(TrigCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::trig(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    match check(previous, current) {
        Ok(step) => step,
        Err(e) => Step::Unsupported(e),
    }
}

fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    if crate::system::shaped(previous) || crate::system::shaped(current) {
        return crate::system::check(previous, current);
    }
    let (left_identity, right_identity) = (is_identity(previous), is_identity(current));
    if left_identity || right_identity {
        if !(left_identity && right_identity) {
            return Err(StepError::MixedForms);
        }
        return check_identity(previous, current);
    }
    let (left_numeric, right_numeric) = (crate::numeric::is_relation(previous), crate::numeric::is_relation(current));
    if left_numeric || right_numeric {
        if !(left_numeric && right_numeric) {
            return Err(StepError::NumericForm);
        }
        return crate::numeric::check(previous, current);
    }
    match (parse_relation_line(previous)?, parse_relation_line(current)?) {
        (LineSet::Equation(a), LineSet::Equation(b)) => {
            if same_solution_lists(&a, &b)? {
                return Ok(Step::Right);
            }
            match rational_witness(&a, &b) {
                Some(counterexample) => Ok(Step::Wrong { counterexample: Counterexample::x(counterexample) }),
                None => Err(StepError::NoCounterexample),
            }
        }
        (LineSet::Inequality(a), LineSet::Inequality(b)) => {
            if a == b {
                return Ok(Step::Right);
            }
            match inequality_witness(&a, &b)? {
                Some(counterexample) => Ok(Step::Wrong { counterexample: Counterexample::x(counterexample) }),
                None => Err(StepError::NoCounterexample),
            }
        }
        _ => Err(StepError::MixedRelations),
    }
}

/// Compares two expressions as functions over the reals: the same value
/// wherever both are written, and the same written domain. A different domain
/// with only irrational excluded points is refused, never guessed.
fn check_identity(previous: &str, current: &str) -> Result<Step, StepError> {
    let left_expr = parse(previous).map_err(StepError::Parse)?;
    let right_expr = parse(current).map_err(StepError::Parse)?;
    if left_expr.has_special() || right_expr.has_special() {
        return Err(StepError::Canon(CanonError::NotPolynomial));
    }
    let left = RationalFunction::from_expr(&left_expr).map_err(StepError::Canon)?;
    let right = RationalFunction::from_expr(&right_expr).map_err(StepError::Canon)?;
    // Cross-multiplication compares the two rational functions exactly. The
    // written denominators are nonzero wherever their exclusions hold.
    let a = left.numerator.mul(&right.denominator).map_err(StepError::Canon)?;
    let b = right.numerator.mul(&left.denominator).map_err(StepError::Canon)?;
    let difference = a.sub(&b).map_err(StepError::Canon)?;
    if !difference.is_zero() {
        let at = identity_point(&difference, &left, &right)?;
        return Ok(Step::Wrong { counterexample: Counterexample::identity(at) });
    }
    match domain_witness(&left, &right)? {
        Some(at) => Ok(Step::Wrong { counterexample: Counterexample::domain(at) }),
        None => Ok(Step::Right),
    }
}

/// A rational point where both sides are defined and their exact values
/// differ. One such point is proof; a capped search that finds none refuses.
fn identity_point(
    difference: &Polynomial,
    left: &RationalFunction,
    right: &RationalFunction,
) -> Result<Rational, StepError> {
    let exclusions = exclusion_degrees(left)?
        .checked_add(exclusion_degrees(right)?)
        .ok_or(StepError::Overflow)?;
    let degree = difference
        .degree()
        .unwrap_or(0)
        .checked_add(exclusions)
        .and_then(|d| d.checked_add(2))
        .ok_or(StepError::Overflow)?;
    for k in 0..=degree {
        let at = Rational::from_int(if k == 0 {
            0
        } else if k % 2 == 1 {
            (k as i128 + 1) / 2
        } else {
            -(k as i128 / 2)
        });
        if !defined_at(left, at) || !defined_at(right, at) {
            continue;
        }
        let Some(value) = difference.evaluate(at) else { continue };
        if !value.is_zero() {
            return Ok(at);
        }
    }
    Err(StepError::NoCounterexample)
}

fn exclusion_degrees(function: &RationalFunction) -> Result<usize, StepError> {
    let mut total = 0usize;
    for poly in &function.exclusions {
        total = total.checked_add(poly.degree().unwrap_or(0)).ok_or(StepError::Overflow)?;
    }
    Ok(total)
}

fn defined_at(function: &RationalFunction, at: Rational) -> bool {
    if function.denominator.evaluate(at).is_none_or(|value| value.is_zero()) {
        return false;
    }
    function
        .exclusions
        .iter()
        .all(|poly| poly.evaluate(at).is_some_and(|value| !value.is_zero()))
}

/// A rational point that one written expression excludes and the other can
/// use. When the difference is real but has no rational point, refuse.
fn domain_witness(left: &RationalFunction, right: &RationalFunction) -> Result<Option<Rational>, StepError> {
    for poly in &left.exclusions {
        if let Some(at) = missing_point(poly, right)? {
            return Ok(Some(at));
        }
    }
    for poly in &right.exclusions {
        if let Some(at) = missing_point(poly, left)? {
            return Ok(Some(at));
        }
    }
    Ok(None)
}

fn missing_point(poly: &Polynomial, other: &RationalFunction) -> Result<Option<Rational>, StepError> {
    let squarefree = poly.squarefree().map_err(StepError::Canon)?;
    let mut roots = rational_roots(&squarefree).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    for at in &roots {
        if defined_at(other, *at) {
            return Ok(Some(*at));
        }
    }
    let real = squarefree.real_roots().map_err(StepError::Canon)?;
    if real > roots.len() {
        return Err(StepError::NoRationalRoots);
    }
    Ok(None)
}

/// Whether a line starts with limit notation. Malformed limit lines still
/// count: they must be refused by the limit lane rather than fall through to
/// an algebra or numeric lane that could judge them differently.
pub fn is_limit(input: &str) -> bool {
    limit_rest(input).is_some()
}

fn limit_rest(input: &str) -> Option<&str> {
    let text = input.trim_start();
    let rest = if let Some(rest) = text.strip_prefix("\\lim") {
        rest
    } else if text.get(..3).is_some_and(|word| word.eq_ignore_ascii_case("lim")) {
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
enum LimitPoint {
    Finite(Rational),
    PositiveInfinity,
    NegativeInfinity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LimitSide {
    Both,
    Left,
    Right,
}

/// Checks one written limit claim exactly. The supported forms are deliberate:
/// a leading `lim_{x->a}` (or `lim x->a`) with an exact rational or signed
/// infinite approach point, an optional one-sided suffix, and one rational
/// expression compared with an exact rational, signed infinity or DNE. The one
/// admitted special limit is `lim_{x->0} sin(x)/x = 1` in radians; every other
/// special function is refused rather than approximated.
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
    if matches!(point, LimitPoint::PositiveInfinity | LimitPoint::NegativeInfinity)
        && side != LimitSide::Both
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
        if expression.has_special() {
            return Err(StepError::UnsupportedLimit);
        }
        let function = RationalFunction::from_expr(&expression).map_err(|error| match error {
            CanonError::NotPolynomial => StepError::UnsupportedLimit,
            other => StepError::Canon(other),
        })?;
        evaluate_limit(&function, point, side)?
    };
    Ok(LimitClaim { actual, claimed, continuity })
}

fn parse_limit_target(target: &str) -> Result<(char, LimitPoint, LimitSide), StepError> {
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

fn parse_limit_point(text: &str) -> Result<LimitPoint, StepError> {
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

/// Splits one exact `left = right` claim at the top level. Relation signs,
/// repeated equals, unbalanced brackets and empty sides are refused; callers
/// choose the lane-specific error for that refusal.
fn split_exact_equality(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut equals = None;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '<' | '>' | '≈' | '≤' | '≥' | '≠' if depth == 0 => return None,
            '=' if depth == 0 => {
                if equals.is_some() {
                    return None;
                }
                equals = Some(at);
            }
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    if depth != 0 {
        return None;
    }
    let at = equals?;
    let left = text[..at].trim();
    let right = text[at + 1..].trim();
    if left.is_empty() || right.is_empty() {
        return None;
    }
    Some((left, right))
}

fn parse_limit_value(text: &str) -> Result<LimitValue, StepError> {
    let word = text.trim().to_ascii_lowercase().replace('∞', "inf");
    match word.as_str() {
        "dne" | "does not exist" | "doesn't exist" | "doesnt exist" => {
            Ok(LimitValue::DoesNotExist)
        }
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
fn special_limit(body: &str, point: LimitPoint) -> Option<LimitValue> {
    if point != LimitPoint::Finite(Rational::ZERO) {
        return None;
    }
    let compact: String = body
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>()
        .to_ascii_lowercase();
    matches!(compact.as_str(), "sin(x)/x" | "sinx/x")
        .then_some(LimitValue::Finite(Rational::ONE))
}

fn evaluate_limit(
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

fn limit_at_infinity(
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

fn one_sided_limit(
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

fn linear_factor(at: Rational) -> Result<Polynomial, StepError> {
    Ok(Polynomial {
        coeffs: vec![at.negated().ok_or(StepError::Overflow)?, Rational::ONE],
    })
}

fn multiplicity(poly: &Polynomial, at: Rational) -> Result<usize, StepError> {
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

fn divide_repeatedly(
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

/// Why an expression was not accepted. Every case is a refusal, never a guess.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    Empty,
    UnexpectedEnd,
    Unexpected(char),
    UnsupportedVariable(char),
    MultipleVariables,
    NonIntegerPower,
    PowerTooLarge,
    DivisionByZero,
    Overflow,
    TooDeep,
}

const DEEP: u8 = 64;

/// Parses one-variable expressions in `x`, using exact rationals throughout.
pub fn parse(input: &str) -> Result<Expr, ParseError> {
    let mut p = Parser { s: input.chars().collect(), at: 0, deep: 0, saw_x: false };
    p.space();
    if p.peek().is_none() {
        return Err(ParseError::Empty);
    }
    let out = p.expr()?;
    p.space();
    if let Some(c) = p.peek() {
        return Err(if c.is_alphabetic() {
            if p.saw_x { ParseError::MultipleVariables } else { ParseError::UnsupportedVariable(c) }
        } else {
            ParseError::Unexpected(c)
        });
    }
    Ok(out)
}

struct Parser {
    s: Vec<char>,
    at: usize,
    deep: u8,
    saw_x: bool,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
    }

    fn eat(&mut self, any: &str) -> Option<char> {
        let c = self.peek().filter(|c| any.contains(*c))?;
        self.at += 1;
        Some(c)
    }

    fn expr(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    left = Expr::Add(Box::new(left), Box::new(self.term()?));
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    left = Expr::Sub(Box::new(left), Box::new(self.term()?));
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    left = Expr::Mul(Box::new(left), Box::new(self.unary()?));
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    if right.constant().is_some_and(|v| v.is_zero()) {
                        return Err(ParseError::DivisionByZero);
                    }
                    left = Expr::Div(Box::new(left), Box::new(right));
                }
                // Implicit multiplication only where it is unambiguous: 2x,
                // 2(x+1), (x+1)(x-2), 2pi, 2sin(x). A number after a number
                // stays invalid.
                _ if self.at_implicit_factor() => {
                    left = Expr::Mul(Box::new(left), Box::new(self.unary()?));
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<Expr, ParseError> {
        self.deep += 1;
        if self.deep > DEEP {
            self.deep -= 1;
            return Err(ParseError::TooDeep);
        }
        let out = self.unary_inner();
        self.deep -= 1;
        out
    }

    fn unary_inner(&mut self) -> Result<Expr, ParseError> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                Ok(Expr::Neg(Box::new(self.unary()?)))
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Result<Expr, ParseError> {
        let base = self.primary()?;
        self.space();
        if self.eat("^").is_some() {
            return self.written_power(base);
        }
        if self.peek().is_some_and(is_superscript) {
            return Ok(Expr::Pow(Box::new(base), self.superscript()?));
        }
        if self.peek() == Some('%') && self.s.get(self.at + 1).is_none_or(|c| !c.is_ascii_digit()) {
            self.at += 1;
            return Ok(Expr::Div(Box::new(base), Box::new(Expr::Number(Rational::from_int(100)))));
        }
        Ok(base)
    }

    /// An integer exponent stays polynomial; a written one with a variable
    /// becomes `Exp`. Constant non-integer exponents keep being refused, as
    /// they were before radicals and logarithms were added.
    fn written_power(&mut self, base: Expr) -> Result<Expr, ParseError> {
        self.space();
        let start = self.at;
        match self.exponent() {
            Ok(by) => Ok(Expr::Pow(Box::new(base), by)),
            Err(ParseError::NonIntegerPower) => {
                self.at = start;
                self.space();
                let exponent = match self.peek() {
                    Some('x' | '(') => self.primary()?,
                    _ => return Err(ParseError::NonIntegerPower),
                };
                if exponent.constant().is_some() {
                    return Err(ParseError::NonIntegerPower);
                }
                Ok(Expr::Exp(Box::new(base), Box::new(exponent)))
            }
            Err(e) => Err(e),
        }
    }

    fn primary(&mut self) -> Result<Expr, ParseError> {
        self.space();
        if self.eat("(").is_some() {
            let out = self.expr()?;
            self.space();
            if self.eat(")").is_none() {
                return Err(match self.peek() {
                    Some(c) => ParseError::Unexpected(c),
                    None => ParseError::UnexpectedEnd,
                });
            }
            return Ok(out);
        }
        if self.keyword("sqrt") {
            return Ok(Expr::Sqrt(Box::new(self.call_arg()?)));
        }
        if self.keyword("log") {
            if self.eat("_").is_none() {
                return Err(ParseError::UnsupportedVariable('l'));
            }
            let base = self.primary()?;
            return Ok(Expr::Log { base: Box::new(base), arg: Box::new(self.call_arg()?) });
        }
        if self.keyword("sin") {
            return Ok(Expr::Sin(Box::new(self.trig_arg()?)));
        }
        if self.keyword("cos") {
            return Ok(Expr::Cos(Box::new(self.trig_arg()?)));
        }
        if self.keyword("tan") {
            return Ok(Expr::Tan(Box::new(self.trig_arg()?)));
        }
        if self.keyword("sec") {
            return Ok(Expr::Sec(Box::new(self.trig_arg()?)));
        }
        if self.keyword("csc") {
            return Ok(Expr::Csc(Box::new(self.trig_arg()?)));
        }
        if self.keyword("cot") {
            return Ok(Expr::Cot(Box::new(self.trig_arg()?)));
        }
        if self.keyword("pi") {
            return Ok(Expr::Pi);
        }
        if self.eat("π").is_some() {
            return Ok(Expr::Pi);
        }
        if self.eat("\\").is_some() {
            if self.keyword("pi") {
                return Ok(Expr::Pi);
            }
            return Err(ParseError::Unexpected('\\'));
        }
        if self.eat("x").is_some() {
            self.saw_x = true;
            return Ok(Expr::X);
        }
        if self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.') {
            return self.number();
        }
        Err(match self.peek() {
            Some(c) if c.is_alphabetic() => {
                if self.saw_x { ParseError::MultipleVariables } else { ParseError::UnsupportedVariable(c) }
            }
            Some(c) => ParseError::Unexpected(c),
            None => ParseError::UnexpectedEnd,
        })
    }

    fn keyword(&mut self, word: &str) -> bool {
        if !self.word_at(word) {
            return false;
        }
        self.at += word.chars().count();
        true
    }

    fn word_at(&self, word: &str) -> bool {
        let chars: Vec<char> = word.chars().collect();
        if !self.s[self.at..].starts_with(&chars) {
            return false;
        }
        !self.s.get(self.at + chars.len()).is_some_and(|c| c.is_ascii_alphanumeric())
    }

    fn keyword_ci(&mut self, word: &str) -> bool {
        let chars: Vec<char> = word.chars().collect();
        if self.s.len() < self.at + chars.len() {
            return false;
        }
        let same = self.s[self.at..self.at + chars.len()]
            .iter()
            .zip(chars.iter())
            .all(|(left, right)| left.eq_ignore_ascii_case(right));
        if !same {
            return false;
        }
        if self
            .s
            .get(self.at + chars.len())
            .is_some_and(|c| c.is_ascii_alphanumeric())
        {
            return false;
        }
        self.at += chars.len();
        true
    }

    fn at_trig_name(&self) -> bool {
        ["sin", "cos", "tan", "sec", "csc", "cot"]
            .iter()
            .any(|name| self.word_at(name))
    }

    fn at_pi(&self) -> bool {
        self.word_at("pi")
            || self.peek() == Some('π')
            || (self.peek() == Some('\\')
                && self.s[self.at..].starts_with(&['\\', 'p', 'i'])
                && !self
                    .s
                    .get(self.at + 3)
                    .is_some_and(|c| c.is_ascii_alphanumeric()))
    }

    fn at_implicit_factor(&self) -> bool {
        self.peek().is_some_and(|c| c == 'x' || c == '(')
            || self.at_pi()
            || self.at_trig_name()
    }

    fn trig_arg(&mut self) -> Result<Expr, ParseError> {
        self.space();
        if self.eat("(").is_none() {
            return Err(match self.peek() {
                Some(c) => ParseError::Unexpected(c),
                None => ParseError::UnexpectedEnd,
            });
        }
        let value = self.expr()?;
        self.space();
        let unit = if self.eat("°").is_some()
            || self.keyword_ci("degrees")
            || self.keyword_ci("degree")
            || self.keyword_ci("deg")
        {
            Some(AngleUnit::Degrees)
        } else if self.keyword_ci("radians")
            || self.keyword_ci("radian")
            || self.keyword_ci("rad")
        {
            Some(AngleUnit::Radians)
        } else {
            None
        };
        self.space();
        if self.eat(")").is_none() {
            return Err(match self.peek() {
                Some(c) => ParseError::Unexpected(c),
                None => ParseError::UnexpectedEnd,
            });
        }
        Ok(match unit {
            Some(unit) => Expr::Angle(Box::new(value), unit),
            None => value,
        })
    }

    fn call_arg(&mut self) -> Result<Expr, ParseError> {
        self.space();
        if self.eat("(").is_none() {
            return Err(match self.peek() {
                Some(c) => ParseError::Unexpected(c),
                None => ParseError::UnexpectedEnd,
            });
        }
        let out = self.expr()?;
        self.space();
        if self.eat(")").is_none() {
            return Err(match self.peek() {
                Some(c) => ParseError::Unexpected(c),
                None => ParseError::UnexpectedEnd,
            });
        }
        Ok(out)
    }

    fn number(&mut self) -> Result<Expr, ParseError> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n.checked_mul(10).and_then(|v| v.checked_add(c as i128 - '0' as i128)).ok_or(ParseError::Overflow)?;
                    if dot {
                        d = d.checked_mul(10).ok_or(ParseError::Overflow)?;
                        places += 1;
                    }
                    digits += 1;
                    self.at += 1;
                }
                '.' if !dot => {
                    dot = true;
                    self.at += 1;
                }
                _ => break,
            }
        }
        if digits == 0 {
            return Err(ParseError::Unexpected('.'));
        }
        if dot && places == 0 {
            return Err(ParseError::Unexpected('.'));
        }
        Rational::new(n, d).map(Expr::Number).ok_or(ParseError::Overflow)
    }

    fn exponent(&mut self) -> Result<i32, ParseError> {
        self.space();
        let paren = self.eat("(").is_some();
        self.space();
        let sign = if self.eat("+").is_some() {
            1
        } else if self.eat("-−–").is_some() {
            -1
        } else {
            1
        };
        self.space();
        let mut n = 0i64;
        let mut any = false;
        while let Some(c) = self.peek() {
            let Some(v) = c.to_digit(10) else { break };
            n = n.checked_mul(10).and_then(|n| n.checked_add(v as i64)).ok_or(ParseError::PowerTooLarge)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(if self.peek().is_none() { ParseError::UnexpectedEnd } else { ParseError::NonIntegerPower });
        }
        // Only a character touching the exponent makes it non-integer. A
        // space can start implicit multiplication, as in `2^3 x`.
        let next = self.peek();
        self.space();
        if paren {
            if self.peek() != Some(')') {
                return Err(ParseError::NonIntegerPower);
            }
            self.at += 1;
        } else if next.is_some_and(|c| c == '.' || c == '(' || c == '^' || c.is_alphabetic()) {
            return Err(ParseError::NonIntegerPower);
        }
        i32::try_from(sign * n).map_err(|_| ParseError::PowerTooLarge)
    }

    fn superscript(&mut self) -> Result<i32, ParseError> {
        let mut n = 0i64;
        let mut any = false;
        while let Some(v) = self.peek().and_then(superscript_digit) {
            n = n.checked_mul(10).and_then(|n| n.checked_add(v as i64)).ok_or(ParseError::PowerTooLarge)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(ParseError::NonIntegerPower);
        }
        i32::try_from(n).map_err(|_| ParseError::PowerTooLarge)
    }
}

fn is_superscript(c: char) -> bool {
    superscript_digit(c).is_some()
}

fn superscript_digit(c: char) -> Option<u32> {
    Some(match c {
        '⁰' => 0,
        '¹' => 1,
        '²' => 2,
        '³' => 3,
        '⁴' => 4,
        '⁵' => 5,
        '⁶' => 6,
        '⁷' => 7,
        '⁸' => 8,
        '⁹' => 9,
        _ => return None,
    })
}

/// Whether a line starts with derivative notation. Malformed derivative lines
/// still count: they must be refused by the derivative lane rather than fall
/// through to an algebra lane that could judge them differently.
pub fn is_derivative(input: &str) -> bool {
    derivative_parts(input).is_some()
}

/// The derivative operator and the variable it differentiates with respect to.
/// Only the first derivative is admitted. `d/dx`, `(d/dx)`, `\frac{d}{dx}` and
/// the reader's `((d)/(dx))` form are the written spellings.
fn derivative_parts(input: &str) -> Option<(char, &str)> {
    let text = input.trim_start();
    for prefix in ["((d)/(dx))", "((d)/(d x))", "\\frac{d}{dx}", "\\frac{d}{d x}", "(d/dx)"] {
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

fn derivative_boundary(rest: &str) -> bool {
    rest.chars().next().is_none_or(|c| c.is_whitespace() || "([{=".contains(c))
}

fn derivative_parse_error(error: ParseError) -> StepError {
    match error {
        ParseError::UnsupportedVariable(_) | ParseError::MultipleVariables | ParseError::NonIntegerPower => {
            StepError::UnsupportedDerivative
        }
        _ => StepError::DerivativeForm,
    }
}

fn derivative_canon_error(error: CanonError) -> StepError {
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
    let expression = parse(body).map_err(derivative_parse_error)?;
    if expression.contains_trig() {
        let written = parse(right).map_err(derivative_parse_error)?;
        return trig_derivative_claim(&expression, &written);
    }
    if expression.has_special() {
        return Err(StepError::UnsupportedDerivative);
    }
    let written = parse(right).map_err(derivative_parse_error)?;
    if written.contains_trig() || written.has_special() {
        return Err(StepError::UnsupportedDerivative);
    }
    let function = RationalFunction::from_expr(&expression).map_err(derivative_canon_error)?;
    let claimed = RationalFunction::from_expr(&written).map_err(derivative_canon_error)?;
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
            evidence: DerivativeEvidence::Value { at, actual, claimed: shown },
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
    fn derivative(&self) -> Result<Self, CanonError> {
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

fn exact_value(function: &RationalFunction, at: Rational) -> Option<Rational> {
    let numerator = function.numerator.evaluate(at)?;
    let denominator = function.denominator.evaluate(at)?;
    if denominator.is_zero() {
        return None;
    }
    numerator.over(denominator)
}

fn domain_restrictions(function: &RationalFunction) -> Vec<&Polynomial> {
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
fn derivative_domain(function: &RationalFunction) -> DerivativeDomain {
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
fn derivative_missing_domain(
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
fn covers_real_roots(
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

#[cfg(test)]
mod tests {
    use super::*;

    fn n(n: i128, d: i128) -> Expr {
        Expr::Number(Rational::new(n, d).unwrap())
    }
    fn x() -> Expr {
        Expr::X
    }
    fn add(a: Expr, b: Expr) -> Expr {
        Expr::Add(Box::new(a), Box::new(b))
    }
    fn sub(a: Expr, b: Expr) -> Expr {
        Expr::Sub(Box::new(a), Box::new(b))
    }
    fn mul(a: Expr, b: Expr) -> Expr {
        Expr::Mul(Box::new(a), Box::new(b))
    }
    fn pow(a: Expr, by: i32) -> Expr {
        Expr::Pow(Box::new(a), by)
    }
    fn value(s: &str) -> Rational {
        parse(s).unwrap().constant().unwrap()
    }

    #[test]
    fn exact_fractions_and_decimals() {
        assert_eq!(value("1/2 + 1/3"), Rational::new(5, 6).unwrap());
        assert_eq!(value("1.5"), Rational::new(3, 2).unwrap());
        assert_eq!(value(".25"), Rational::new(1, 4).unwrap());
        assert_eq!(value("0.125 + 0.875"), Rational::ONE);
        assert_eq!(value("2.5 × 4"), Rational::from_int(10));
        assert_eq!(value("1 ÷ 8"), Rational::new(1, 8).unwrap());
        assert_eq!(parse("3/4").unwrap().constant(), parse("0.75").unwrap().constant());
    }

    #[test]
    fn precedence_parentheses_and_left_associativity() {
        assert_eq!(value("2 + 3 * 4"), Rational::from_int(14));
        assert_eq!(value("(2 + 3) * 4"), Rational::from_int(20));
        assert_eq!(value("8 / 4 / 2"), Rational::ONE);
        assert_eq!(value("2 - 3 - 4"), Rational::from_int(-5));
        assert_eq!(value("2 + 3 × (4 − 1)"), Rational::from_int(11));
    }

    #[test]
    fn unary_minus_binds_outside_powers() {
        assert_eq!(value("-2^2"), Rational::from_int(-4));
        assert_eq!(value("(-2)^2"), Rational::from_int(4));
        assert_eq!(value("2^-2"), Rational::new(1, 4).unwrap());
        assert_eq!(value("--3"), Rational::from_int(3));
    }

    #[test]
    fn implicit_multiplication() {
        assert_eq!(parse("2x"), Ok(mul(n(2, 1), x())));
        assert_eq!(parse("2(x+1)"), Ok(mul(n(2, 1), add(x(), n(1, 1)))));
        assert_eq!(parse("x(x+1)"), Ok(mul(x(), add(x(), n(1, 1)))));
        assert_eq!(parse("(x+1)(x-2)"), Ok(mul(add(x(), n(1, 1)), sub(x(), n(2, 1)))));
    }

    #[test]
    fn superscript_and_caret_powers() {
        assert_eq!(parse("x^2"), Ok(pow(x(), 2)));
        assert_eq!(parse("x²"), Ok(pow(x(), 2)));
        assert_eq!(parse("x³"), Ok(pow(x(), 3)));
        assert_eq!(parse("x¹²"), Ok(pow(x(), 12)));
        assert_eq!(value("2^3"), Rational::from_int(8));
        assert_eq!(value("2²"), Rational::from_int(4));
        assert!(matches!(parse("(x+1)^2"), Ok(Expr::Pow(..))));
    }

    #[test]
    fn non_integer_powers_fail_closed() {
        assert_eq!(parse("x^0.5"), Err(ParseError::NonIntegerPower));
        assert_eq!(parse("x^(1/2)"), Err(ParseError::NonIntegerPower));
        assert_eq!(parse("x^y"), Err(ParseError::NonIntegerPower));
        assert_eq!(parse("x^2x"), Err(ParseError::NonIntegerPower));
    }

    #[test]
    fn division_by_zero_fails_closed() {
        assert_eq!(parse("1/0"), Err(ParseError::DivisionByZero));
        assert_eq!(parse("x/(2-2)"), Err(ParseError::DivisionByZero));
    }

    #[test]
    fn unsupported_input_is_named() {
        assert_eq!(parse(""), Err(ParseError::Empty));
        assert_eq!(parse("2+"), Err(ParseError::UnexpectedEnd));
        assert_eq!(parse("2 3"), Err(ParseError::Unexpected('3')));
        assert_eq!(parse("2."), Err(ParseError::Unexpected('.')));
        assert_eq!(parse("x+y"), Err(ParseError::MultipleVariables));
        assert_eq!(parse("x*y"), Err(ParseError::MultipleVariables));
        assert_eq!(parse("y"), Err(ParseError::UnsupportedVariable('y')));
        assert_eq!(parse("2%3"), Err(ParseError::Unexpected('%')));
        assert_eq!(parse("x=3"), Err(ParseError::Unexpected('=')));
    }

    #[test]
    fn overflow_and_depth_fail_closed() {
        assert_eq!(parse("170141183460469231731687303715884105728"), Err(ParseError::Overflow));
        assert_eq!(parse(&format!("{}x", "9".repeat(60))), Err(ParseError::Overflow));
        let deep = "(".repeat(100) + "x" + &")".repeat(100);
        assert_eq!(parse(&deep), Err(ParseError::TooDeep));
        assert_eq!(parse("x^999999999999999999999"), Err(ParseError::PowerTooLarge));
        assert_eq!(Rational::from_int(i128::MAX).plus(Rational::ONE), None);
        assert_eq!(Rational::from_int(1).over(Rational::ZERO), None);
    }

    #[test]
    fn whitespace_and_operator_spellings() {
        assert_eq!(value(" 2 × ( 3 − 1 ) ÷ 2 "), Rational::from_int(2));
        assert_eq!(parse("x² − 9"), Ok(sub(pow(x(), 2), n(9, 1))));
    }

    fn poly(s: &str) -> Polynomial {
        Polynomial::from_expr(&parse(s).unwrap()).unwrap()
    }
    fn same(a: &str, b: &str) -> bool {
        equivalent(&parse(a).unwrap(), &parse(b).unwrap()).unwrap()
    }
    fn canonical(s: &str) -> Result<Polynomial, CanonError> {
        Polynomial::from_expr(&parse(s).unwrap())
    }

    #[test]
    fn expands_and_collects_like_terms() {
        let p = poly("2(x+3)");
        assert_eq!(p.coeff(0), Rational::from_int(6));
        assert_eq!(p.coeff(1), Rational::from_int(2));
        assert_eq!(p.degree(), Some(1));
        assert_eq!(p, poly("2x + 6"));
        assert_eq!(p, poly("6 + 2x"));
        assert_eq!(p, poly(" 2 · ( x + 3 ) "));
        assert!(same("(x+2)(x-2)", "x^2 - 4"));
        assert!(same("x² − 9", "(x-3)(x+3)"));
        assert!(same("3x + 2x", "5x"));
        assert!(same("x/2 + 1/2", "(x+1)/2"));
        assert!(same("x/(2+3)", "x/5"));
        assert!(same("(2+3)x", "5x"));
        assert!(same("2^3 x", "8x"));
        assert!(same("x^0", "1"));
    }

    #[test]
    fn different_polynomials_are_not_equal() {
        assert!(!same("2x+3", "2x+4"));
        assert!(!same("x^2", "x"));
        assert!(!same("(x+1)^2", "x^2+1"));
        assert!(!same("x/2", "x"));
    }

    #[test]
    fn linear_steps_compare_exact_solution_sets() {
        assert_eq!(check_step("2x+6=14", "2x=8"), Step::Right);
        assert_eq!(check_step("2x=8", "x=4"), Step::Right);
        assert_eq!(check_step("2x+6=14", "x=4"), Step::Right);
        assert_eq!(check_step("4=x", "x=4"), Step::Right);
        assert_eq!(check_step("x=4", "2x=8"), Step::Right);
    }

    #[test]
    fn polynomial_rewrites_are_exact_identities() {
        assert_eq!(check_step("(x+1)(x-1)", "x^2-1"), Step::Right);
        assert_eq!(check_step("x^2-1", "(x-1)(x+1)"), Step::Right);
        assert_eq!(check_step("(x+1)^2", "x^2+2x+1"), Step::Right);
        assert_eq!(check_step("3x+2x", "5x"), Step::Right);
        assert_eq!(
            check_step("x^2-1", "x^2+1"),
            Step::Wrong { counterexample: Counterexample::identity(Rational::from_int(0)) }
        );
        assert_eq!(
            check_step("(x+1)^2", "x^2+1"),
            Step::Wrong { counterexample: Counterexample::identity(Rational::from_int(1)) }
        );
    }

    #[test]
    fn rational_rewrites_preserve_written_exclusions() {
        assert_eq!(check_step("1/x", "x/x^2"), Step::Right);
        assert_eq!(check_step("1/x + 1/(x+1)", "(2x+1)/(x(x+1))"), Step::Right);
        assert_eq!(
            check_step("(x^2-1)/(x-1)", "x+1"),
            Step::Wrong { counterexample: Counterexample::domain(Rational::from_int(1)) }
        );
        assert_eq!(
            check_step("x^2/x", "x"),
            Step::Wrong { counterexample: Counterexample::domain(Rational::from_int(0)) }
        );
        // A difference whose only points are irrational cannot be named exactly.
        assert_eq!(
            check_step("(x^2-2)/(x^2-2)", "1 + 0x"),
            Step::Unsupported(StepError::NoRationalRoots)
        );
        // A bare constant is not an identity line; the step stays grey.
        assert_eq!(check_step("x/x", "1"), Step::Unsupported(StepError::MixedForms));
    }

    #[test]
    fn identity_lines_stay_out_of_the_relation_lanes() {
        assert!(matches!(check_step("x^2-1", "x^2=1"), Step::Unsupported(StepError::MixedForms)));
        assert!(matches!(check_step("x^2=1", "x^2-1"), Step::Unsupported(StepError::MixedForms)));
        assert_eq!(check_step("x^2-1", "x^2-1"), Step::Right);
        assert!(matches!(check_step("sqrt(x^2)", "x"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^x", "x^2"), Step::Unsupported(_)));
    }

    #[test]
    fn wrong_steps_come_with_exact_counterexamples() {
        assert_eq!(
            check_step("2(x+3)=14", "2x+3=14"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(4)) }
        );
        assert_eq!(
            check_step("2x+6=14", "2x=14"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(4)) }
        );
        assert_eq!(check_step("x=4", "x=5"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(4)) });
        assert_eq!(
            check_step("3x=2", "x=0.6"),
            Step::Wrong { counterexample: Counterexample::x(Rational::new(2, 3).unwrap()) }
        );
    }

    #[test]
    fn quadratic_solution_sets_are_compared_exactly() {
        assert_eq!(check_step("x^2-5x+6=0", "(x-2)(x-3)=0"), Step::Right);
        assert_eq!(check_step("(x-2)(x-3)=0", "x^2-5x+6=0"), Step::Right);
        assert_eq!(check_step("x^2-5x+6=0", "6-5x+x^2=0"), Step::Right);
        assert_eq!(check_step("x^2-5x+6=0", "-x^2+5x-6=0"), Step::Right);
        assert_eq!(check_step("(x-2)^2=0", "x=2"), Step::Right);
        assert_eq!(check_step("x^2=0", "x=0"), Step::Right);
        assert_eq!(check_step("4x^2-4x+1=0", "(2x-1)^2=0"), Step::Right);
        assert_eq!(check_step("2x^2-3x+1=0", "(2x-1)(x-1)=0"), Step::Right);
        assert_eq!(check_step("0.5x^2-1.5x+1=0", "(x-1)(x-2)=0"), Step::Right);
    }

    #[test]
    fn lost_or_added_quadratic_roots_are_wrong_with_exact_evidence() {
        assert_eq!(check_step("x^2=9", "x=3"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(-3)) });
        assert_eq!(check_step("x^2=9", "x=-3"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) });
        assert_eq!(check_step("x^2-5x+6=0", "x=2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) });
        assert_eq!(check_step("x=3", "x^2=9"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(-3)) });
    }

    #[test]
    fn exact_numeric_rewrites_compare_values() {
        assert_eq!(check_step("1/2 + 1/4 = 3/4", "3/4 = 0.75"), Step::Right);
        assert_eq!(check_step("1/2 + 1/4 = 2/4 + 1/4", "2/4 + 1/4 = 3/4"), Step::Right);
        assert_eq!(check_step("50% = 1/2", "1/2 = 0.5"), Step::Right);
        assert_eq!(check_step("12.5% = 1/8", "1/8 = 0.125"), Step::Right);
        assert_eq!(check_step("2:3 = 4:6", "4:6 = 6:9"), Step::Right);
        assert_eq!(check_step("4/6 = 2/3", "2/3 = 4/6"), Step::Right);
        assert_eq!(check_step("1/2 = 0.5", "1/2 = 0.6"), Step::Wrong { counterexample: Counterexample::numbers(Rational::new(1, 2).unwrap(), Rational::new(3, 5).unwrap()) });
        assert_eq!(check_step("3/4 = 0.75", "3/4 = 0.7"), Step::Wrong { counterexample: Counterexample::numbers(Rational::new(3, 4).unwrap(), Rational::new(7, 10).unwrap()) });
        assert_eq!(check_step("2:3 = 4:6", "2:3 = 5:7"), Step::Wrong { counterexample: Counterexample::numbers(Rational::new(2, 3).unwrap(), Rational::new(5, 7).unwrap()) });
        assert!(matches!(check_step("1/2 = 0.6", "2/2 = 3"), Step::Wrong { .. }));
    }

    #[test]
    fn rounded_numeric_claims_need_explicit_precision() {
        assert_eq!(check_step("1/3 ≈ 0.333", "1/3 ≈ 0.333"), Step::Right);
        assert_eq!(check_step("1/8 ≈ 0.13", "1/8 ≈ 0.13"), Step::Right);
        assert_eq!(check_step("1/3 ≈ 0.334", "1/3 ≈ 0.334"), Step::Wrong { counterexample: Counterexample::numbers(Rational::new(1, 3).unwrap(), Rational::new(167, 500).unwrap()) });
        assert_eq!(check_step("1/3 ≈ 1/3", "1/3 ≈ 1/3"), Step::Unsupported(StepError::UnclearPrecision));
        assert_eq!(check_step("1/3 ≈ 0.333", "333/1000 = 0.333"), Step::Unsupported(StepError::ApproximateContext));
        assert_eq!(check_step("0^0 = 1", "0^0 = 1"), Step::Unsupported(StepError::Undefined));
        assert!(matches!(check_step("1/0 = 2", "1/0 = 2"), Step::Unsupported(_)));
    }

    #[test]
    fn unsupported_steps_stay_unsupported() {
        assert_eq!(check_step("x^3=8", "x=2"), Step::Right);
        assert_eq!(
            check_step("x^2=2", "x=1.414"),
            Step::Wrong { counterexample: Counterexample::x(Rational::new(707, 500).unwrap()) }
        );
        assert_eq!(check_step("x^2+1=0", "x=1"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(1)) });
        assert_eq!(check_step("1/x=2", "x=1/2"), Step::Right);
        assert_eq!(check_step("0=0", "0=0"), Step::Right);
        // An expression and an equation are different written claims.
        assert_eq!(check_step("2x+3", "2x=4"), Step::Unsupported(StepError::MixedForms));
        assert_eq!(check_step("2x+3", "2x+3"), Step::Right);
        assert_eq!(check_step("x==3", "x=3"), Step::Unsupported(StepError::ManyEquals));
        assert_eq!(check_step("x=", "x=3"), Step::Unsupported(StepError::EmptySide));
        assert_eq!(check_step("x+y=3", "x=3"), Step::Unsupported(StepError::VariableMismatch));
        assert_eq!(check_step("x^0.5=2", "x=2"), Step::Unsupported(StepError::Parse(ParseError::NonIntegerPower)));
        assert_eq!(check_step("x^17=0", "x=0"), Step::Unsupported(StepError::Canon(CanonError::DegreeTooLarge)));
    }

    #[test]
    fn linear_inequalities_compare_exact_intervals() {
        assert_eq!(check_step("2x+3<7", "2x<4"), Step::Right);
        assert_eq!(check_step("2x<4", "x<2"), Step::Right);
        assert_eq!(check_step("x<2", "x<3"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) });
        assert_eq!(check_step("x<2", "x<=2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) });
        assert_eq!(check_step("x<=2", "x<2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) });
        assert_eq!(check_step("x>2", "x>=2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) });
        assert_eq!(check_step("x>=2", "x>2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) });
    }

    #[test]
    fn chained_and_disjunctive_inequalities_compare_exact_intervals() {
        assert_eq!(check_step("1<x<3", "1<x<3"), Step::Right);
        assert_eq!(check_step("1<x<3", "1<x<=3"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) });
        assert_eq!(check_step("1<x<3", "x<3"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(1)) });
        assert_eq!(check_step("x<1 or x>3", "(x-1)(x-3)>0"), Step::Right);
        assert_eq!(
            check_step("x<1 or x>3", "x<1 or x>=3"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) }
        );
        assert_eq!(check_step("x<1 or x>3", "x>3 or x<1"), Step::Right);
    }

    #[test]
    fn polynomial_inequalities_compare_exact_intervals() {
        assert_eq!(check_step("x^2<4", "(x-2)(x+2)<0"), Step::Right);
        assert_eq!(check_step("x^2<=4", "-2<=x<=2"), Step::Right);
        assert_eq!(check_step("x^2>4", "x<-2 or x>2"), Step::Right);
        assert_eq!(check_step("x^2>=4", "x<=-2 or x>=2"), Step::Right);
        assert_eq!(check_step("-x^2+4>0", "-2<x<2"), Step::Right);
        assert_eq!(check_step("-x^2+4<0", "x<-2 or x>2"), Step::Right);
        assert_eq!(check_step("x^3-4x<=0", "x<=-2 or 0<=x<=2"), Step::Right);
        assert_eq!(check_step("x^2<4", "x<2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(-2)) });
        assert_eq!(check_step("x^2<=4", "x<2"), Step::Wrong { counterexample: Counterexample::x(Rational::from_int(2)) });
        assert_eq!(check_step("x^2<=0", "x^2<0"), Step::Wrong { counterexample: Counterexample::x(Rational::ZERO) });
        assert_eq!(check_step("(x-1)^2>0", "x<1 or x>1"), Step::Right);
        assert_eq!(check_step("(x-1)^2<=0", "1<=x<=1"), Step::Right);
        assert_eq!(check_step("(x-1)^2>=0", "0=0"), Step::Unsupported(StepError::MixedRelations));
        assert_eq!(check_step("x^2+1>0", "0<1"), Step::Right);
        assert_eq!(check_step("x^2+1<0", "0>1"), Step::Right);
    }

    #[test]
    fn inexact_or_mixed_inequalities_stay_grey() {
        assert_eq!(check_step("x<1", "x=1"), Step::Unsupported(StepError::MixedRelations));
        assert_eq!(check_step("x^2<2", "x<2"), Step::Unsupported(StepError::NoRationalBoundary));
        assert_eq!(check_step("1/(x-1)<0", "x>1"), Step::Unsupported(StepError::Canon(CanonError::DivisorHasVariable)));
        assert!(matches!(check_step("sin(x)<0", "x<0"), Step::Unsupported(_)));
        assert!(matches!(check_step("x<1 and x>0", "0<x<1"), Step::Unsupported(_)));
        assert!(matches!(check_step("x^0<=1", "0<=0"), Step::Unsupported(_)));
    }

    #[test]
    fn radical_equations_filter_extraneous_roots() {
        assert_eq!(check_step("sqrt(x+1)=x-1", "x=3"), Step::Right);
        assert_eq!(
            check_step("sqrt(x+1)=x-1", "x=0"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) }
        );
        assert_eq!(check_step("sqrt(x)=x", "x=0 or x=1"), Step::Right);
        assert_eq!(check_step("sqrt(x)=-1", "0=1"), Step::Right);
        assert_eq!(check_step("sqrt(x)=sqrt(x-1)", "0=1"), Step::Right);
        assert_eq!(check_step("sqrt(x+1)=sqrt(2x-1)", "x=2"), Step::Right);
        assert_eq!(check_step("sqrt(x)=sqrt(2)", "x=2"), Step::Right);
        assert_eq!(check_step("sqrt(4)=2", "0=0"), Step::Right);
        assert_eq!(check_step("sqrt(4)=-2", "0=1"), Step::Right);
    }

    #[test]
    fn radical_domains_and_irrational_solutions_stay_grey() {
        assert!(matches!(check_step("sqrt(x)=x-1", "x=3"), Step::Unsupported(_)));
        assert!(matches!(check_step("sqrt(2)=x", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("sqrt(x^2)=x", "x=1"), Step::Unsupported(_)));
        assert!(matches!(check_step("sqrt(x)+1=2", "x=1"), Step::Unsupported(_)));
        assert!(matches!(check_step("sqrt(-1)=x", "x=0"), Step::Unsupported(_)));
        assert!(matches!(check_step("sqrt(x^0)=1", "0=0"), Step::Unsupported(_)));
    }

    #[test]
    fn exponential_equations_are_exact_and_bounded() {
        assert_eq!(check_step("2^x=8", "x=3"), Step::Right);
        assert_eq!(check_step("2^(x+1)=8", "x=2"), Step::Right);
        assert_eq!(check_step("4^x=8", "x=3/2"), Step::Right);
        assert_eq!(check_step("(1/2)^x=8", "x=-3"), Step::Right);
        assert_eq!(check_step("2^x=1/8", "x=-3"), Step::Right);
        assert_eq!(check_step("2^x=-1", "0=1"), Step::Right);
        assert_eq!(
            check_step("2^x=8", "x=4"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) }
        );
        assert!(matches!(check_step("2^x=3", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("1^x=1", "x=0"), Step::Unsupported(_)));
        assert!(matches!(check_step("(-2)^x=4", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^(x^2)=4", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^(x^0)=2", "0=0"), Step::Unsupported(_)));
    }

    #[test]
    fn exponential_syntax_does_not_pull_outer_terms_into_the_exponent() {
        assert!(matches!(check_step("2^x+1=8", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^(x+1)+1=8", "x=3/2"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^x-1=3", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^x/2=2", "x=2"), Step::Unsupported(_)));
        assert_eq!(check_step("2^(x+1)=8", "x=2"), Step::Right);
        assert_eq!(check_step("2^x=8", "x=3"), Step::Right);
    }

    #[test]
    fn special_equations_do_not_treat_zero_to_zero_as_one() {
        assert!(matches!(check_step("sqrt(0^0)=x", "x=1"), Step::Unsupported(_)));
        assert!(matches!(check_step("2^(x+0^0)=8", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("log_2(0^0)=0", "0=0"), Step::Unsupported(_)));
        assert_eq!(check_step("sqrt(2^0)=x", "x=1"), Step::Right);
    }

    #[test]
    fn logarithmic_equations_respect_domains_and_exact_powers() {
        assert_eq!(check_step("log_2(x)=3", "x=8"), Step::Right);
        assert_eq!(check_step("log_2(x+1)=3", "x=7"), Step::Right);
        assert_eq!(check_step("log_2(x)=-1", "x=1/2"), Step::Right);
        assert_eq!(check_step("log_2(x^2)=4", "x=-4 or x=4"), Step::Right);
        assert_eq!(check_step("log_2(8)=x", "x=3"), Step::Right);
        assert_eq!(check_step("log_2(4)=3", "0=1"), Step::Right);
        assert_eq!(check_step("log_2(8)=3", "0=0"), Step::Right);
        assert_eq!(check_step("log_2(x)=log_2(x^2)", "x=1"), Step::Right);
        assert_eq!(
            check_step("log_2(x)=3", "x=9"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(8)) }
        );
        assert!(matches!(check_step("log_2(x)=1/2", "x=1"), Step::Unsupported(_)));
        assert!(matches!(check_step("log_2(x^2)=3", "x=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("log_2(0)=x", "x=0"), Step::Unsupported(_)));
        assert!(matches!(check_step("log_1(x)=0", "x=1"), Step::Unsupported(_)));
        assert!(matches!(check_step("log_2(x^0)=0", "0=0"), Step::Unsupported(_)));
    }

    #[test]
    fn small_linear_systems_compare_exact_solution_sets() {
        assert_eq!(check_step("x+y=3 and x-y=1", "x=2 and y=1"), Step::Right);
        assert_eq!(check_step("x+y=3", "y=3-x"), Step::Right);
        assert_eq!(check_step("x+y=3", "2x+2y=6"), Step::Right);
        assert_eq!(
            check_step("x+y+z=6 and x-y=0 and z=2", "x=2 and y=2 and z=2"),
            Step::Right
        );
        assert_eq!(check_step("x+y+z=6", "x=6-y-z"), Step::Right);
        assert_eq!(check_step("2y=4", "y=2"), Step::Right);
        assert_eq!(check_step("x+y=3 and x+y=4", "0=1"), Step::Right);
        assert_eq!(
            check_step("x+y=3 and x+y=4 and x-y=1 and x-y=2", "0=1"),
            Step::Right
        );
    }

    #[test]
    fn linear_system_differences_carry_exact_points() {
        assert_eq!(
            check_step("x+y=3 and x-y=1", "x=2 and y=2"),
            Step::Wrong {
                counterexample: Counterexample::point(vec![
                    ('x', Rational::from_int(2)),
                    ('y', Rational::from_int(1)),
                ]),
            }
        );
        assert_eq!(
            check_step("x+y=3", "x=2 and y=1"),
            Step::Wrong {
                counterexample: Counterexample::point(vec![
                    ('x', Rational::from_int(3)),
                    ('y', Rational::ZERO),
                ]),
            }
        );
        assert_eq!(
            check_step("x+y=3 and x+y=4", "x=2 and y=1"),
            Step::Wrong {
                counterexample: Counterexample::point(vec![
                    ('x', Rational::from_int(2)),
                    ('y', Rational::from_int(1)),
                ]),
            }
        );
    }

    #[test]
    fn unsupported_linear_system_shapes_stay_grey() {
        assert_eq!(
            check_step("x+y=3", "x=3"),
            Step::Unsupported(StepError::VariableMismatch)
        );
        assert!(matches!(check_step("x+y=3", "xy=1"), Step::Unsupported(_)));
        assert!(matches!(check_step("x+y=3", "x/y=2"), Step::Unsupported(_)));
        assert!(matches!(check_step("x+y=3", "x+y<4"), Step::Unsupported(_)));
        assert!(matches!(
            check_step("x+y=3", "x+y=3 and x+y=4 and x+y=5 and x+y=6 and x+y=7"),
            Step::Unsupported(_)
        ));
        assert!(matches!(check_step("x+y+z+w=4", "x=1"), Step::Unsupported(_)));
    }

    #[test]
    fn cubic_and_real_only_solution_sets_compare_exactly() {
        assert_eq!(check_step("(x-1)(x-2)(x-3)=0", "x^3-6x^2+11x-6=0"), Step::Right);
        assert_eq!(check_step("x^3=8", "x=2"), Step::Right);
        assert_eq!(check_step("x^2+1=0", "x^2+2=0"), Step::Right);
    }

    #[test]
    fn repeated_roots_and_unions_compare_exactly() {
        assert_eq!(check_step("x=2 or x=3", "(x-2)(x-3)=0"), Step::Right);
        assert_eq!(
            check_step("x=2 or x=3", "x=2"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(3)) }
        );
        assert_eq!(check_step("(x-2)^2 * (x-3)=0", "(x-2)(x-3)=0"), Step::Right);
    }

    #[test]
    fn written_domains_survive_cancellation() {
        assert_eq!(check_step("x/x=1", "1=1"), Step::Wrong { counterexample: Counterexample::x(Rational::ZERO) });
        assert_eq!(check_step("1/(1/x)=x", "x=x"), Step::Wrong { counterexample: Counterexample::x(Rational::ZERO) });
        assert_eq!(
            check_step("(x^2-1)/(x-1)=2", "x=1"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(1)) }
        );
    }

    #[test]
    fn no_rational_witness_stays_grey_and_large_linears_are_exact() {
        assert_eq!(check_step("x^2=2", "x^2=3"), Step::Unsupported(StepError::NoCounterexample));
        assert_eq!(
            check_step("x=4294967296", "x=4294967297"),
            Step::Wrong { counterexample: Counterexample::x(Rational::from_int(4294967296)) }
        );
    }

    fn finite(n: i128, d: i128) -> LimitValue {
        LimitValue::Finite(Rational::new(n, d).unwrap())
    }

    fn actual(line: &str) -> LimitClaim {
        limit_claim(line).unwrap()
    }

    #[test]
    fn limit_claims_use_exact_substitution_and_report_continuity() {
        let claim = actual("lim_{x->2} (3x+1) = 7");
        assert_eq!(claim.actual, finite(7, 1));
        assert!(claim.holds());
        assert_eq!(claim.continuity, Continuity::ContinuousAt(Rational::from_int(2)));
        assert!(actual("lim x->2 (3x+1) = 7").holds());
        assert!(!actual("lim_{x->2} (3x+1) = 8").holds());
        assert_eq!(actual("lim_{x->-1} (x^2+3)/(x+2) = 4").actual, finite(4, 1));
        assert_eq!(actual("lim_{x->2} (x^2+1)/(x-1) = 5").actual, finite(5, 1));
        assert!(actual("lim_{x->2+} (3x+1) = 7").holds());
        assert!(!actual("lim_{x->2} 1/(x-2)^2 = DNE").holds());
        assert!(!actual("lim_{x->inf} 1/x = DNE").holds());
    }

    #[test]
    fn removable_holes_have_a_limit_without_continuity() {
        let claim = actual("lim_{x->1} (x^2-1)/(x-1) = 2");
        assert_eq!(claim.actual, finite(2, 1));
        assert!(claim.holds());
        assert_eq!(claim.continuity, Continuity::NotContinuousAt(Rational::from_int(1)));

        let claim = actual("lim_{x->0} x/x = 1");
        assert_eq!(claim.actual, finite(1, 1));
        assert_eq!(claim.continuity, Continuity::NotContinuousAt(Rational::ZERO));

        let claim = actual("lim_{x->0} x^0 = 1");
        assert_eq!(claim.actual, finite(1, 1));
        assert_eq!(claim.continuity, Continuity::NotContinuousAt(Rational::ZERO));
    }

    #[test]
    fn one_sided_limits_and_poles_keep_their_exact_sign_and_order() {
        assert_eq!(actual("lim_{x->2} 1/(x-2)^2 = inf").actual, LimitValue::PositiveInfinity);
        assert_eq!(actual("lim_{x->2} -1/(x-2)^2 = -inf").actual, LimitValue::NegativeInfinity);
        assert_eq!(actual("lim_{x->2} 1/(x-2) = DNE").actual, LimitValue::DoesNotExist);
        assert_eq!(actual("lim_{x->2+} 1/(x-2) = inf").actual, LimitValue::PositiveInfinity);
        assert_eq!(actual("lim_{x->2-} 1/(x-2) = -inf").actual, LimitValue::NegativeInfinity);
        assert!(!actual("lim_{x->2} 1/(x-2) = inf").holds());
        assert_eq!(
            actual("lim_{x->2} (x-2)^2/(x-2)^3 = DNE").actual,
            LimitValue::DoesNotExist
        );
        assert_eq!(
            actual("lim_{x->2+} (x-2)^2/(x-2)^3 = inf").actual,
            LimitValue::PositiveInfinity
        );
        assert_eq!(
            actual("lim_{x->2+} -1/(x-2) = -inf").actual,
            LimitValue::NegativeInfinity
        );
        assert_eq!(
            actual("lim_{x->2-} -1/(x-2) = inf").actual,
            LimitValue::PositiveInfinity
        );
        assert_eq!(actual("lim_{x->2} (x-2)^3/(x-2)^2 = 0").actual, finite(0, 1));
        assert_eq!(actual("lim_{x->2} 0/(x-2) = 0").actual, finite(0, 1));
        assert_eq!(
            actual("lim_{x->2} 0/(x-2) = 0").continuity,
            Continuity::NotContinuousAt(Rational::from_int(2))
        );
    }

    #[test]
    fn limits_at_infinity_compare_degrees_and_leading_terms() {
        assert_eq!(actual("lim_{x->inf} 1/x = 0").actual, finite(0, 1));
        assert_eq!(actual("lim_{x->inf} (2x^2+1)/(x^2-3) = 2").actual, finite(2, 1));
        assert_eq!(actual("lim_{x->inf} (x+1)/(2x-3) = 1/2").actual, Rational::new(1, 2).map(LimitValue::Finite).unwrap());
        assert_eq!(actual("lim_{x->inf} (x^3+1)/x^2 = inf").actual, LimitValue::PositiveInfinity);
        assert_eq!(actual("lim_{x->-inf} x^3 = -inf").actual, LimitValue::NegativeInfinity);
        assert_eq!(actual("lim_{x->-inf} x^2 = inf").actual, LimitValue::PositiveInfinity);
        assert_eq!(actual("lim_{x->-inf} (x^3+1)/x^2 = -inf").actual, LimitValue::NegativeInfinity);
        assert_eq!(actual("lim_{x->inf} 1/x = 0").continuity, Continuity::AtInfinity);
        assert_eq!(actual("lim_{x->inf} 5 = 5").actual, finite(5, 1));
        assert_eq!(actual("lim_{x->-inf} -x^3 = inf").actual, LimitValue::PositiveInfinity);
        assert_eq!(actual("lim_{x->inf} 1/x = DNE").actual, finite(0, 1));
    }

    #[test]
    fn the_documented_special_limit_needs_its_exact_preconditions() {
        let claim = actual("lim_{x->0} sin(x)/x = 1");
        assert_eq!(claim.actual, finite(1, 1));
        assert!(claim.holds());
        assert_eq!(claim.continuity, Continuity::NotContinuousAt(Rational::ZERO));
        assert!(actual("lim_{x->0} sin x / x = 1").holds());
        assert!(!actual("lim_{x->0} sin(x)/x = 0").holds());
        assert_eq!(limit_claim("lim_{x->0} sin(2x)/x = 2"), Err(StepError::UnsupportedLimit));
        assert_eq!(limit_claim("lim_{x->0} cos(x) = 1"), Err(StepError::UnsupportedLimit));
        assert_eq!(limit_claim("lim_{x->1} sqrt(x) = 1"), Err(StepError::UnsupportedLimit));
    }

    #[test]
    fn unsupported_limit_shapes_stay_grey() {
        assert_eq!(limit_claim("lim_{x->pi} x = 0"), Err(StepError::LimitPoint));
        assert_eq!(limit_claim("lim_{t->1} t = 1"), Err(StepError::LimitVariable));
        assert_eq!(limit_claim("lim_{x->1} (x+1) ="), Err(StepError::LimitForm));
        assert_eq!(limit_claim("lim_{x->1} (x+1) = 2 = 3"), Err(StepError::LimitForm));
        assert_eq!(limit_claim("lim_{x->1} (x+1) = 2x"), Err(StepError::LimitValue));
        assert_eq!(limit_claim("lim_{x->inf+} x = inf"), Err(StepError::LimitPoint));
        assert_eq!(limit_claim("lim_{x->1} 0/0 = 0"), Err(StepError::UnsupportedLimit));
        assert_eq!(limit_claim("lim_{x->1} (x+1) < 2"), Err(StepError::LimitForm));
    }

    #[test]
    fn limit_claims_do_not_share_a_lane_with_algebra() {
        assert_eq!(
            check_step("2x+6=14", "lim_{x->1} (x+1) = 2"),
            Step::Right
        );
        assert_eq!(
            check_step("lim_{x->1} (x+1) = 2", "2x=8"),
            Step::Unsupported(StepError::MixedForms)
        );
        assert_eq!(
            check_step("lim_{x->1} (x+1) = 2", "lim_{x->1} (x+1) = 3"),
            Step::Wrong {
                counterexample: Counterexample::limit(
                    finite(2, 1),
                    finite(3, 1),
                    Continuity::ContinuousAt(Rational::from_int(1)),
                ),
            }
        );
    }

    #[test]
    fn derivative_claims_follow_the_exact_power_product_and_quotient_rules() {
        let right = |line: &str, domain: DerivativeDomain| {
            assert_eq!(derivative_claim(line), Ok(DerivativeCheck::Right { domain }), "{line}");
        };
        right("d/dx (x^2+1) = 2x", DerivativeDomain::AllReals);
        right("d/dx(x^3) = 3x^2", DerivativeDomain::AllReals);
        right("d/dx x^2 = 2x", DerivativeDomain::AllReals);
        right("d/dx (x(x+1)) = 2x+1", DerivativeDomain::AllReals);
        right("d/dx ((2x+1)^2) = 4(2x+1)", DerivativeDomain::AllReals);
        right("d/dx ((x^2+1)^3) = 6x(x^2+1)^2", DerivativeDomain::AllReals);
        right(
            "d/dx ((x^2+1)/(x-1)) = (x^2-2x-1)/(x-1)^2",
            DerivativeDomain::Excludes(vec![Rational::from_int(1)]),
        );
        right(
            "d/dx (x^0) = 0",
            DerivativeDomain::Excludes(vec![Rational::ZERO]),
        );
        right(
            "d/dx (x/x) = 0",
            DerivativeDomain::Excludes(vec![Rational::ZERO]),
        );
        right(
            "d/dx ((x^2-1)/(x-1)) = 1",
            DerivativeDomain::Excludes(vec![Rational::from_int(1)]),
        );
        right(
            "d/dx (1/x) = -1/x^2",
            DerivativeDomain::Excludes(vec![Rational::ZERO]),
        );
        right(
            "d/dx ((x^2-1)/(x-1)) = 1 + 0/(x-1)",
            DerivativeDomain::Excludes(vec![Rational::from_int(1)]),
        );
        right("d/dx (1/(x^2-2)) = -2x/(x^2-2)^2", DerivativeDomain::Unlisted);
        assert!(derivative_claim("\\frac{d}{dx}(x^2) = 2x").unwrap().holds());
        assert!(derivative_claim("(d/dx)(x^2) = 2x").unwrap().holds());
        assert!(derivative_claim("((d)/(dx))(x^2) = 2x").unwrap().holds());
    }

    #[test]
    fn wrong_derivatives_report_an_exact_point_value_or_domain() {
        assert_eq!(
            derivative_claim("d/dx (x^2) = 3x"),
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::Value {
                    at: Rational::from_int(1),
                    actual: Rational::from_int(2),
                    claimed: Rational::from_int(3),
                },
            })
        );
        assert_eq!(
            derivative_claim("d/dx ((2x+1)^2) = 2(2x+1)"),
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::Value {
                    at: Rational::ZERO,
                    actual: Rational::from_int(4),
                    claimed: Rational::from_int(2),
                },
            })
        );
        assert_eq!(
            derivative_claim("d/dx (-x^2) = 2x"),
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::Value {
                    at: Rational::from_int(1),
                    actual: Rational::from_int(-2),
                    claimed: Rational::from_int(2),
                },
            })
        );
        assert_eq!(
            derivative_claim("d/dx (x) = x/x"),
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::Domain { at: Rational::ZERO },
            })
        );
        assert_eq!(
            derivative_claim("d/dx (x^2) = 2x + 0/(x-1)"),
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::Domain { at: Rational::from_int(1) },
            })
        );
    }

    #[test]
    fn trig_derivative_claims_follow_exact_rules_and_show_their_domain() {
        let right = |line: &str, domain: DerivativeDomain| {
            assert_eq!(derivative_claim(line), Ok(DerivativeCheck::Right { domain }), "{line}");
        };
        right("d/dx (sin(x)) = cos(x)", DerivativeDomain::AllReals);
        right("d/dx (cos(x)) = -sin(x)", DerivativeDomain::AllReals);
        right("d/dx (sin(2x)) = 2cos(2x)", DerivativeDomain::AllReals);
        right("d/dx (cos(3x)) = -3sin(3x)", DerivativeDomain::AllReals);
        right("d/dx (sin(x+pi/2)) = cos(x+pi/2)", DerivativeDomain::AllReals);
        right("d/dx (sin(x)^2) = 2sin(x)cos(x)", DerivativeDomain::AllReals);
        right("d/dx (sin(x)cos(x)) = cos(2x)", DerivativeDomain::AllReals);
        right("d/dx (sin(x)^2 + cos(x)^2) = 0", DerivativeDomain::AllReals);
        right("d/dx (tan(x)) = sec(x)^2", DerivativeDomain::Unlisted);
        right("d/dx (tan(x)) = 1 + tan(x)^2", DerivativeDomain::Unlisted);
        right("d/dx (sec(x)) = sec(x)tan(x)", DerivativeDomain::Unlisted);
        right("d/dx (csc(x)) = -csc(x)cot(x)", DerivativeDomain::Unlisted);
        right("d/dx (cot(x)) = -csc(x)^2", DerivativeDomain::Unlisted);
        right("d/dx (sin(x)/cos(x)) = 1/cos(x)^2", DerivativeDomain::Unlisted);
        right("d/dx (tan(x)^2) = 2tan(x)sec(x)^2", DerivativeDomain::Unlisted);
        right("d/dx (sin(x)/sin(x)) = 0", DerivativeDomain::Unlisted);
        right("d/dx (tan(x)) = sec(x)^2*cos(x)/cos(x)", DerivativeDomain::Unlisted);
    }

    #[test]
    fn a_trig_domain_that_cannot_be_proven_stays_grey() {
        assert_eq!(
            derivative_claim("d/dx (sin(x)) = cos(x) + 0/(sin(x)-1/3)"),
            Err(StepError::UnprovenTrigDomain)
        );
    }

    #[test]
    fn wrong_trig_derivatives_report_exact_angle_and_domain_evidence() {
        match derivative_claim("d/dx (sin(x)) = -cos(x)") {
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::TrigValue { at, actual, claimed },
            }) => {
                assert_eq!(at.turns(), Rational::ZERO);
                assert_eq!(*actual, Algebraic::ONE);
                assert_eq!(*claimed, Algebraic::ONE.neg().unwrap());
            }
            other => panic!("expected an exact angle witness: {other:?}"),
        }
        match derivative_claim("d/dx (sin(2x)) = cos(2x)") {
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::TrigValue { at, actual, claimed },
            }) => {
                assert_eq!(at.turns(), Rational::ZERO);
                assert_eq!(*actual, Algebraic::from_rat(Rational::from_int(2)));
                assert_eq!(*claimed, Algebraic::ONE);
            }
            other => panic!("expected a chain-factor witness: {other:?}"),
        }
        match derivative_claim("d/dx (tan(x)) = 1") {
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::TrigValue { at, actual, claimed },
            }) => {
                assert_eq!(at.turns(), Rational::new(1, 6).unwrap());
                assert_eq!(*actual, Algebraic::from_rat(Rational::new(4, 3).unwrap()));
                assert_eq!(*claimed, Algebraic::ONE);
            }
            other => panic!("expected an exact tangent witness: {other:?}"),
        }
        match derivative_claim("d/dx (sin(x)) = cos(x) + 0/sin(x)") {
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::TrigDomain { at },
            }) => assert_eq!(at.turns(), Rational::ZERO),
            other => panic!("expected a missing-domain witness: {other:?}"),
        }
        match derivative_claim("d/dx (sin(x)) = cos(x)*sin(x)/sin(x)") {
            Ok(DerivativeCheck::Wrong {
                evidence: DerivativeEvidence::TrigDomain { at },
            }) => assert_eq!(at.turns(), Rational::ZERO),
            other => panic!("expected a cancellation-domain witness: {other:?}"),
        }
    }

    #[test]
    fn unsupported_derivative_forms_stay_grey() {
        assert_eq!(
            derivative_claim("d/dx (sin(x^2)) = 2*x*cos(x^2)"),
            Err(StepError::UnsupportedDerivative)
        );
        assert_eq!(
            derivative_claim("d/dx (sin(x) + x) = cos(x) + 1"),
            Err(StepError::UnsupportedDerivative)
        );
        assert_eq!(
            derivative_claim("d/dx (sqrt(x)) = 1/(2sqrt(x))"),
            Err(StepError::UnsupportedDerivative)
        );
        assert_eq!(
            derivative_claim("d/dx (2^x) = 2^x"),
            Err(StepError::UnsupportedDerivative)
        );
        assert_eq!(derivative_claim("d/dt (t^2) = 2t"), Err(StepError::DerivativeVariable));
        assert_eq!(derivative_claim("d/dx (x^2)"), Err(StepError::DerivativeForm));
        assert_eq!(derivative_claim("d/dx = 2"), Err(StepError::DerivativeForm));
        assert_eq!(derivative_claim("d/dx (x^2) = 2x = 4x"), Err(StepError::DerivativeForm));
        assert_eq!(
            derivative_claim("d/dx (1/(x^2-2)) = (-2x*(x^2-3))/((x^2-2)^2*(x^2-3))"),
            Err(StepError::NoRationalRoots)
        );
    }

    #[test]
    fn derivative_claims_do_not_share_a_lane_with_algebra_or_limits() {
        assert_eq!(
            check_step("2x+6=14", "d/dx (x^2) = 2x"),
            Step::Right
        );
        assert_eq!(
            check_step("d/dx (x^2) = 2x", "2x=8"),
            Step::Unsupported(StepError::MixedForms)
        );
        assert_eq!(
            check_step("lim_{x->1} (x+1) = 2", "d/dx (x^2) = 2x"),
            Step::Unsupported(StepError::MixedForms)
        );
        assert_eq!(
            check_step("d/dx (x^2) = 2x", "lim_{x->1} (x+1) = 2"),
            Step::Unsupported(StepError::MixedForms)
        );
    }

    fn right_value(line: &str) -> Algebraic {
        match trig_claim(line) {
            Ok(TrigCheck::Right(TrigProof::Value(value))) => value,
            other => panic!("expected an exact value for {line}: {other:?}"),
        }
    }

    fn right_identity(line: &str) -> bool {
        matches!(
            trig_claim(line),
            Ok(TrigCheck::Right(TrigProof::Identity { .. }))
        )
    }

    #[test]
    fn trig_values_and_identities_are_checked_exactly() {
        assert_eq!(check_step("sin(pi/6) = 1/2", "sin(pi/6) = 1/2"), Step::Right);
        assert_eq!(
            check_step("sin(x)^2 + cos(x)^2 = 1", "sin(x)^2 + cos(x)^2 = 1"),
            Step::Right
        );
    }

    #[test]
    fn exact_trig_values_cover_special_angles_and_both_units() {
        let half = Algebraic::from_rat(Rational::new(1, 2).unwrap());
        assert_eq!(right_value("sin(pi/6) = 1/2"), half);
        assert_eq!(right_value("cos(pi/3) = 1/2"), half);
        assert_eq!(right_value("sin(30°) = 1/2"), half);
        assert_eq!(right_value("cos(120°) = -1/2"), half.neg().unwrap());
        assert_eq!(right_value("sin(150°) = 1/2"), half);
        assert_eq!(right_value("sin(7pi/6) = -1/2"), half.neg().unwrap());
        assert_eq!(right_value("sin(390°) = 1/2"), half);
        assert_eq!(right_value("sin(-pi/6) = -1/2"), half.neg().unwrap());
        assert_eq!(right_value("tan(45°) = 1"), Algebraic::ONE);
        assert_eq!(right_value("tan(135°) = -1"), Algebraic::ONE.neg().unwrap());
        assert_eq!(right_value("sec(60°) = 2"), Algebraic::from_rat(Rational::from_int(2)));
        assert_eq!(right_value("csc(30°) = 2"), Algebraic::from_rat(Rational::from_int(2)));
        assert_eq!(right_value("cot(45°) = 1"), Algebraic::ONE);
        assert_eq!(
            right_value("sin(pi/4) = sqrt(2)/2"),
            Algebraic::sqrt_rational(Rational::new(1, 2).unwrap()).unwrap()
        );
        assert_eq!(
            right_value("cos(pi/6) = sqrt(3)/2"),
            Algebraic::sqrt_rational(Rational::new(3, 4).unwrap()).unwrap()
        );
        assert_eq!(right_value("sin(pi/6) = 0.5"), half);
        assert_eq!(right_value("sin(30°) + cos(60°) = 1"), Algebraic::ONE);
        assert_eq!(right_value("sin(30°)^2 + cos(30°)^2 = 1"), Algebraic::ONE);
    }

    #[test]
    fn trig_values_refuse_approximations_and_undefined_angles() {
        assert_eq!(trig_claim("sin(pi/4) = 0.707"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(15°) = 0.2588"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(30) = 1/2"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(pi/8) = 1/2"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("tan(90°) = 0"), Err(StepError::Undefined));
        assert_eq!(trig_claim("tan(pi/2) = 0"), Err(StepError::Undefined));
        assert_eq!(trig_claim("sec(90°) = 1"), Err(StepError::Undefined));
        assert_eq!(trig_claim("csc(0°) = 1"), Err(StepError::Undefined));
        assert_eq!(trig_claim("cot(0°) = 1"), Err(StepError::Undefined));
        assert_eq!(trig_claim("sin(pi/6) ≈ 0.5"), Err(StepError::TrigForm));
    }

    #[test]
    fn bounded_trig_identities_are_proved_symbolically() {
        for line in [
            "sin(x)^2 + cos(x)^2 = 1",
            "1 - cos(x)^2 = sin(x)^2",
            "tan(x) = sin(x)/cos(x)",
            "sec(x) = 1/cos(x)",
            "csc(x) = 1/sin(x)",
            "cot(x) = cos(x)/sin(x)",
            "sin(2x) = 2sin(x)cos(x)",
            "cos(2x) = cos(x)^2 - sin(x)^2",
            "sin(x + pi/2) = cos(x)",
            "cos(x + pi) = -cos(x)",
            "1 + tan(x)^2 = sec(x)^2",
        ] {
            assert!(right_identity(line), "expected an exact identity: {line}");
        }
    }

    #[test]
    fn false_trig_claims_carry_exact_evidence() {
        match trig_claim("sin(pi/6) = sqrt(3)/2") {
            Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Value { actual, claimed },
            }) => {
                assert_eq!(actual, Algebraic::from_rat(Rational::new(1, 2).unwrap()));
                assert_eq!(
                    claimed,
                    Algebraic::sqrt_rational(Rational::new(3, 4).unwrap()).unwrap()
                );
            }
            other => panic!("expected a wrong exact value: {other:?}"),
        }
        match trig_claim("sin(x)^2 + cos(x)^2 = 2") {
            Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Identity { at, left, right },
            }) => {
                assert_eq!(at.turns(), Rational::ZERO);
                assert_eq!(left, Algebraic::ONE);
                assert_eq!(right, Algebraic::from_rat(Rational::from_int(2)));
            }
            other => panic!("expected a wrong identity: {other:?}"),
        }
        match trig_claim("sin(x + pi/2) = -cos(x)") {
            Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Identity { at, left, right },
            }) => {
                assert_eq!(at.turns(), Rational::ZERO);
                assert_eq!(left, Algebraic::ONE);
                assert_eq!(right, Algebraic::ONE.neg().unwrap());
            }
            other => panic!("expected a sign witness: {other:?}"),
        }
        match trig_claim("tan(x)cos(x) = sin(x)") {
            Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Domain { at, left, right },
            }) => {
                assert_eq!(at.turns(), Rational::new(1, 2).unwrap());
                assert_eq!(left, None);
                assert_eq!(right, Some(Algebraic::ONE));
            }
            other => panic!("expected a domain witness: {other:?}"),
        }
        match trig_claim("sin(x)/sin(x) = 1") {
            Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Domain { at, left, right },
            }) => {
                assert_eq!(at.turns(), Rational::ZERO);
                assert_eq!(left, None);
                assert_eq!(right, Some(Algebraic::ONE));
            }
            other => panic!("expected a cancellation witness: {other:?}"),
        }
        assert!(matches!(
            trig_claim("sin(x) = cos(x)"),
            Ok(TrigCheck::Wrong {
                evidence: TrigEvidence::Identity { at, .. }
            }) if at.turns() == Rational::ZERO
        ));
    }

    #[test]
    fn trig_equations_and_unsupported_forms_stay_grey() {
        assert_eq!(trig_claim("sin(x) = 0"), Err(StepError::TrigEquation));
        assert_eq!(trig_claim("sin(x) = 1/2"), Err(StepError::TrigEquation));
        assert_eq!(trig_claim("tan(x) = 1"), Err(StepError::TrigEquation));
        assert_eq!(trig_claim("sin(x)^2 = 1/2"), Err(StepError::TrigEquation));
        assert_eq!(trig_claim("sin(x^2) = cos(x^2)"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(4x) = sin(2x)"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(x + 1) = cos(x)"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(x + pi/8) = cos(x)"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("cos(x/2) = cos(x)/2"), Err(StepError::UnsupportedTrig));
        assert_eq!(trig_claim("sin(x)^2 + cos(x)^2 = x"), Err(StepError::UnsupportedTrig));
    }

    #[test]
    fn trig_claims_do_not_share_a_lane_with_algebra_limits_or_derivatives() {
        assert!(is_trig_claim("sin(pi/6) = 1/2"));
        assert!(is_relation("sin(pi/6) = 1/2"));
        assert!(!is_equation("sin(pi/6) = 1/2"));
        assert!(!is_identity("sin(x)"));
        assert_eq!(
            check_step("2x+6=14", "sin(pi/6) = 1/2"),
            Step::Right
        );
        assert_eq!(
            check_step("sin(pi/6) = 1/2", "2x=8"),
            Step::Unsupported(StepError::MixedForms)
        );
        assert_eq!(
            check_step("lim_{x->0} sin(x)/x = 1", "sin(pi/6) = 1/2"),
            Step::Unsupported(StepError::MixedForms)
        );
        assert_eq!(
            check_step("d/dx (sin(x)) = cos(x)", "sin(pi/6) = 1/2"),
            Step::Unsupported(StepError::MixedForms)
        );
    }

    #[test]
    fn unsupported_polynomials_fail_closed() {
        assert_eq!(canonical("1/x"), Err(CanonError::DivisorHasVariable));
        assert_eq!(canonical("(x+1)/(x-1)"), Err(CanonError::DivisorHasVariable));
        assert_eq!(canonical("x/(x-x)"), Err(CanonError::ZeroDivisor));
        assert_eq!(canonical("x^-1"), Err(CanonError::NegativePower));
        assert_eq!(canonical("x^17"), Err(CanonError::DegreeTooLarge));
        assert_eq!(canonical("x^65"), Err(CanonError::PowerTooLarge));
        assert_eq!(canonical("2^200"), Err(CanonError::Overflow));
        assert_eq!(canonical("0^-1"), Err(CanonError::ZeroDivisor));
        assert_eq!(equivalent(&parse("1/x").unwrap(), &parse("x^-1").unwrap()), Err(CanonError::DivisorHasVariable));
    }
}
