//! Exact one-variable expressions: rational numbers, canonical polynomials,
//! rational functions with their written domains, real solution sets, and
//! step checking. No value is ever a float, and unsupported input is a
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

    pub fn is_negative(self) -> bool {
        self.n < 0
    }

    pub fn signum(self) -> i32 {
        self.n.signum() as i32
    }

    /// Exact ordering. None when the cross multiplication overflows.
    pub fn compare(self, o: Self) -> Option<Ordering> {
        Some(self.n.checked_mul(o.d)?.cmp(&o.n.checked_mul(self.d)?))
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
        if self.n < 0 {
            return None;
        }
        let (n, d) = (self.n as u128, self.d as u128);
        let (rn, rd) = (isqrt(n), isqrt(d));
        if rn.checked_mul(rn)? != n || rd.checked_mul(rd)? != d {
            return None;
        }
        Rational::new(i128::try_from(rn).ok()?, i128::try_from(rd).ok()?)
    }
}

/// Integer square root without floating point, for exact discriminants.
fn isqrt(n: u128) -> u128 {
    let (mut lo, mut hi) = (0, 1u128 << 64);
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        if mid <= n / mid { lo = mid } else { hi = mid }
    }
    lo
}

/// Greatest common divisor, always nonnegative.
fn gcd(mut a: i128, mut b: i128) -> i128 {
    (a, b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// Least common multiple, always nonnegative. None on overflow.
fn lcm(a: i128, b: i128) -> Option<i128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    (a / gcd(a, b)).checked_mul(b)?.checked_abs()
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
}

impl Expr {
    /// The exact value, when there is no variable. None on overflow or
    /// division by zero; this is evaluation, not solving.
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
        }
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
    /// The expressions are equal where both are defined, but their written
    /// domains could not be proven equal.
    DomainNotProvenEqual,
    /// More distinct denominator factors than the domain limit allows.
    DomainTooLarge,
    /// A polynomial division left a remainder; this is an internal invariant.
    NotDivisible,
    /// A Sturm chain ended early; the polynomial was not squarefree.
    NotSquarefree,
    /// The rational-root search space is too large to enumerate.
    RootSearchLimit,
    /// A bound could not be represented exactly.
    RadicalLimit,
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
    pub fn leading(&self) -> Rational {
        self.coeffs.last().copied().unwrap_or(Rational::ZERO)
    }

    pub fn is_constant(&self) -> bool {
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
            numerators = gcd(numerators, value.numer());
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
            let plus = link.leading().signum();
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

fn same_domain(a: &RationalFunction, b: &RationalFunction) -> Result<bool, CanonError> {
    if a.exclusions.len() != b.exclusions.len() {
        return Ok(false);
    }
    let mut used = vec![false; b.exclusions.len()];
    for left in &a.exclusions {
        let mut matched = false;
        for (i, right) in b.exclusions.iter().enumerate() {
            if !used[i] && proportional(left, right)? {
                used[i] = true;
                matched = true;
                break;
            }
        }
        if !matched {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two expressions are the same rational function on the same written
/// real domain. A zero difference across different domains is a refusal, not
/// a yes: `(x^2-1)/(x-1)` and `x+1` differ at `x=1`.
pub fn equivalent(a: &Expr, b: &Expr) -> Result<bool, CanonError> {
    let a = RationalFunction::from_expr(a)?;
    let b = RationalFunction::from_expr(b)?;
    let domains_equal = same_domain(&a, &b)?;
    // Equal denominators need no cross multiplication, which can hit the
    // degree limit on a near miss whose reduced difference is small.
    let delta = if a.denominator == b.denominator {
        a.numerator.sub(&b.numerator)?
    } else {
        a.numerator.mul(&b.denominator)?.sub(&b.numerator.mul(&a.denominator)?)?
    };
    if delta.is_zero() {
        if domains_equal {
            Ok(true)
        } else {
            Err(CanonError::DomainNotProvenEqual)
        }
    } else {
        Ok(false)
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

fn has_inequality(input: &str) -> bool {
    input.contains('<') || input.contains('>') || input.contains("!=")
}

fn has_radical(input: &str) -> bool {
    input.contains("sqrt")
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
fn rational_witness(a: &SolutionList, b: &SolutionList) -> Result<Option<Rational>, StepError> {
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
                return Ok(Some(candidate));
            }
        }
    }
    Ok(None)
}

/// The result of checking one written line against the previous line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Right,
    Wrong { counterexample: Rational },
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
    NoRationalRoots,
    Overflow,
    NoCounterexample,
    /// A previous unreadable line left no proven line to check against.
    NoContext,
    /// The reader could not produce a confident, well-formed transcript.
    Unreadable,
    /// One line is an inequality and the other is an equation.
    MixedSolutionKinds,
    /// More disjuncts than the list limit allows.
    ListTooLong,
    /// The relation could not be represented exactly.
    UnsupportedRelation,
    /// The radical equation is outside the supported family.
    UnsupportedRadical,
    /// The exponential or logarithm equation is outside the supported family.
    UnsupportedTranscendental,
    /// A system term is nonlinear or has an unsupported variable.
    NotLinearSystem,
}

/// Checks whether `current` has the same exact solution set as `previous`.
/// `previous` is context, not proof that it is correct; a Right result says
/// nothing about the first line of a derivation on its own.
pub fn check_step(previous: &str, current: &str) -> Step {
    match check(previous, current) {
        Ok(step) => step,
        Err(e) => Step::Unsupported(e),
    }
}

fn solution_list(input: &str) -> Result<SolutionList, StepError> {
    if has_radical(input) {
        let roots = radical_solution(input)?;
        Ok(SolutionList { everything: false, excluded: Polynomial::constant(Rational::ZERO), roots })
    } else if has_exp_log(input) {
        let roots = exp_log_roots(input)?.squarefree().map_err(StepError::Canon)?;
        // A constant true log identity is not a solution set over x.
        if roots.is_zero() {
            return Err(StepError::UnsupportedTranscendental);
        }
        Ok(SolutionList { everything: false, excluded: Polynomial::constant(Rational::ZERO), roots })
    } else {
        solve_list(input)
    }
}

fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    let previous_inequality = has_inequality(previous);
    let current_inequality = has_inequality(current);
    if previous_inequality || current_inequality {
        if !previous_inequality || !current_inequality {
            return Err(StepError::MixedSolutionKinds);
        }
        let a = solve_intervals(previous)?;
        let b = solve_intervals(current)?;
        if same_intervals(&a, &b)? {
            return Ok(Step::Right);
        }
        return match rational_witness_intervals(&a, &b)? {
            Some(counterexample) => Ok(Step::Wrong { counterexample }),
            None => Err(StepError::NoCounterexample),
        };
    }
    let a = solution_list(previous)?;
    let b = solution_list(current)?;
    if same_solution_lists(&a, &b)? {
        return Ok(Step::Right);
    }
    match rational_witness(&a, &b)? {
        Some(counterexample) => Ok(Step::Wrong { counterexample }),
        None => Err(StepError::NoCounterexample),
    }
}

// ---- Radical equations ----

fn strip_spaces(input: &str) -> String {
    input.chars().filter(|c| !c.is_whitespace()).collect()
}

/// The inside of a `sqrt(...)` that spans a whole side. Nested radicals and
/// stray text are refusals, not guesses.
fn radical_operand(side: &str) -> Result<String, StepError> {
    let compact = strip_spaces(side);
    let prefix = "sqrt(";
    if compact.len() <= prefix.len() + 1 || !compact.starts_with(prefix) || !compact.ends_with(')') {
        return Err(StepError::UnsupportedRadical);
    }
    let mut depth = 0i32;
    for (i, c) in compact.char_indices().skip(prefix.len() - 1) {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i != compact.len() - 1 {
                    return Err(StepError::UnsupportedRadical);
                }
            }
            _ => {}
        }
        if depth < 0 {
            return Err(StepError::UnsupportedRadical);
        }
    }
    if depth != 0 {
        return Err(StepError::UnsupportedRadical);
    }
    let inner = &compact[prefix.len()..compact.len() - 1];
    if inner.is_empty() || inner.contains("sqrt") {
        return Err(StepError::UnsupportedRadical);
    }
    Ok(inner.to_string())
}

#[derive(Clone, Copy, Debug)]
struct LinearSide {
    slope: Rational,
    intercept: Rational,
    denominator: Rational,
}

#[derive(Clone, Copy, Debug)]
struct PolynomialSide {
    quadratic: Rational,
    linear: Rational,
    constant: Rational,
}

fn linear_side(text: &str) -> Result<LinearSide, StepError> {
    let expression = RationalFunction::from_expr(&parse(text).map_err(StepError::Parse)?)
        .map_err(StepError::Canon)?;
    if !expression.denominator.is_constant() {
        return Err(StepError::UnsupportedRadical);
    }
    let denominator = expression.denominator.coeff(0);
    if denominator.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    if expression.numerator.degree().unwrap_or(0) > 1 {
        return Err(StepError::UnsupportedRadical);
    }
    let mut side = LinearSide {
        slope: expression.numerator.coeff(1),
        intercept: expression.numerator.coeff(0),
        denominator,
    };
    if side.denominator.is_negative() {
        side.slope = side.slope.negated().ok_or(StepError::Overflow)?;
        side.intercept = side.intercept.negated().ok_or(StepError::Overflow)?;
        side.denominator = side.denominator.negated().ok_or(StepError::Overflow)?;
    }
    Ok(side)
}

fn polynomial_side(text: &str) -> Result<PolynomialSide, StepError> {
    let expression = RationalFunction::from_expr(&parse(text).map_err(StepError::Parse)?)
        .map_err(StepError::Canon)?;
    if !expression.denominator.is_constant() {
        return Err(StepError::UnsupportedRadical);
    }
    let denominator = expression.denominator.coeff(0);
    if denominator.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    if expression.numerator.degree().unwrap_or(0) > 2 {
        return Err(StepError::UnsupportedRadical);
    }
    Ok(PolynomialSide {
        quadratic: expression.numerator.coeff(2).over(denominator).ok_or(StepError::Overflow)?,
        linear: expression.numerator.coeff(1).over(denominator).ok_or(StepError::Overflow)?,
        constant: expression.numerator.coeff(0).over(denominator).ok_or(StepError::Overflow)?,
    })
}

/// `sqrt(A) = B` is squared only after both written domains apply:
/// `A = B^2`, `A >= 0` and `B >= 0`. Extraneous roots are rejected rather
/// than reported, and irrational candidates abstain.
fn radical_solution(input: &str) -> Result<Polynomial, StepError> {
    let compact = strip_spaces(input);
    if compact.contains("or") {
        return Err(StepError::UnsupportedRadical);
    }
    let mut equals = None;
    let mut depth = 0i32;
    for (i, c) in compact.char_indices() {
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
    let left = &compact[..at];
    let right = &compact[at + 1..];
    let left_radical = has_radical(left);
    let right_radical = has_radical(right);
    if !left_radical && !right_radical {
        return Err(StepError::UnsupportedRadical);
    }
    let mut accepted: Vec<Rational> = Vec::new();
    if left_radical && right_radical {
        // sqrt(A) = sqrt(B) over the reals exactly when A = B and A >= 0;
        // B then equals A, so its domain holds as well.
        let first = linear_side(&radical_operand(left)?)?;
        let second = linear_side(&radical_operand(right)?)?;
        let slope = first
            .slope
            .times(second.denominator)
            .ok_or(StepError::Overflow)?
            .minus(second.slope.times(first.denominator).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
        let intercept = first
            .intercept
            .times(second.denominator)
            .ok_or(StepError::Overflow)?
            .minus(second.intercept.times(first.denominator).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
        if slope.is_zero() {
            let negative_constant = first.slope.is_zero() && first.intercept.is_negative();
            if intercept.is_zero() && !negative_constant {
                // An interval of solutions, not a finite set.
                return Err(StepError::UnsupportedRadical);
            }
        } else {
            let candidate = intercept.negated().ok_or(StepError::Overflow)?.over(slope).ok_or(StepError::Overflow)?;
            let value = first.slope.times(candidate).ok_or(StepError::Overflow)?.plus(first.intercept).ok_or(StepError::Overflow)?;
            if !value.is_negative() {
                accepted.push(candidate);
            }
        }
    } else {
        let radicand = polynomial_side(&radical_operand(if left_radical { left } else { right })?)?;
        let other = linear_side(if left_radical { right } else { left })?;
        let db = other.denominator;
        let db2 = db.times(db).ok_or(StepError::Overflow)?;
        let c2 = radicand
            .quadratic
            .times(db2)
            .ok_or(StepError::Overflow)?
            .minus(other.slope.times(other.slope).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
        let c1 = radicand
            .linear
            .times(db2)
            .ok_or(StepError::Overflow)?
            .minus(
                Rational::from_int(2)
                    .times(other.slope)
                    .and_then(|v| v.times(other.intercept))
                    .ok_or(StepError::Overflow)?,
            )
            .ok_or(StepError::Overflow)?;
        let c0 = radicand
            .constant
            .times(db2)
            .ok_or(StepError::Overflow)?
            .minus(other.intercept.times(other.intercept).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
        let mut candidates = Vec::new();
        if c2.is_zero() {
            if c1.is_zero() {
                if c0.is_zero() {
                    return Err(StepError::UnsupportedRadical);
                }
            } else {
                candidates.push(c0.negated().ok_or(StepError::Overflow)?.over(c1).ok_or(StepError::Overflow)?);
            }
        } else {
            let discriminant = c1
                .times(c1)
                .ok_or(StepError::Overflow)?
                .minus(Rational::from_int(4).times(c2).and_then(|v| v.times(c0)).ok_or(StepError::Overflow)?)
                .ok_or(StepError::Overflow)?;
            let two_c2 = Rational::from_int(2).times(c2).ok_or(StepError::Overflow)?;
            let negative_c1 = c1.negated().ok_or(StepError::Overflow)?;
            match discriminant.compare(Rational::ZERO).ok_or(StepError::Overflow)? {
                Ordering::Less => {}
                Ordering::Equal => candidates.push(negative_c1.over(two_c2).ok_or(StepError::Overflow)?),
                Ordering::Greater => {
                    let root = discriminant.exact_sqrt().ok_or(StepError::NoRationalRoots)?;
                    candidates.push(negative_c1.minus(root).ok_or(StepError::Overflow)?.over(two_c2).ok_or(StepError::Overflow)?);
                    candidates.push(negative_c1.plus(root).ok_or(StepError::Overflow)?.over(two_c2).ok_or(StepError::Overflow)?);
                }
            }
        }
        for candidate in candidates {
            // Both denominators are positive, so numerator signs are the
            // values' signs: the radicand and the written right side.
            let under = radicand
                .quadratic
                .times(candidate)
                .ok_or(StepError::Overflow)?
                .plus(radicand.linear)
                .ok_or(StepError::Overflow)?
                .times(candidate)
                .ok_or(StepError::Overflow)?
                .plus(radicand.constant)
                .ok_or(StepError::Overflow)?;
            let written = other.slope.times(candidate).ok_or(StepError::Overflow)?.plus(other.intercept).ok_or(StepError::Overflow)?;
            if !under.is_negative() && !written.is_negative() {
                accepted.push(candidate);
            }
        }
    }
    accepted.sort_by(|a, b| a.compare(*b).unwrap_or(Ordering::Equal));
    accepted.dedup();
    let mut roots = Polynomial::constant(Rational::ONE);
    for root in accepted {
        let factor = Polynomial::variable().sub(&Polynomial::constant(root)).map_err(StepError::Canon)?;
        roots = roots.mul(&factor).map_err(StepError::Canon)?;
    }
    roots.squarefree().map_err(StepError::Canon)
}

// ---- Exponential and logarithm equations ----
// A direct exponential or logarithm equation has no extraneous roots once its
// written domain is applied: log_b(A) = C exactly when A = b^C with A > 0, and
// b^E = C exactly when E = log_b(C) with C > 0. The family is decided only
// when the intermediate value is rational; irrational values abstain rather
// than being approximated.

fn matching_paren(text: &str, open: usize) -> Result<usize, StepError> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    for (i, byte) in bytes.iter().enumerate().skip(open) {
        match byte {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(i);
                }
                if depth < 0 {
                    break;
                }
            }
            _ => {}
        }
    }
    Err(StepError::UnsupportedTranscendental)
}

fn top_level_power(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    for (i, byte) in bytes.iter().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'^' if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// A side with no top-level sum, product or division: one written primary.
fn simple_operand(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    for (i, byte) in bytes.iter().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'+' | b'*' | b'/' if depth == 0 => return false,
            b'-' if depth == 0 && i != 0 => return false,
            _ => {}
        }
        if depth < 0 {
            return false;
        }
    }
    depth == 0 && !text.is_empty()
}

fn split_arguments(inside: &str) -> Result<Vec<&str>, StepError> {
    let bytes = inside.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    for (i, byte) in bytes.iter().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b',' if depth == 0 => {
                parts.push(&inside[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        if depth < 0 {
            return Err(StepError::UnsupportedTranscendental);
        }
    }
    parts.push(&inside[start..]);
    Ok(parts)
}

fn constant_value(text: &str) -> Result<Rational, StepError> {
    let expression = RationalFunction::from_expr(&parse(text).map_err(StepError::Parse)?)
        .map_err(StepError::Canon)?;
    if !expression.denominator.is_constant() || !expression.exclusions.is_empty() {
        return Err(StepError::UnsupportedTranscendental);
    }
    let denominator = expression.denominator.coeff(0);
    if denominator.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    if !expression.numerator.is_constant() {
        return Err(StepError::UnsupportedTranscendental);
    }
    expression.numerator.coeff(0).over(denominator).ok_or(StepError::Overflow)
}

fn polynomial_argument(text: &str) -> Result<Polynomial, StepError> {
    let expression = RationalFunction::from_expr(&parse(text).map_err(StepError::Parse)?)
        .map_err(StepError::Canon)?;
    if !expression.denominator.is_constant() || !expression.exclusions.is_empty() {
        return Err(StepError::UnsupportedTranscendental);
    }
    let denominator = expression.denominator.coeff(0);
    if denominator.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    expression.numerator.divide(denominator).map_err(StepError::Canon)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExpLogKind {
    Polynomial,
    Logarithm,
    Exponential,
    Power,
}

#[derive(Clone, Debug)]
struct ExpLogSide {
    kind: ExpLogKind,
    base_is_e: bool,
    base: Rational,
    argument: Polynomial,
}

fn parse_exp_log_side(raw: &str) -> Result<ExpLogSide, StepError> {
    let written = raw.trim_matches(|c| c == ' ' || c == '\r');
    if written.is_empty() {
        return Err(StepError::EmptySide);
    }
    let mut side = ExpLogSide {
        kind: ExpLogKind::Polynomial,
        base_is_e: false,
        base: Rational::ZERO,
        argument: Polynomial::constant(Rational::ZERO),
    };
    if written.starts_with("log(") || written.starts_with("ln(") {
        let natural_name = written.starts_with("ln(");
        let open = if natural_name { 2 } else { 3 };
        let close = matching_paren(written, open)?;
        if close != written.len() - 1 {
            return Err(StepError::UnsupportedTranscendental);
        }
        let parts = split_arguments(&written[open + 1..close])?;
        if parts.len() > 2 || (natural_name && parts.len() != 1) {
            return Err(StepError::UnsupportedTranscendental);
        }
        side.kind = ExpLogKind::Logarithm;
        side.argument = polynomial_argument(parts[0])?;
        if parts.len() == 1 || natural_name {
            side.base_is_e = true;
        } else {
            let base_text = strip_spaces(parts[1]);
            if base_text == "e" || base_text == "E" {
                side.base_is_e = true;
            } else {
                side.base = constant_value(parts[1])?;
                if side.base.signum() <= 0 || side.base == Rational::ONE {
                    return Err(StepError::UnsupportedTranscendental);
                }
            }
        }
        return Ok(side);
    }
    let text = strip_spaces(written);
    if text.starts_with("exp(") {
        let close = matching_paren(&text, 3)?;
        if close != text.len() - 1 {
            return Err(StepError::UnsupportedTranscendental);
        }
        let inside = &text[4..close];
        if split_arguments(inside)?.len() != 1 {
            return Err(StepError::UnsupportedTranscendental);
        }
        side.kind = ExpLogKind::Exponential;
        side.base_is_e = true;
        side.argument = polynomial_argument(inside)?;
        return Ok(side);
    }
    if let Some(caret) = top_level_power(&text) {
        let base_text = &text[..caret];
        if !simple_operand(base_text) {
            return Err(StepError::UnsupportedTranscendental);
        }
        let exponent_text = if text.as_bytes().get(caret + 1) == Some(&b'(') {
            let close = matching_paren(&text, caret + 1)?;
            if close != text.len() - 1 {
                return Err(StepError::UnsupportedTranscendental);
            }
            &text[caret + 2..close]
        } else {
            let exponent_text = &text[caret + 1..];
            if !simple_operand(exponent_text) {
                return Err(StepError::UnsupportedTranscendental);
            }
            exponent_text
        };
        let exponent_has_variable = exponent_text.contains('x');
        let base_is_e = base_text == "e" || base_text == "E";
        let mut base = Rational::ZERO;
        let mut constant_base = base_is_e;
        if !base_is_e {
            if let Ok(value) = constant_value(base_text) {
                base = value;
                constant_base = true;
            }
        }
        if constant_base {
            if !exponent_has_variable {
                let exponent = constant_value(exponent_text)?;
                if base_is_e {
                    return Err(StepError::UnsupportedTranscendental);
                }
                let value = rational_power(base, exponent)?.ok_or(StepError::UnsupportedTranscendental)?;
                side.kind = ExpLogKind::Polynomial;
                side.argument = Polynomial::constant(value);
                return Ok(side);
            }
            if !base_is_e && (base.signum() <= 0 || base == Rational::ONE) {
                return Err(StepError::UnsupportedTranscendental);
            }
            side.kind = ExpLogKind::Power;
            side.base = base;
            side.base_is_e = base_is_e;
            side.argument = polynomial_argument(exponent_text)?;
            return Ok(side);
        }
    }
    side.kind = ExpLogKind::Polynomial;
    side.argument = polynomial_argument(&text)?;
    Ok(side)
}

fn has_exp_log(input: &str) -> bool {
    if input.contains("log(") || input.contains("ln(") || input.contains("exp(") {
        return true;
    }
    let bytes = input.as_bytes();
    for i in 0..bytes.len().saturating_sub(1) {
        if bytes[i] != b'^' {
            continue;
        }
        let mut j = i + 1;
        while j < bytes.len() && bytes[j] == b' ' {
            j += 1;
        }
        if j < bytes.len() && bytes[j] == b'(' {
            if let Some(close) = input[j..].find(')').map(|k| k + j) {
                if input[j + 1..close].contains('x') {
                    return true;
                }
            }
        } else if j < bytes.len()
            && (bytes[j] == b'x'
                || (bytes[j] == b'-' && j + 1 < bytes.len() && bytes[j + 1] == b'x'))
        {
            return true;
        }
    }
    false
}

fn prime_factors(value: i128) -> Result<std::collections::BTreeMap<i128, i32>, StepError> {
    let mut factors = std::collections::BTreeMap::new();
    let mut remaining = value.checked_abs().ok_or(StepError::Overflow)?;
    if remaining <= 1 {
        return Ok(factors);
    }
    if remaining >= (1i128 << 31) {
        return Err(StepError::Overflow);
    }
    let mut prime = 2i128;
    while prime <= remaining / prime {
        while remaining % prime == 0 {
            *factors.entry(prime).or_insert(0) += 1;
            remaining /= prime;
        }
        prime += 1;
    }
    if remaining > 1 {
        *factors.entry(remaining).or_insert(0) += 1;
    }
    Ok(factors)
}

fn rational_factors(value: Rational) -> Result<std::collections::BTreeMap<i128, i32>, StepError> {
    let mut factors = prime_factors(value.numer())?;
    for (prime, power) in prime_factors(value.denom())? {
        *factors.entry(prime).or_insert(0) -= power;
    }
    Ok(factors)
}

fn checked_pow(base: i128, exponent: u32) -> Result<i128, StepError> {
    let mut result = 1i128;
    for _ in 0..exponent {
        result = result.checked_mul(base).ok_or(StepError::Overflow)?;
    }
    Ok(result)
}

/// `base^exponent` exactly, or None when it is irrational.
fn rational_power(base: Rational, exponent: Rational) -> Result<Option<Rational>, StepError> {
    if base.signum() <= 0 || base == Rational::ONE {
        return Err(StepError::UnsupportedTranscendental);
    }
    if exponent.is_zero() {
        return Ok(Some(Rational::ONE));
    }
    let factors = rational_factors(base)?;
    let numerator_power = exponent.numer();
    let denominator_power = exponent.denom();
    let mut numerator = Rational::ONE;
    let mut denominator = Rational::ONE;
    for (prime, power) in factors {
        let scaled = (power as i128).checked_mul(numerator_power).ok_or(StepError::Overflow)?;
        if scaled % denominator_power != 0 {
            return Ok(None);
        }
        let scaled = scaled / denominator_power;
        if !(-64..=64).contains(&scaled) {
            return Err(StepError::Overflow);
        }
        let factor = checked_pow(prime, u32::try_from(scaled.unsigned_abs()).map_err(|_| StepError::Overflow)?)?;
        if scaled > 0 {
            numerator = numerator.times(Rational::from_int(factor)).ok_or(StepError::Overflow)?;
        } else {
            denominator = denominator.times(Rational::from_int(factor)).ok_or(StepError::Overflow)?;
        }
    }
    Ok(Some(numerator.over(denominator).ok_or(StepError::Overflow)?))
}

/// `log_base(value)` exactly, or None when it is irrational.
fn rational_logarithm(base: Rational, value: Rational) -> Result<Option<Rational>, StepError> {
    if base.signum() <= 0 || base == Rational::ONE {
        return Err(StepError::UnsupportedTranscendental);
    }
    if value.signum() <= 0 {
        return Err(StepError::UnsupportedTranscendental);
    }
    if value == Rational::ONE {
        return Ok(Some(Rational::ZERO));
    }
    let base_factors = rational_factors(base)?;
    let value_factors = rational_factors(value)?;
    let mut primes = std::collections::BTreeSet::new();
    primes.extend(base_factors.keys().copied());
    primes.extend(value_factors.keys().copied());
    let mut ratio: Option<Rational> = None;
    for prime in primes {
        let base_power = base_factors.get(&prime).copied().unwrap_or(0);
        let value_power = value_factors.get(&prime).copied().unwrap_or(0);
        if base_power == 0 {
            if value_power != 0 {
                return Ok(None);
            }
            continue;
        }
        let candidate = Rational::from_int(value_power as i128)
            .over(Rational::from_int(base_power as i128))
            .ok_or(StepError::Overflow)?;
        match ratio {
            None => ratio = Some(candidate),
            Some(chosen) => {
                let left = (value_power as i128).checked_mul(chosen.denom()).ok_or(StepError::Overflow)?;
                let right = (base_power as i128).checked_mul(chosen.numer()).ok_or(StepError::Overflow)?;
                if left != right {
                    return Ok(None);
                }
            }
        }
    }
    Ok(ratio)
}

fn same_exp_log_base(a: &ExpLogSide, b: &ExpLogSide) -> bool {
    if a.base_is_e != b.base_is_e {
        return false;
    }
    a.base_is_e || a.base == b.base
}

fn no_transcendental_roots() -> Polynomial {
    Polynomial::constant(Rational::ONE)
}

fn log_equals_constant(side: &ExpLogSide, constant: Rational) -> Result<Polynomial, StepError> {
    if side.base_is_e {
        if constant.is_zero() {
            return side.argument.sub(&Polynomial::constant(Rational::ONE)).map_err(StepError::Canon);
        }
        return Err(StepError::UnsupportedTranscendental);
    }
    let value = rational_power(side.base, constant)?.ok_or(StepError::UnsupportedTranscendental)?;
    side.argument.sub(&Polynomial::constant(value)).map_err(StepError::Canon)
}

fn power_equals_constant(side: &ExpLogSide, constant: Rational) -> Result<Polynomial, StepError> {
    if constant.signum() <= 0 {
        return Ok(no_transcendental_roots());
    }
    if constant == Rational::ONE {
        return side.argument.sub(&Polynomial::constant(Rational::ZERO)).map_err(StepError::Canon);
    }
    if side.base_is_e {
        return Err(StepError::UnsupportedTranscendental);
    }
    let exponent = rational_logarithm(side.base, constant)?.ok_or(StepError::UnsupportedTranscendental)?;
    side.argument.sub(&Polynomial::constant(exponent)).map_err(StepError::Canon)
}

fn positive_log_roots(a: &Polynomial, b: &Polynomial) -> Result<Polynomial, StepError> {
    if a.degree().unwrap_or(0) > 2 || b.degree().unwrap_or(0) > 2 {
        return Err(StepError::UnsupportedTranscendental);
    }
    let delta = a.sub(b).map_err(StepError::Canon)?;
    if delta.is_zero() {
        return Err(StepError::UnsupportedTranscendental);
    }
    let (c2, c1, c0) = (delta.coeff(2), delta.coeff(1), delta.coeff(0));
    let mut candidates = Vec::new();
    if c2.is_zero() {
        if !c1.is_zero() {
            let root = c0.negated().ok_or(StepError::Overflow)?.over(c1).ok_or(StepError::Overflow)?;
            candidates.push(root);
        }
    } else {
        let discriminant = c1
            .times(c1)
            .ok_or(StepError::Overflow)?
            .minus(Rational::from_int(4).times(c2).and_then(|v| v.times(c0)).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
        match discriminant.compare(Rational::ZERO).ok_or(StepError::Overflow)? {
            Ordering::Less => return Ok(no_transcendental_roots()),
            Ordering::Equal => candidates.push(c1.negated().ok_or(StepError::Overflow)?.over(Rational::from_int(2).times(c2).ok_or(StepError::Overflow)?).ok_or(StepError::Overflow)?),
            Ordering::Greater => {
                let root = discriminant.exact_sqrt().ok_or(StepError::NoRationalRoots)?;
                let two_c2 = Rational::from_int(2).times(c2).ok_or(StepError::Overflow)?;
                let negative_c1 = c1.negated().ok_or(StepError::Overflow)?;
                candidates.push(negative_c1.plus(root).ok_or(StepError::Overflow)?.over(two_c2).ok_or(StepError::Overflow)?);
                candidates.push(negative_c1.minus(root).ok_or(StepError::Overflow)?.over(two_c2).ok_or(StepError::Overflow)?);
            }
        }
    }
    // Equal arguments must still be strictly positive in the written logs.
    let mut roots = Polynomial::constant(Rational::ONE);
    for candidate in candidates {
        let positive_a = a.evaluate(candidate).is_some_and(|v| v.signum() > 0);
        let positive_b = b.evaluate(candidate).is_some_and(|v| v.signum() > 0);
        if positive_a && positive_b {
            let factor = Polynomial::variable().sub(&Polynomial::constant(candidate)).map_err(StepError::Canon)?;
            roots = roots.mul(&factor).map_err(StepError::Canon)?;
        }
    }
    Ok(roots)
}

/// The real solutions of one exponential or logarithm equation, as the roots
/// of a polynomial. An empty polynomial means "no solution", and a constant
/// one means every x; the caller decides which are valid.
fn exp_log_roots(input: &str) -> Result<Polynomial, StepError> {
    if input.contains("or") {
        return Err(StepError::UnsupportedTranscendental);
    }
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
    let a = parse_exp_log_side(&input[..at])?;
    let b = parse_exp_log_side(&input[at + 1..])?;
    let a_polynomial = a.kind == ExpLogKind::Polynomial;
    let b_polynomial = b.kind == ExpLogKind::Polynomial;
    if a_polynomial && b_polynomial {
        return Err(StepError::UnsupportedTranscendental);
    }
    if a.kind == ExpLogKind::Logarithm && b.kind == ExpLogKind::Logarithm {
        if !same_exp_log_base(&a, &b) {
            return Err(StepError::UnsupportedTranscendental);
        }
        let a_constant = a.argument.is_constant();
        let b_constant = b.argument.is_constant();
        if a_constant && b_constant {
            return Err(StepError::UnsupportedTranscendental);
        }
        if a_constant {
            let value = a.argument.coeff(0);
            if value.signum() <= 0 {
                return Ok(no_transcendental_roots());
            }
            return b.argument.sub(&Polynomial::constant(value)).map_err(StepError::Canon);
        }
        if b_constant {
            let value = b.argument.coeff(0);
            if value.signum() <= 0 {
                return Ok(no_transcendental_roots());
            }
            return a.argument.sub(&Polynomial::constant(value)).map_err(StepError::Canon);
        }
        return positive_log_roots(&a.argument, &b.argument);
    }
    if a.kind == ExpLogKind::Power && b.kind == ExpLogKind::Power {
        if !same_exp_log_base(&a, &b) {
            return Err(StepError::UnsupportedTranscendental);
        }
        return a.argument.sub(&b.argument).map_err(StepError::Canon);
    }
    if a.kind == ExpLogKind::Exponential && b.kind == ExpLogKind::Exponential {
        return a.argument.sub(&b.argument).map_err(StepError::Canon);
    }
    let constant_of = |side: &ExpLogSide| -> Option<Rational> {
        if side.kind == ExpLogKind::Polynomial && side.argument.is_constant() {
            Some(side.argument.coeff(0))
        } else {
            None
        }
    };
    let (transcendental, constant) = if !a_polynomial {
        match constant_of(&b) {
            Some(constant) => (&a, constant),
            None => return Err(StepError::UnsupportedTranscendental),
        }
    } else {
        match constant_of(&a) {
            Some(constant) => (&b, constant),
            None => return Err(StepError::UnsupportedTranscendental),
        }
    };
    match transcendental.kind {
        ExpLogKind::Logarithm => log_equals_constant(transcendental, constant),
        ExpLogKind::Power => power_equals_constant(transcendental, constant),
        ExpLogKind::Exponential => {
            if constant.signum() <= 0 {
                Ok(no_transcendental_roots())
            } else if constant == Rational::ONE {
                transcendental.argument.sub(&Polynomial::constant(Rational::ZERO)).map_err(StepError::Canon)
            } else {
                Err(StepError::UnsupportedTranscendental)
            }
        }
        ExpLogKind::Polynomial => Err(StepError::UnsupportedTranscendental),
    }
}

// ---- Two-variable linear systems ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Linear2 {
    x: Rational,
    y: Rational,
    constant: Rational,
}

/// What the real solution set of a two-equation linear system is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SystemKind {
    /// Exactly one point.
    Unique,
    /// No point satisfies both equations.
    None,
    /// A whole line of points.
    Infinite,
}

fn add_linear(a: Linear2, b: Linear2) -> Result<Linear2, StepError> {
    Ok(Linear2 {
        x: a.x.plus(b.x).ok_or(StepError::Overflow)?,
        y: a.y.plus(b.y).ok_or(StepError::Overflow)?,
        constant: a.constant.plus(b.constant).ok_or(StepError::Overflow)?,
    })
}

fn sub_linear(a: Linear2, b: Linear2) -> Result<Linear2, StepError> {
    Ok(Linear2 {
        x: a.x.minus(b.x).ok_or(StepError::Overflow)?,
        y: a.y.minus(b.y).ok_or(StepError::Overflow)?,
        constant: a.constant.minus(b.constant).ok_or(StepError::Overflow)?,
    })
}

fn scale_linear(value: Linear2, scale: Rational) -> Result<Linear2, StepError> {
    Ok(Linear2 {
        x: value.x.times(scale).ok_or(StepError::Overflow)?,
        y: value.y.times(scale).ok_or(StepError::Overflow)?,
        constant: value.constant.times(scale).ok_or(StepError::Overflow)?,
    })
}

fn multiply_linear(a: Linear2, b: Linear2) -> Result<Linear2, StepError> {
    let a_has_variable = !a.x.is_zero() || !a.y.is_zero();
    let b_has_variable = !b.x.is_zero() || !b.y.is_zero();
    if a_has_variable && b_has_variable {
        return Err(StepError::NotLinearSystem);
    }
    if !a_has_variable {
        return scale_linear(b, a.constant);
    }
    scale_linear(a, b.constant)
}

struct LinearSystemParser<'a> {
    input: &'a str,
    at: usize,
    nesting: u32,
}

impl<'a> LinearSystemParser<'a> {
    fn new(input: &'a str) -> Self {
        LinearSystemParser { input, at: 0, nesting: 0 }
    }

    fn skip_space(&mut self) {
        while matches!(self.input.as_bytes().get(self.at), Some(b' ') | Some(b'\r')) {
            self.at += 1;
        }
    }

    fn take(&mut self, token: u8) -> bool {
        self.skip_space();
        if self.input.as_bytes().get(self.at) == Some(&token) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn primary(&mut self) -> Result<Linear2, StepError> {
        if self.take(b'(') {
            self.nesting += 1;
            if self.nesting > 40 {
                return Err(StepError::NotLinearSystem);
            }
            let value = self.sum()?;
            if !self.take(b')') {
                return Err(StepError::NotLinearSystem);
            }
            self.nesting -= 1;
            return Ok(value);
        }
        self.skip_space();
        let bytes = self.input.as_bytes();
        if self.at >= bytes.len() {
            return Err(StepError::NotLinearSystem);
        }
        if bytes[self.at] == b'x' || bytes[self.at] == b'y' {
            let is_x = bytes[self.at] == b'x';
            self.at += 1;
            return Ok(Linear2 {
                x: if is_x { Rational::ONE } else { Rational::ZERO },
                y: if is_x { Rational::ZERO } else { Rational::ONE },
                constant: Rational::ZERO,
            });
        }
        if bytes[self.at].is_ascii_alphabetic() || !bytes[self.at].is_ascii_digit() {
            return Err(StepError::NotLinearSystem);
        }
        let start = self.at;
        while self.at < bytes.len() && bytes[self.at].is_ascii_digit() {
            self.at += 1;
        }
        let text = &self.input[start..self.at];
        let value: i128 = text.parse().map_err(|_| StepError::Overflow)?;
        Ok(Linear2 { x: Rational::ZERO, y: Rational::ZERO, constant: Rational::from_int(value) })
    }

    fn powered(&mut self) -> Result<Linear2, StepError> {
        let value = self.primary()?;
        if self.take(b'^') {
            return Err(StepError::NotLinearSystem);
        }
        Ok(value)
    }

    fn unary(&mut self) -> Result<Linear2, StepError> {
        if self.take(b'+') {
            return self.unary();
        }
        if self.take(b'-') {
            return scale_linear(self.unary()?, Rational::from_int(-1));
        }
        self.powered()
    }

    fn product(&mut self) -> Result<Linear2, StepError> {
        let mut left = self.unary()?;
        loop {
            if self.take(b'*') {
                left = multiply_linear(left, self.unary()?)?;
                continue;
            }
            if self.take(b'/') {
                let denominator = self.unary()?;
                if !denominator.x.is_zero() || !denominator.y.is_zero() {
                    return Err(StepError::NotLinearSystem);
                }
                if denominator.constant.is_zero() {
                    return Err(StepError::Canon(CanonError::ZeroDivisor));
                }
                let inverse = Rational::ONE.over(denominator.constant).ok_or(StepError::Overflow)?;
                left = scale_linear(left, inverse)?;
                continue;
            }
            return Ok(left);
        }
    }

    fn sum(&mut self) -> Result<Linear2, StepError> {
        let mut left = self.product()?;
        loop {
            if self.take(b'+') {
                left = add_linear(left, self.product()?)?;
            } else if self.take(b'-') {
                left = sub_linear(left, self.product()?)?;
            } else {
                return Ok(left);
            }
        }
    }

    fn parse(&mut self) -> Result<Linear2, StepError> {
        let value = self.sum()?;
        self.skip_space();
        if self.at != self.input.len() {
            return Err(StepError::NotLinearSystem);
        }
        Ok(value)
    }
}

fn system_equation(input: &str) -> Result<Linear2, StepError> {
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
    let left = LinearSystemParser::new(input[..at].trim()).parse()?;
    let right = LinearSystemParser::new(input[at + 1..].trim()).parse()?;
    sub_linear(left, right)
}

/// Classifies exactly two written linear equations in `x` and `y`.
pub fn classify_system(first: &str, second: &str) -> Result<SystemKind, StepError> {
    let a = system_equation(first)?;
    let b = system_equation(second)?;
    let determinant = a
        .x
        .times(b.y)
        .ok_or(StepError::Overflow)?
        .minus(a.y.times(b.x).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    if !determinant.is_zero() {
        return Ok(SystemKind::Unique);
    }
    let a_zero = a.x.is_zero() && a.y.is_zero();
    let b_zero = b.x.is_zero() && b.y.is_zero();
    if a_zero && b_zero {
        return Ok(if a.constant.is_zero() && b.constant.is_zero() { SystemKind::Infinite } else { SystemKind::None });
    }
    if a_zero {
        return Ok(if a.constant.is_zero() { SystemKind::Infinite } else { SystemKind::None });
    }
    if b_zero {
        return Ok(if b.constant.is_zero() { SystemKind::Infinite } else { SystemKind::None });
    }
    // With a zero determinant and two nonzero coefficient rows, the rows are
    // proportional; the system is consistent only when the constants share
    // the same scale.
    let scale = if !a.x.is_zero() { b.x.over(a.x) } else { b.y.over(a.y) }.ok_or(StepError::Overflow)?;
    let same = b.x == scale.times(a.x).ok_or(StepError::Overflow)?
        && b.y == scale.times(a.y).ok_or(StepError::Overflow)?
        && b.constant == scale.times(a.constant).ok_or(StepError::Overflow)?;
    Ok(if same { SystemKind::Infinite } else { SystemKind::None })
}

// ---- Inequalities and interval unions ----
// A solving step may compare two written inequalities. Each side becomes a
// union of intervals with exact rational or quadratic-surd endpoints and
// open/closed flags. A chained form intersects its two halves, `or` unions
// merge, and `!=` is the complement of one point.

const MAX_SIGN_CHART_DEGREE: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Relation {
    Lt,
    Le,
    Gt,
    Ge,
    Ne,
    Eq,
}

impl Relation {
    fn reversed(self) -> Self {
        match self {
            Relation::Lt => Relation::Gt,
            Relation::Le => Relation::Ge,
            Relation::Gt => Relation::Lt,
            Relation::Ge => Relation::Le,
            Relation::Ne => Relation::Ne,
            Relation::Eq => Relation::Eq,
        }
    }
}

struct RelationOp {
    relation: Relation,
    at: usize,
    length: usize,
}

fn top_level_relations(input: &str) -> Vec<RelationOp> {
    let bytes = input.as_bytes();
    let mut ops = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        match c {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'<' | b'>' if depth == 0 => {
                let or_equal = i + 1 < bytes.len() && bytes[i + 1] == b'=';
                let relation = match (c, or_equal) {
                    (b'<', true) => Relation::Le,
                    (b'<', false) => Relation::Lt,
                    (b'>', true) => Relation::Ge,
                    _ => Relation::Gt,
                };
                ops.push(RelationOp { relation, at: i, length: if or_equal { 2 } else { 1 } });
                if or_equal {
                    i += 1;
                }
            }
            b'!' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'=' => {
                ops.push(RelationOp { relation: Relation::Ne, at: i, length: 2 });
                i += 1;
            }
            b'=' if depth == 0 => ops.push(RelationOp { relation: Relation::Eq, at: i, length: 1 }),
            _ => {}
        }
        i += 1;
    }
    ops
}

/// `a + b*sqrt(d)` with rational `a`, `b` and a positive squarefree `d`. This
/// is the exact closure of the roots of every residual quadratic factor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Algebraic {
    rational: Rational,
    radical: Rational,
    radicand: Rational,
}

impl Algebraic {
    fn rational(value: Rational) -> Self {
        Algebraic { rational: value, radical: Rational::ZERO, radicand: Rational::ONE }
    }

    fn new(rational: Rational, radical: Rational, radicand: Rational) -> Result<Self, StepError> {
        if radical.is_zero() || radicand.is_zero() {
            return Ok(Algebraic::rational(rational));
        }
        if radicand.is_negative() {
            return Err(StepError::UnsupportedRelation);
        }
        let product = radicand.numer().checked_mul(radicand.denom()).ok_or(StepError::Overflow)?;
        if !(0..(1i128 << 32)).contains(&product) {
            return Err(StepError::UnsupportedRelation);
        }
        let mut remaining = product;
        let mut square = 1i128;
        let mut factor = 2i128;
        while factor * factor <= remaining {
            let square_factor = factor * factor;
            while remaining % square_factor == 0 {
                remaining /= square_factor;
                square *= factor;
            }
            factor += 1;
        }
        let scalar = Rational::from_int(square)
            .over(Rational::from_int(radicand.denom()))
            .ok_or(StepError::Overflow)?;
        let coefficient = radical.times(scalar).ok_or(StepError::Overflow)?;
        if remaining == 1 {
            return Ok(Algebraic::rational(rational.plus(coefficient).ok_or(StepError::Overflow)?));
        }
        Ok(Algebraic { rational, radical: coefficient, radicand: Rational::from_int(remaining) })
    }

    fn sign(self) -> Result<i32, StepError> {
        if self.radical.is_zero() {
            return Ok(self.rational.signum());
        }
        let ratio = self
            .rational
            .negated()
            .ok_or(StepError::Overflow)?
            .over(self.radical)
            .ok_or(StepError::Overflow)?;
        let mut square_side = 1;
        if !ratio.is_negative() {
            let square = ratio.times(ratio).ok_or(StepError::Overflow)?;
            square_side = match self.radicand.compare(square).ok_or(StepError::Overflow)? {
                Ordering::Greater => 1,
                Ordering::Less => -1,
                Ordering::Equal => 0,
            };
        }
        Ok(if self.radical.is_negative() { -square_side } else { square_side })
    }
}

fn ordering(sign: i32) -> Ordering {
    sign.cmp(&0)
}

fn compare_algebraic(a: Algebraic, b: Algebraic) -> Result<Ordering, StepError> {
    let whole = a.rational.minus(b.rational).ok_or(StepError::Overflow)?;
    if a.radical.is_zero() {
        return Ok(ordering(
            Algebraic { rational: whole, radical: b.radical.negated().ok_or(StepError::Overflow)?, radicand: b.radicand }
                .sign()?,
        ));
    }
    if b.radical.is_zero() {
        return Ok(ordering(Algebraic { rational: whole, radical: a.radical, radicand: a.radicand }.sign()?));
    }
    // a - b = L - R, with one radical on each side. When L and R share a
    // sign, their squares differ by a single radical and are decidable too.
    let left_sign = Algebraic { rational: whole, radical: a.radical, radicand: a.radicand }.sign()?;
    let right_sign = b.radical.signum();
    if left_sign != right_sign {
        return Ok(ordering(if left_sign > right_sign { 1 } else { -1 }));
    }
    if left_sign == 0 {
        return Ok(ordering(if right_sign == 0 { 0 } else { -right_sign }));
    }
    if right_sign == 0 {
        return Ok(ordering(left_sign));
    }
    let square_difference = whole
        .times(whole)
        .ok_or(StepError::Overflow)?
        .plus(a.radical.times(a.radical).ok_or(StepError::Overflow)?.times(a.radicand).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?
        .minus(b.radical.times(b.radical).ok_or(StepError::Overflow)?.times(b.radicand).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    let squared = Algebraic {
        rational: square_difference,
        radical: whole.times(a.radical).ok_or(StepError::Overflow)?.times(Rational::from_int(2)).ok_or(StepError::Overflow)?,
        radicand: a.radicand,
    }
    .sign()?;
    Ok(ordering(if left_sign > 0 { squared } else { -squared }))
}

fn algebraic_bounds(value: Algebraic, bits: u32) -> Result<(Rational, Rational), StepError> {
    if value.radical.is_zero() {
        return Ok((value.rational, value.rational));
    }
    if bits > 120 {
        return Err(StepError::Overflow);
    }
    let scale = Rational::from_int(1i128.checked_shl(bits).ok_or(StepError::Overflow)?);
    let squared_scale = scale.times(scale).ok_or(StepError::Overflow)?;
    let scaled = value.radicand.times(squared_scale).ok_or(StepError::Overflow)?;
    let product = scaled.numer().checked_mul(scaled.denom()).ok_or(StepError::Overflow)?;
    if product < 0 {
        return Err(StepError::Overflow);
    }
    let denominator = scaled.denom() as u128;
    let lower = isqrt(product as u128) / denominator;
    let lower = i128::try_from(lower).map_err(|_| StepError::Overflow)?;
    let low_root = Rational::from_int(lower).over(scale).ok_or(StepError::Overflow)?;
    let high_root = Rational::from_int(lower + 1).over(scale).ok_or(StepError::Overflow)?;
    let whole = value.rational;
    if !value.radical.is_negative() {
        Ok((
            whole.plus(value.radical.times(low_root).ok_or(StepError::Overflow)?).ok_or(StepError::Overflow)?,
            whole.plus(value.radical.times(high_root).ok_or(StepError::Overflow)?).ok_or(StepError::Overflow)?,
        ))
    } else {
        Ok((
            whole.plus(value.radical.times(high_root).ok_or(StepError::Overflow)?).ok_or(StepError::Overflow)?,
            whole.plus(value.radical.times(low_root).ok_or(StepError::Overflow)?).ok_or(StepError::Overflow)?,
        ))
    }
}

/// An exact rational strictly between two distinct algebraic numbers.
fn sample_between(left: Algebraic, right: Algebraic) -> Result<Rational, StepError> {
    for bits in [32u32, 64, 96, 120] {
        let (_, left_high) = algebraic_bounds(left, bits)?;
        let (right_low, _) = algebraic_bounds(right, bits)?;
        if left_high.compare(right_low).ok_or(StepError::Overflow)? == Ordering::Less {
            return left_high.plus(right_low).ok_or(StepError::Overflow)?.over(Rational::from_int(2)).ok_or(StepError::Overflow);
        }
    }
    Err(StepError::UnsupportedRelation)
}

#[derive(Clone, Copy, Debug)]
struct Bound {
    finite: bool,
    value: Algebraic,
    closed: bool,
}

impl Bound {
    fn infinite() -> Self {
        Bound { finite: false, value: Algebraic::rational(Rational::ZERO), closed: false }
    }

    fn finite(value: Algebraic, closed: bool) -> Self {
        Bound { finite: true, value, closed }
    }
}

#[derive(Clone, Copy, Debug)]
struct Interval {
    low: Bound,
    high: Bound,
}

impl Interval {
    fn all() -> Self {
        Interval { low: Bound::infinite(), high: Bound::infinite() }
    }
}

type IntervalSet = Vec<Interval>;

fn empty_interval(interval: &Interval) -> Result<bool, StepError> {
    if !interval.low.finite || !interval.high.finite {
        return Ok(false);
    }
    match compare_algebraic(interval.low.value, interval.high.value)? {
        Ordering::Greater => Ok(true),
        Ordering::Equal => Ok(!(interval.low.closed && interval.high.closed)),
        Ordering::Less => Ok(false),
    }
}

fn no_intervals() -> IntervalSet {
    Vec::new()
}

fn every_real() -> IntervalSet {
    vec![Interval::all()]
}

fn one_interval(interval: Interval) -> Result<IntervalSet, StepError> {
    Ok(if empty_interval(&interval)? { no_intervals() } else { vec![interval] })
}

fn below(root: Algebraic, closed: bool) -> Result<IntervalSet, StepError> {
    one_interval(Interval { low: Bound::infinite(), high: Bound::finite(root, closed) })
}

fn above(root: Algebraic, closed: bool) -> Result<IntervalSet, StepError> {
    one_interval(Interval { low: Bound::finite(root, closed), high: Bound::infinite() })
}

fn compare_lower(a: Bound, b: Bound) -> Result<Ordering, StepError> {
    if !a.finite && !b.finite {
        return Ok(Ordering::Equal);
    }
    if !a.finite {
        return Ok(Ordering::Less);
    }
    if !b.finite {
        return Ok(Ordering::Greater);
    }
    let compared = compare_algebraic(a.value, b.value)?;
    if compared != Ordering::Equal || a.closed == b.closed {
        return Ok(compared);
    }
    Ok(if a.closed { Ordering::Less } else { Ordering::Greater })
}

fn compare_upper(a: Bound, b: Bound) -> Result<Ordering, StepError> {
    if !a.finite && !b.finite {
        return Ok(Ordering::Equal);
    }
    if !a.finite {
        return Ok(Ordering::Greater);
    }
    if !b.finite {
        return Ok(Ordering::Less);
    }
    let compared = compare_algebraic(a.value, b.value)?;
    if compared != Ordering::Equal || a.closed == b.closed {
        return Ok(compared);
    }
    Ok(if a.closed { Ordering::Greater } else { Ordering::Less })
}

fn sort_fallible<T>(items: &mut [T], mut cmp: impl FnMut(&T, &T) -> Result<Ordering, StepError>) -> Result<(), StepError> {
    for i in 1..items.len() {
        let mut j = i;
        while j > 0 && cmp(&items[j - 1], &items[j])? == Ordering::Greater {
            items.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

fn normalize_intervals(mut intervals: IntervalSet) -> Result<IntervalSet, StepError> {
    let mut kept = Vec::with_capacity(intervals.len());
    for interval in intervals.drain(..) {
        if !empty_interval(&interval)? {
            kept.push(interval);
        }
    }
    sort_fallible(&mut kept, |a, b| {
        let low = compare_lower(a.low, b.low)?;
        if low != Ordering::Equal {
            return Ok(low);
        }
        compare_upper(a.high, b.high)
    })?;
    let mut merged: IntervalSet = Vec::new();
    for interval in kept {
        let Some(last) = merged.last_mut() else {
            merged.push(interval);
            continue;
        };
        let touches = if !last.high.finite || !interval.low.finite {
            true
        } else {
            match compare_algebraic(last.high.value, interval.low.value)? {
                Ordering::Greater => true,
                Ordering::Equal => last.high.closed || interval.low.closed,
                Ordering::Less => false,
            }
        };
        if !touches {
            merged.push(interval);
            continue;
        }
        if !last.high.finite {
            continue;
        }
        if !interval.high.finite {
            last.high = interval.high;
            continue;
        }
        match compare_algebraic(interval.high.value, last.high.value)? {
            Ordering::Greater => last.high = interval.high,
            Ordering::Equal if interval.high.closed => last.high = interval.high,
            _ => {}
        }
    }
    Ok(merged)
}

fn union_intervals(a: &IntervalSet, b: &IntervalSet) -> Result<IntervalSet, StepError> {
    let mut combined = a.clone();
    combined.extend_from_slice(b);
    normalize_intervals(combined)
}

fn max_lower(a: Bound, b: Bound) -> Result<Bound, StepError> {
    if !a.finite {
        return Ok(b);
    }
    if !b.finite {
        return Ok(a);
    }
    match compare_algebraic(a.value, b.value)? {
        Ordering::Greater => Ok(a),
        Ordering::Less => Ok(b),
        Ordering::Equal => Ok(Bound { closed: a.closed && b.closed, ..a }),
    }
}

fn min_upper(a: Bound, b: Bound) -> Result<Bound, StepError> {
    if !a.finite {
        return Ok(b);
    }
    if !b.finite {
        return Ok(a);
    }
    match compare_algebraic(a.value, b.value)? {
        Ordering::Less => Ok(a),
        Ordering::Greater => Ok(b),
        Ordering::Equal => Ok(Bound { closed: a.closed && b.closed, ..a }),
    }
}

fn intersect_interval(a: &Interval, b: &Interval) -> Result<Interval, StepError> {
    Ok(Interval { low: max_lower(a.low, b.low)?, high: min_upper(a.high, b.high)? })
}

fn intersect_intervals(a: &IntervalSet, b: &IntervalSet) -> Result<IntervalSet, StepError> {
    let mut result = Vec::new();
    for left in a {
        for right in b {
            let candidate = intersect_interval(left, right)?;
            if !empty_interval(&candidate)? {
                result.push(candidate);
            }
        }
    }
    normalize_intervals(result)
}

fn same_bound(a: Bound, b: Bound) -> Result<bool, StepError> {
    if a.finite != b.finite {
        return Ok(false);
    }
    if !a.finite {
        return Ok(true);
    }
    Ok(compare_algebraic(a.value, b.value)? == Ordering::Equal && a.closed == b.closed)
}

fn same_intervals(a: &IntervalSet, b: &IntervalSet) -> Result<bool, StepError> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for (left, right) in a.iter().zip(b) {
        if !same_bound(left.low, right.low)? || !same_bound(left.high, right.high)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn compare_zero(value: Rational, op: Relation) -> bool {
    let sign = value.signum();
    match op {
        Relation::Lt => sign < 0,
        Relation::Le => sign <= 0,
        Relation::Gt => sign > 0,
        Relation::Ge => sign >= 0,
        Relation::Ne => sign != 0,
        Relation::Eq => sign == 0,
    }
}

fn bound_relation(bound: Algebraic, op: Relation) -> Result<IntervalSet, StepError> {
    match op {
        Relation::Lt => below(bound, false),
        Relation::Le => below(bound, true),
        Relation::Gt => above(bound, false),
        Relation::Ge => above(bound, true),
        Relation::Ne => union_intervals(&below(bound, false)?, &above(bound, false)?),
        Relation::Eq => Err(StepError::MixedSolutionKinds),
    }
}

fn evaluate_polynomial(poly: &Polynomial, at: Rational) -> Result<Rational, StepError> {
    poly.evaluate(at).ok_or(StepError::Overflow)
}

/// The exact roots of a squarefree polynomial of degree up to six whose real
/// roots are rational or quadratic surds. Anything else abstains.
fn algebraic_roots(distinct: &Polynomial) -> Result<Vec<Algebraic>, StepError> {
    let mut roots: Vec<Algebraic> = Vec::new();
    if distinct.real_roots().map_err(StepError::Canon)? == 0 {
        return Ok(roots);
    }
    let mut residual = distinct.clone();
    let x = Polynomial::variable();
    let mut rational = rational_roots(distinct).map_err(StepError::Canon)?;
    rational.sort_by(|a, b| a.compare(*b).unwrap_or(Ordering::Equal));
    rational.dedup();
    for root in rational {
        roots.push(Algebraic::rational(root));
        let factor = x.sub(&Polynomial::constant(root)).map_err(StepError::Canon)?;
        residual = residual.div_exact(&factor).map_err(StepError::Canon)?;
    }
    match residual.degree().unwrap_or(0) {
        2 => {
            let (a, b, c) = (residual.coeff(2), residual.coeff(1), residual.coeff(0));
            let discriminant = b
                .times(b)
                .ok_or(StepError::Overflow)?
                .minus(Rational::from_int(4).times(a).and_then(|v| v.times(c)).ok_or(StepError::Overflow)?)
                .ok_or(StepError::Overflow)?;
            let two_a = Rational::from_int(2).times(a).ok_or(StepError::Overflow)?;
            let negative_b = b.negated().ok_or(StepError::Overflow)?;
            match discriminant.compare(Rational::ZERO).ok_or(StepError::Overflow)? {
                Ordering::Greater => {
                    if let Some(root) = discriminant.exact_sqrt() {
                        roots.push(Algebraic::rational(negative_b.plus(root).ok_or(StepError::Overflow)?.over(two_a).ok_or(StepError::Overflow)?));
                        roots.push(Algebraic::rational(negative_b.minus(root).ok_or(StepError::Overflow)?.over(two_a).ok_or(StepError::Overflow)?));
                    } else {
                        roots.push(Algebraic::new(negative_b.over(two_a).ok_or(StepError::Overflow)?, Rational::ONE.over(two_a).ok_or(StepError::Overflow)?, discriminant)?);
                        roots.push(Algebraic::new(negative_b.over(two_a).ok_or(StepError::Overflow)?, Rational::from_int(-1).over(two_a).ok_or(StepError::Overflow)?, discriminant)?);
                    }
                }
                Ordering::Equal => {
                    roots.push(Algebraic::rational(negative_b.over(two_a).ok_or(StepError::Overflow)?));
                }
                Ordering::Less => {}
            }
        }
        1 => {
            let root = residual.coeff(0).negated().ok_or(StepError::Overflow)?.over(residual.coeff(1)).ok_or(StepError::Overflow)?;
            roots.push(Algebraic::rational(root));
        }
        0 => {}
        _ => return Err(StepError::UnsupportedRelation),
    }
    sort_fallible(&mut roots, |a, b| compare_algebraic(*a, *b))?;
    let mut unique: Vec<Algebraic> = Vec::with_capacity(roots.len());
    for root in roots {
        if let Some(last) = unique.last() {
            if compare_algebraic(*last, root)? == Ordering::Equal {
                continue;
            }
        }
        unique.push(root);
    }
    if unique.len() != distinct.real_roots().map_err(StepError::Canon)? {
        return Err(StepError::UnsupportedRelation);
    }
    Ok(unique)
}

/// The sign chart of the written polynomial, sampled between its exact roots.
/// It is sampled on the written polynomial, not its squarefree part: a
/// repeated root keeps its multiplicity, which `x^2 <= 0` depends on.
fn polynomial_set(numerator: &Polynomial, op: Relation) -> Result<IntervalSet, StepError> {
    let distinct = numerator.squarefree().map_err(StepError::Canon)?;
    let order = distinct.degree().unwrap_or(0);
    if !(1..=MAX_SIGN_CHART_DEGREE).contains(&order) {
        return Err(StepError::UnsupportedRelation);
    }
    let roots = algebraic_roots(&distinct)?;
    let mut samples = Vec::new();
    if roots.is_empty() {
        samples.push(Rational::ZERO);
    } else {
        let (first_low, _) = algebraic_bounds(roots[0], 32)?;
        samples.push(first_low.minus(Rational::ONE).ok_or(StepError::Overflow)?);
        for pair in roots.windows(2) {
            samples.push(sample_between(pair[0], pair[1])?);
        }
        let (_, last_high) = algebraic_bounds(roots[roots.len() - 1], 32)?;
        samples.push(last_high.plus(Rational::ONE).ok_or(StepError::Overflow)?);
    }
    let mut result = Vec::new();
    for (i, sample) in samples.iter().enumerate() {
        let value = evaluate_polynomial(numerator, *sample)?;
        let sign = value.signum();
        let include = match op {
            Relation::Lt | Relation::Le => sign < 0,
            Relation::Gt | Relation::Ge => sign > 0,
            Relation::Ne => true,
            Relation::Eq => false,
        };
        if !include {
            continue;
        }
        let mut interval = Interval::all();
        if i > 0 {
            interval.low = Bound::finite(roots[i - 1], false);
        }
        if i < roots.len() {
            interval.high = Bound::finite(roots[i], false);
        }
        result.push(interval);
    }
    // `<=`/`>=` also include the roots themselves, where the value is zero.
    if matches!(op, Relation::Le | Relation::Ge) {
        for root in &roots {
            result.push(Interval { low: Bound::finite(*root, true), high: Bound::finite(*root, true) });
        }
    }
    normalize_intervals(result)
}

fn constraint_set(left: &str, op: Relation, right: &str) -> Result<IntervalSet, StepError> {
    let left_compact = strip_spaces(left);
    let right_compact = strip_spaces(right);
    if left_compact == "x" || right_compact == "x" {
        if left_compact == "x" {
            return bound_relation(parse_bound(right)?, op);
        }
        return bound_relation(parse_bound(left)?, op.reversed());
    }
    if has_radical(left) || has_radical(right) {
        return Err(StepError::UnsupportedRelation);
    }
    let delta = RationalFunction::from_expr(&parse(left).map_err(StepError::Parse)?)
        .map_err(StepError::Canon)?
        .add(&RationalFunction::from_expr(&parse(right).map_err(StepError::Parse)?).map_err(StepError::Canon)?, true)
        .map_err(StepError::Canon)?;
    if !delta.denominator.is_constant() {
        return Err(StepError::UnsupportedRelation);
    }
    let denominator = delta.denominator.coeff(0);
    if denominator.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    let mut numerator = delta.numerator;
    if denominator.is_negative() {
        numerator = numerator.neg().map_err(StepError::Canon)?;
    }
    if numerator.degree().unwrap_or(0) >= 2 {
        return polynomial_set(&numerator, op);
    }
    let (q, p) = (numerator.coeff(0), numerator.coeff(1));
    if p.is_zero() {
        return Ok(if compare_zero(q, op) { every_real() } else { no_intervals() });
    }
    let root = q.negated().ok_or(StepError::Overflow)?.over(p).ok_or(StepError::Overflow)?;
    let positive = p.signum() > 0;
    let root = Algebraic::rational(root);
    match op {
        Relation::Ne => union_intervals(&below(root, false)?, &above(root, false)?),
        Relation::Lt => if positive { below(root, false) } else { above(root, false) },
        Relation::Le => if positive { below(root, true) } else { above(root, true) },
        Relation::Gt => if positive { above(root, false) } else { below(root, false) },
        Relation::Ge => if positive { above(root, true) } else { below(root, true) },
        Relation::Eq => Err(StepError::MixedSolutionKinds),
    }
}

fn relation_set(input: &str) -> Result<IntervalSet, StepError> {
    let ops = top_level_relations(input);
    if ops.is_empty() || ops.len() > 2 {
        return Err(StepError::UnsupportedRelation);
    }
    let mut operands = Vec::new();
    let mut start = 0;
    for op in &ops {
        operands.push(&input[start..op.at]);
        start = op.at + op.length;
    }
    operands.push(&input[start..]);
    if ops.iter().any(|op| op.relation == Relation::Eq) {
        return Err(StepError::MixedSolutionKinds);
    }
    let mut result = constraint_set(operands[0], ops[0].relation, operands[1])?;
    if ops.len() == 2 {
        if ops[0].relation == Relation::Ne || ops[1].relation == Relation::Ne {
            return Err(StepError::UnsupportedRelation);
        }
        result = intersect_intervals(&result, &constraint_set(operands[1], ops[1].relation, operands[2])?)?;
    }
    Ok(result)
}

fn solve_intervals(input: &str) -> Result<IntervalSet, StepError> {
    let mut result = no_intervals();
    for piece in split_disjunction(input)? {
        result = union_intervals(&result, &relation_set(piece)?)?;
    }
    normalize_intervals(result)
}

/// Whether a rational point lies in the set. Exact, through the same
/// algebraic comparison the endpoints use.
fn contains_point(set: &IntervalSet, point: Rational) -> Result<bool, StepError> {
    let value = Algebraic::rational(point);
    for interval in set {
        let low = if interval.low.finite { compare_algebraic(value, interval.low.value)? } else { Ordering::Greater };
        let high = if interval.high.finite { compare_algebraic(value, interval.high.value)? } else { Ordering::Less };
        let above = low == Ordering::Greater || (low == Ordering::Equal && interval.low.closed);
        let below = high == Ordering::Less || (high == Ordering::Equal && interval.high.closed);
        if above && below {
            return Ok(true);
        }
    }
    Ok(false)
}

fn rational_witness_intervals(a: &IntervalSet, b: &IntervalSet) -> Result<Option<Rational>, StepError> {
    let mut candidates = Vec::new();
    for set in [a, b] {
        for interval in set {
            let mut push = |bound: Bound| {
                if bound.finite && bound.value.radical.is_zero() {
                    candidates.push(bound.value.rational);
                }
            };
            push(interval.low);
            push(interval.high);
        }
    }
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
        if contains_point(a, candidate)? != contains_point(b, candidate)? {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

struct BoundParser<'a> {
    input: &'a str,
    at: usize,
    nesting: u32,
}

impl<'a> BoundParser<'a> {
    fn space(&mut self) {
        while matches!(self.input.as_bytes().get(self.at), Some(b' ') | Some(b'\r')) {
            self.at += 1;
        }
    }

    fn take(&mut self, token: u8) -> bool {
        self.space();
        if self.input.as_bytes().get(self.at) == Some(&token) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn consume(&mut self, text: &str) -> bool {
        self.space();
        if self.input[self.at..].starts_with(text) {
            self.at += text.len();
            true
        } else {
            false
        }
    }

    fn integer(&mut self) -> Result<i128, StepError> {
        self.space();
        let bytes = self.input.as_bytes();
        let start = self.at;
        while self.at < bytes.len() && bytes[self.at].is_ascii_digit() {
            self.at += 1;
        }
        if start == self.at {
            return Err(StepError::UnsupportedRelation);
        }
        self.input[start..self.at].parse().map_err(|_| StepError::Overflow)
    }

    fn rational_inside(&mut self) -> Result<Rational, StepError> {
        let numerator = self.integer()?;
        if !self.take(b'/') {
            return Ok(Rational::from_int(numerator));
        }
        let denominator = self.integer()?;
        if denominator == 0 {
            return Err(StepError::Canon(CanonError::ZeroDivisor));
        }
        Rational::new(numerator, denominator).ok_or(StepError::Overflow)
    }

    fn primary(&mut self) -> Result<Algebraic, StepError> {
        if self.take(b'(') {
            self.nesting += 1;
            if self.nesting > 40 {
                return Err(StepError::UnsupportedRelation);
            }
            let value = self.sum()?;
            if !self.take(b')') {
                return Err(StepError::UnsupportedRelation);
            }
            self.nesting -= 1;
            return Ok(value);
        }
        if self.consume("sqrt") {
            if !self.take(b'(') {
                return Err(StepError::UnsupportedRelation);
            }
            let radicand = self.rational_inside()?;
            if !self.take(b')') {
                return Err(StepError::UnsupportedRelation);
            }
            return Algebraic::new(Rational::ZERO, Rational::ONE, radicand);
        }
        Ok(Algebraic::rational(Rational::from_int(self.integer()?)))
    }

    fn unary(&mut self) -> Result<Algebraic, StepError> {
        if self.take(b'+') {
            return self.unary();
        }
        if self.take(b'-') {
            let value = self.unary()?;
            return Ok(Algebraic {
                rational: value.rational.negated().ok_or(StepError::Overflow)?,
                radical: value.radical.negated().ok_or(StepError::Overflow)?,
                radicand: value.radicand,
            });
        }
        self.primary()
    }

    fn product(&mut self) -> Result<Algebraic, StepError> {
        let mut left = self.unary()?;
        loop {
            if self.take(b'*') {
                left = multiply_algebraic(left, self.unary()?)?;
            } else if self.take(b'/') {
                left = divide_algebraic(left, self.unary()?)?;
            } else {
                return Ok(left);
            }
        }
    }

    fn sum(&mut self) -> Result<Algebraic, StepError> {
        let mut left = self.product()?;
        loop {
            if self.take(b'+') {
                left = add_algebraic(left, self.product()?)?;
            } else if self.take(b'-') {
                let right = self.product()?;
                left = add_algebraic(left, Algebraic {
                    rational: right.rational.negated().ok_or(StepError::Overflow)?,
                    radical: right.radical.negated().ok_or(StepError::Overflow)?,
                    radicand: right.radicand,
                })?;
            } else {
                return Ok(left);
            }
        }
    }
}

fn add_algebraic(a: Algebraic, b: Algebraic) -> Result<Algebraic, StepError> {
    if a.radical.is_zero() {
        return Algebraic::new(a.rational.plus(b.rational).ok_or(StepError::Overflow)?, b.radical, b.radicand);
    }
    if b.radical.is_zero() {
        return Algebraic::new(a.rational.plus(b.rational).ok_or(StepError::Overflow)?, a.radical, a.radicand);
    }
    if a.radicand != b.radicand {
        return Err(StepError::UnsupportedRelation);
    }
    Algebraic::new(
        a.rational.plus(b.rational).ok_or(StepError::Overflow)?,
        a.radical.plus(b.radical).ok_or(StepError::Overflow)?,
        a.radicand,
    )
}

fn multiply_algebraic(a: Algebraic, b: Algebraic) -> Result<Algebraic, StepError> {
    if a.radical.is_zero() {
        return Algebraic::new(
            a.rational.times(b.rational).ok_or(StepError::Overflow)?,
            a.rational.times(b.radical).ok_or(StepError::Overflow)?,
            b.radicand,
        );
    }
    if b.radical.is_zero() {
        return Algebraic::new(
            b.rational.times(a.rational).ok_or(StepError::Overflow)?,
            b.rational.times(a.radical).ok_or(StepError::Overflow)?,
            a.radicand,
        );
    }
    if a.radicand != b.radicand {
        return Err(StepError::UnsupportedRelation);
    }
    let rational = a
        .rational
        .times(b.rational)
        .ok_or(StepError::Overflow)?
        .plus(a.radical.times(b.radical).ok_or(StepError::Overflow)?.times(a.radicand).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    let radical = a
        .rational
        .times(b.radical)
        .ok_or(StepError::Overflow)?
        .plus(b.rational.times(a.radical).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    Algebraic::new(rational, radical, a.radicand)
}

fn divide_algebraic(a: Algebraic, b: Algebraic) -> Result<Algebraic, StepError> {
    if !b.radical.is_zero() {
        return Err(StepError::UnsupportedRelation);
    }
    if b.rational.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    let inverse = Rational::ONE.over(b.rational).ok_or(StepError::Overflow)?;
    Algebraic::new(
        a.rational.times(inverse).ok_or(StepError::Overflow)?,
        a.radical.times(inverse).ok_or(StepError::Overflow)?,
        a.radicand,
    )
}

fn parse_bound(input: &str) -> Result<Algebraic, StepError> {
    let mut parser = BoundParser { input, at: 0, nesting: 0 };
    let value = parser.sum()?;
    parser.space();
    if parser.at != input.len() {
        return Err(StepError::UnsupportedRelation);
    }
    Ok(value)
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
                // 2(x+1), (x+1)(x-2). A number after a number stays invalid.
                Some('x') | Some('(') => {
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
            return Ok(Expr::Pow(Box::new(base), self.exponent()?));
        }
        if self.peek().is_some_and(is_superscript) {
            return Ok(Expr::Pow(Box::new(base), self.superscript()?));
        }
        Ok(base)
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
        // x^0 is undefined at 0 while 1 is defined everywhere, so their
        // written domains differ and equivalence refuses rather than guessing.
        assert_eq!(equivalent(&parse("x^0").unwrap(), &parse("1").unwrap()), Err(CanonError::DomainNotProvenEqual));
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
    fn wrong_steps_come_with_exact_counterexamples() {
        assert_eq!(
            check_step("2(x+3)=14", "2x+3=14"),
            Step::Wrong { counterexample: Rational::from_int(4) }
        );
        assert_eq!(
            check_step("2x+6=14", "2x=14"),
            Step::Wrong { counterexample: Rational::from_int(4) }
        );
        assert_eq!(check_step("x=4", "x=5"), Step::Wrong { counterexample: Rational::from_int(4) });
        assert_eq!(
            check_step("3x=2", "x=0.6"),
            Step::Wrong { counterexample: Rational::new(2, 3).unwrap() }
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
        assert_eq!(check_step("x^2=9", "x=3"), Step::Wrong { counterexample: Rational::from_int(-3) });
        assert_eq!(check_step("x^2=9", "x=-3"), Step::Wrong { counterexample: Rational::from_int(3) });
        assert_eq!(check_step("x^2-5x+6=0", "x=2"), Step::Wrong { counterexample: Rational::from_int(3) });
        assert_eq!(check_step("x=3", "x^2=9"), Step::Wrong { counterexample: Rational::from_int(-3) });
    }

    #[test]
    fn unsupported_steps_stay_unsupported() {
        assert_eq!(check_step("x^3=8", "x=2"), Step::Right);
        assert_eq!(check_step("x^2=2", "x=1.414"), Step::Wrong { counterexample: Rational::new(707, 500).unwrap() });
        assert_eq!(check_step("x^2+1=0", "x=1"), Step::Wrong { counterexample: Rational::from_int(1) });
        assert_eq!(check_step("2x+3", "2x=4"), Step::Unsupported(StepError::NoEquals));
        assert_eq!(check_step("x==3", "x=3"), Step::Unsupported(StepError::ManyEquals));
        assert_eq!(check_step("x=", "x=3"), Step::Unsupported(StepError::EmptySide));
        assert_eq!(check_step("x+y=3", "x=3"), Step::Unsupported(StepError::Parse(ParseError::MultipleVariables)));
        assert_eq!(check_step("1/x=2", "x=1/2"), Step::Right);
        assert_eq!(check_step("x=1 or x=2", "x=2 or x=1"), Step::Right);
        assert_eq!(check_step("x=1 or x=2", "x=1"), Step::Wrong { counterexample: Rational::from_int(2) });
        assert_eq!(check_step("x!=1", "x<1 or x>1"), Step::Right);
        assert_eq!(check_step("x^2<4", "-2<x<2"), Step::Right);
        assert_eq!(check_step("x^2<4", "x<2"), Step::Wrong { counterexample: Rational::from_int(-2) });
        assert_eq!(check_step("x^2<=4", "x<2"), Step::Wrong { counterexample: Rational::from_int(2) });
        assert_eq!(check_step("x<2", "x^2=4"), Step::Unsupported(StepError::MixedSolutionKinds));
        assert_eq!(check_step("sqrt(x)=2", "x=4"), Step::Right);
        assert_eq!(check_step("sqrt(x)=2", "x=2"), Step::Wrong { counterexample: Rational::from_int(4) });
        assert_eq!(check_step("0=0", "0=0"), Step::Right);
    }

    #[test]
    fn rational_function_domains_are_tracked() {
        assert_eq!(equivalent(&parse("(x^2-1)/(x-1)").unwrap(), &parse("x+1").unwrap()), Err(CanonError::DomainNotProvenEqual));
        assert_eq!(equivalent(&parse("x/x").unwrap(), &parse("1").unwrap()), Err(CanonError::DomainNotProvenEqual));
        assert_eq!(equivalent(&parse("x/x").unwrap(), &parse("2").unwrap()), Ok(false));
        assert_eq!(equivalent(&parse("1/x + 1/x").unwrap(), &parse("2/x").unwrap()), Ok(true));
        assert_eq!(equivalent(&parse("x^-2").unwrap(), &parse("1/x^2").unwrap()), Ok(true));
        assert_eq!(equivalent(&parse("1/(x-x)").unwrap(), &parse("0").unwrap()), Err(CanonError::ZeroDivisor));
    }

    #[test]
    fn answer_lists_are_unions() {
        assert_eq!(check_step("x=1 or x=2", "x=2 or x=1"), Step::Right);
        assert_eq!(check_step("(x-1)(x-2)=0", "x=1 or x=2"), Step::Right);
        assert_eq!(check_step("x=1 or x=2", "x=1 or x=3"), Step::Wrong { counterexample: Rational::from_int(2) });
        assert_eq!(check_step("x/x=1", "0=0"), Step::Wrong { counterexample: Rational::ZERO });
    }

    #[test]
    fn inequalities_compare_exact_interval_sets() {
        assert_eq!(check_step("2x+1<=5", "x<=2"), Step::Right);
        assert_eq!(check_step("2x+1<=5", "x<2"), Step::Wrong { counterexample: Rational::from_int(2) });
        assert_eq!(check_step("x^2<4", "-2<x<2"), Step::Right);
        assert_eq!(check_step("x^2>=4", "x<=-2 or x>=2"), Step::Right);
        assert_eq!(check_step("x^2<2", "-sqrt(2)<x<sqrt(2)"), Step::Right);
        assert_eq!(check_step("x^2-2>0", "x<-sqrt(2) or x>sqrt(2)"), Step::Right);
        assert_eq!(check_step("x!=1", "x<1 or x>1"), Step::Right);
        assert_eq!(check_step("x^2-5x+6<0", "2<x<3"), Step::Right);
        assert_eq!(check_step("(x-1)(x-2)(x-3)<0", "x<1 or 2<x<3"), Step::Right);
        assert_eq!(check_step("x^2<=0", "x<=0"), Step::Wrong { counterexample: Rational::from_int(-1) });
        assert_eq!(check_step("x<2", "x<3"), Step::Wrong { counterexample: Rational::from_int(2) });
    }

    #[test]
    fn systems_are_classified_exactly() {
        assert_eq!(classify_system("x+y=3", "x-y=1"), Ok(SystemKind::Unique));
        assert_eq!(classify_system("x+y=3", "2*x+2*y=6"), Ok(SystemKind::Infinite));
        assert_eq!(classify_system("x+y=3", "x+y=4"), Ok(SystemKind::None));
        assert_eq!(classify_system("x=1", "x=2"), Ok(SystemKind::None));
        assert_eq!(classify_system("0=0", "0=0"), Ok(SystemKind::Infinite));
        assert_eq!(classify_system("1/2*x+y=1", "x-y=2"), Ok(SystemKind::Unique));
        // The same line written twice still has a line of solutions.
        assert_eq!(classify_system("1/2*x=1", "x=2"), Ok(SystemKind::Infinite));
        assert_eq!(classify_system("x*y=1", "x+y=2"), Err(StepError::NotLinearSystem));
        assert_eq!(classify_system("x^2=1", "x=1"), Err(StepError::NotLinearSystem));
    }

    #[test]
    fn radical_equations_keep_written_domains() {
        assert_eq!(check_step("sqrt(x)=2", "x=4"), Step::Right);
        // Squaring gives x=2 and x=5, but x=2 fails sqrt(x-1)=x-3.
        assert_eq!(check_step("sqrt(x-1)=x-3", "x=5"), Step::Right);
        assert_eq!(check_step("sqrt(x-1)=x-3", "x=2 or x=5"), Step::Wrong { counterexample: Rational::from_int(2) });
        assert_eq!(check_step("sqrt(x)=x-2", "x=4"), Step::Right);
        assert_eq!(check_step("sqrt(x)=x-2", "x=1 or x=4"), Step::Wrong { counterexample: Rational::from_int(1) });
        assert_eq!(check_step("sqrt(x+1)=sqrt(2x-1)", "x=2"), Step::Right);
    }

    #[test]
    fn higher_degree_solution_sets_use_sturm_counts() {
        assert_eq!(check_step("x^3-6x^2+11x-6=0", "(x-1)(x-2)(x-3)=0"), Step::Right);
        assert_eq!(check_step("x^3-6x^2+11x-6=0", "x=1 or x=2"), Step::Wrong { counterexample: Rational::from_int(3) });
        assert_eq!(check_step("x^3=8", "x=2"), Step::Right);
        assert_eq!(check_step("x^4-5x^2+4=0", "(x-1)(x+1)(x-2)(x+2)=0"), Step::Right);
        assert_eq!(check_step("x^2+1=0", "x=1 or x=-1"), Step::Wrong { counterexample: Rational::from_int(1) });
    }

    #[test]
    fn identities_and_contradictions_are_solution_sets_too() {
        assert_eq!(check_step("2(x+1)=2x+2", "0=0"), Step::Right);
        assert_eq!(check_step("x+1=x", "0=1"), Step::Right);
        assert_eq!(check_step("x=x", "x=1"), Step::Wrong { counterexample: Rational::ZERO });
    }

    #[test]
    fn exponential_and_log_equations_are_decided_when_exact() {
        assert_eq!(check_step("2^x=8", "x=3"), Step::Right);
        assert_eq!(check_step("2^x=8", "x=2"), Step::Wrong { counterexample: Rational::from_int(3) });
        assert_eq!(check_step("2^x=8", "x=3 or x=4"), Step::Wrong { counterexample: Rational::from_int(4) });
        assert_eq!(check_step("log(x,2)=3", "x=8"), Step::Right);
        assert_eq!(check_step("log(x^2,2)=4", "x=4 or x=-4"), Step::Right);
        assert_eq!(check_step("ln(x)=0", "x=1"), Step::Right);
        assert_eq!(check_step("exp(x)=1", "x=0"), Step::Right);
        // log(x,2)=log(x^2,2) has roots 0 and 1, but x=0 is outside both
        // written log domains, so only x=1 is a solution.
        assert_eq!(check_step("log(x,2)=log(x^2,2)", "x=1"), Step::Right);
        assert_eq!(check_step("log(x,2)=log(x-2,2)", "0=1"), Step::Right);
        assert_eq!(check_step("2^x=3", "x=1"), Step::Unsupported(StepError::UnsupportedTranscendental));
        assert_eq!(check_step("log(x,2)=1/2", "x=1"), Step::Unsupported(StepError::UnsupportedTranscendental));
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
        // 1/x and x^-1 are the same function on the same written domain.
        assert_eq!(equivalent(&parse("1/x").unwrap(), &parse("x^-1").unwrap()), Ok(true));
        // (x^2-1)/(x-1) equals x+1 only away from x=1; the domain differs.
        assert_eq!(equivalent(&parse("(x^2-1)/(x-1)").unwrap(), &parse("x+1").unwrap()), Err(CanonError::DomainNotProvenEqual));
        assert_eq!(equivalent(&parse("x/x").unwrap(), &parse("1").unwrap()), Err(CanonError::DomainNotProvenEqual));
        assert_eq!(equivalent(&parse("x/x").unwrap(), &parse("2").unwrap()), Ok(false));
    }
}
