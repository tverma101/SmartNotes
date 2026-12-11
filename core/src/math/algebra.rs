use super::*;

/// A one-variable polynomial in canonical form: coefficients from the constant
/// term up, with trailing zero terms removed. Zero is the empty vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Polynomial {
    pub(super) coeffs: Vec<Rational>,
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

pub(super) const MAX_DEGREE: usize = 16;
pub(super) const MAX_POWER: u32 = 64;

impl Polynomial {
    pub fn from_expr(e: &Expr) -> Result<Self, CanonError> {
        match e {
            Expr::Number(v) => Ok(Self::constant(*v)),
            Expr::X => Ok(Polynomial {
                coeffs: vec![Rational::ZERO, Rational::ONE],
            }),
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
                    return if *by < 0 {
                        Err(CanonError::ZeroDivisor)
                    } else {
                        Ok(Self::constant(Rational::ZERO))
                    };
                }
                if base.degree() == Some(0) {
                    return base
                        .coeff(0)
                        .pow(*by)
                        .map(Self::constant)
                        .ok_or(CanonError::Overflow);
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
            | Expr::Asin(_)
            | Expr::Acos(_)
            | Expr::Atan(_)
            | Expr::Pi
            | Expr::E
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

    pub(super) fn constant(v: Rational) -> Self {
        Polynomial {
            coeffs: if v.is_zero() { Vec::new() } else { vec![v] },
        }
    }

    pub(super) fn trimmed(mut coeffs: Vec<Rational>) -> Self {
        while coeffs.last().is_some_and(|c| c.is_zero()) {
            coeffs.pop();
        }
        Polynomial { coeffs }
    }

    pub(super) fn add(&self, o: &Self) -> Result<Self, CanonError> {
        let len = self.coeffs.len().max(o.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            coeffs.push(self.coeff(i).plus(o.coeff(i)).ok_or(CanonError::Overflow)?);
        }
        Ok(Self::trimmed(coeffs))
    }

    pub(super) fn sub(&self, o: &Self) -> Result<Self, CanonError> {
        self.add(&o.neg()?)
    }

    pub(super) fn neg(&self) -> Result<Self, CanonError> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.negated().ok_or(CanonError::Overflow)?);
        }
        Ok(Polynomial { coeffs })
    }

    pub(super) fn mul(&self, o: &Self) -> Result<Self, CanonError> {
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

    pub(super) fn divide(&self, by: Rational) -> Result<Self, CanonError> {
        if by.is_zero() {
            return Err(CanonError::ZeroDivisor);
        }
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.over(by).ok_or(CanonError::Overflow)?);
        }
        Ok(Self::trimmed(coeffs))
    }

    pub(super) fn pow(&self, by: u32) -> Result<Self, CanonError> {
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
    pub(super) fn leading(&self) -> Rational {
        self.coeffs.last().copied().unwrap_or(Rational::ZERO)
    }

    pub(super) fn is_constant(&self) -> bool {
        self.coeffs.len() <= 1
    }

    pub(super) fn variable() -> Self {
        Polynomial {
            coeffs: vec![Rational::ZERO, Rational::ONE],
        }
    }

    /// One term, or zero when the value is zero.
    pub(super) fn monomial(power: usize, value: Rational) -> Result<Self, CanonError> {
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

    pub(super) fn derivative(&self) -> Result<Self, CanonError> {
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
    pub(super) fn scaled(&self) -> Result<Self, CanonError> {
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

    pub(super) fn div_rem(&self, by: &Self) -> Result<(Self, Self), CanonError> {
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
            let factor = remainder
                .leading()
                .over(divisor_leading)
                .ok_or(CanonError::Overflow)?;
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

    pub(super) fn div_exact(&self, by: &Self) -> Result<Self, CanonError> {
        let (quotient, remainder) = self.div_rem(by)?;
        if !remainder.is_zero() {
            return Err(CanonError::NotDivisible);
        }
        Ok(quotient)
    }

    /// The monic-up-to-scale greatest common divisor by Euclid's algorithm.
    pub(super) fn gcd_poly(&self, o: &Self) -> Result<Self, CanonError> {
        let mut a = self.scaled()?;
        let mut b = o.scaled()?;
        while !b.is_zero() {
            let remainder = a.div_rem(&b)?.1.scaled()?;
            a = b;
            b = remainder;
        }
        a.scaled()
    }

    pub(super) fn squarefree(&self) -> Result<Self, CanonError> {
        if self.degree().unwrap_or(0) < 1 {
            return Ok(self.clone());
        }
        let shared = self.gcd_poly(&self.derivative()?)?;
        self.div_exact(&shared)
    }

    /// Number of distinct real roots (Sturm's theorem). Exact, no root finding.
    pub(super) fn real_roots(&self) -> Result<usize, CanonError> {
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
            let minus = if link.degree().unwrap_or(0) % 2 == 1 {
                -plus
            } else {
                plus
            };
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

    pub(super) fn evaluate(&self, at: Rational) -> Option<Rational> {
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

pub(super) const MAX_EXCLUSIONS: usize = 32;
pub(super) const MAX_DISJUNCTS: usize = 8;
pub(super) const MAX_ROOT_CANDIDATES: usize = 20_000;

/// A quotient of two polynomials together with every nonzero-domain
/// requirement its written form introduced. A division adds its divisor, and
/// that requirement survives cancellation, multiplication by zero and nested
/// reciprocals, so `x/x` and `1` stay distinguishable.
#[derive(Clone, Debug)]
pub(super) struct RationalFunction {
    pub(super) numerator: Polynomial,
    pub(super) denominator: Polynomial,
    pub(super) exclusions: Vec<Polynomial>,
}

pub(super) fn proportional(a: &Polynomial, b: &Polynomial) -> Result<bool, CanonError> {
    if a.is_zero() || b.is_zero() {
        return Ok(a.is_zero() && b.is_zero());
    }
    if a.coeffs.len() != b.coeffs.len() {
        return Ok(false);
    }
    let (a_leading, b_leading) = (a.leading(), b.leading());
    for (power, value) in a.coeffs.iter().enumerate() {
        let left = value.times(b_leading).ok_or(CanonError::Overflow)?;
        let right = b
            .coeff(power)
            .times(a_leading)
            .ok_or(CanonError::Overflow)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Records that `poly` must be nonzero. A nonzero monomial has the same real
/// zero set as `x`, so `x^-8` and `1/x^8` prove the same domain.
pub(super) fn add_exclusion(
    constraints: &mut Vec<Polynomial>,
    poly: &Polynomial,
) -> Result<(), CanonError> {
    if poly.is_zero() {
        return Err(CanonError::ZeroDivisor);
    }
    if poly.is_constant() {
        return Ok(());
    }
    let nonzero_terms = poly.coeffs.iter().filter(|c| !c.is_zero()).count();
    let normalized = if nonzero_terms == 1 {
        Polynomial::variable()
    } else {
        poly.clone()
    };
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

pub(super) fn join_exclusions(
    a: &RationalFunction,
    b: &RationalFunction,
) -> Result<Vec<Polynomial>, CanonError> {
    let mut result = a.exclusions.clone();
    for poly in &b.exclusions {
        add_exclusion(&mut result, poly)?;
    }
    Ok(result)
}

impl RationalFunction {
    pub(super) fn constant(value: Rational) -> Self {
        RationalFunction {
            numerator: Polynomial::constant(value),
            denominator: Polynomial::constant(Rational::ONE),
            exclusions: Vec::new(),
        }
    }

    pub(super) fn variable() -> Self {
        RationalFunction {
            numerator: Polynomial::variable(),
            denominator: Polynomial::constant(Rational::ONE),
            exclusions: Vec::new(),
        }
    }

    pub(super) fn from_expr(e: &Expr) -> Result<Self, CanonError> {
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
            | Expr::Asin(_)
            | Expr::Acos(_)
            | Expr::Atan(_)
            | Expr::Pi
            | Expr::E
            | Expr::Angle(_, _) => {
                return Err(CanonError::NotPolynomial);
            }
        })
    }

    pub(super) fn add(&self, o: &Self, subtract: bool) -> Result<Self, CanonError> {
        let exclusions = join_exclusions(self, o)?;
        let left = self.numerator.mul(&o.denominator)?;
        let right = o.numerator.mul(&self.denominator)?;
        let numerator = if subtract {
            left.sub(&right)?
        } else {
            left.add(&right)?
        };
        Ok(RationalFunction {
            numerator,
            denominator: self.denominator.mul(&o.denominator)?,
            exclusions,
        })
    }

    pub(super) fn mul(&self, o: &Self) -> Result<Self, CanonError> {
        Ok(RationalFunction {
            numerator: self.numerator.mul(&o.numerator)?,
            denominator: self.denominator.mul(&o.denominator)?,
            exclusions: join_exclusions(self, o)?,
        })
    }

    pub(super) fn div(&self, o: &Self) -> Result<Self, CanonError> {
        let mut exclusions = join_exclusions(self, o)?;
        add_exclusion(&mut exclusions, &o.numerator)?;
        Ok(RationalFunction {
            numerator: self.numerator.mul(&o.denominator)?,
            denominator: self.denominator.mul(&o.numerator)?,
            exclusions,
        })
    }

    pub(super) fn pow(&self, by: i32) -> Result<Self, CanonError> {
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
pub(super) struct Solutions {
    pub(super) everything: bool,
    pub(super) roots: Polynomial,
}

/// The union of several disjuncts. A union of "every real except E" sets keeps
/// only points excluded by all of them.
#[derive(Clone, Debug)]
pub(super) struct SolutionList {
    pub(super) everything: bool,
    pub(super) excluded: Polynomial,
    pub(super) roots: Polynomial,
}

/// Splits on a top-level `or`, as in `x = 2 or x = -2`. The word must stand
/// alone, so `sqrt` and `error` are not separators.
pub(super) fn split_disjunction(input: &str) -> Result<Vec<&str>, StepError> {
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
pub(super) fn solve_equation(input: &str) -> Result<Solutions, StepError> {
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
        .add(
            &RationalFunction::from_expr(&right).map_err(StepError::Canon)?,
            true,
        )
        .map_err(StepError::Canon)?;
    let mut undefined_at = Polynomial::constant(Rational::ONE);
    for poly in &delta.exclusions {
        undefined_at = undefined_at.mul(poly).map_err(StepError::Canon)?;
    }
    let undefined_at = undefined_at.squarefree().map_err(StepError::Canon)?;
    if delta.numerator.is_zero() {
        return Ok(Solutions {
            everything: true,
            roots: undefined_at,
        });
    }
    // Drop every root at which a written division is undefined.
    let candidates = delta.numerator.squarefree().map_err(StepError::Canon)?;
    let shared = candidates
        .gcd_poly(&undefined_at)
        .map_err(StepError::Canon)?;
    let roots = candidates.div_exact(&shared).map_err(StepError::Canon)?;
    Ok(Solutions {
        everything: false,
        roots,
    })
}

pub(super) fn add_finite(list: &mut SolutionList, roots: &Polynomial) -> Result<(), StepError> {
    if !list.everything {
        list.roots = list
            .roots
            .mul(roots)
            .map_err(StepError::Canon)?
            .squarefree()
            .map_err(StepError::Canon)?;
        return Ok(());
    }
    // A finite set only removes excluded points that it actually contains.
    let shared = list.excluded.gcd_poly(roots).map_err(StepError::Canon)?;
    list.excluded = list
        .excluded
        .div_exact(&shared)
        .map_err(StepError::Canon)?
        .squarefree()
        .map_err(StepError::Canon)?;
    Ok(())
}

pub(super) fn add_everything(
    list: &mut SolutionList,
    excluded: &Polynomial,
) -> Result<(), StepError> {
    if !list.everything {
        // The union covers every x, so the finite roots stop being exclusions.
        let shared = excluded.gcd_poly(&list.roots).map_err(StepError::Canon)?;
        list.excluded = excluded
            .div_exact(&shared)
            .map_err(StepError::Canon)?
            .squarefree()
            .map_err(StepError::Canon)?;
        list.everything = true;
        return Ok(());
    }
    // R\E1 adds R\E2, so only points excluded by both stay excluded.
    list.excluded = list
        .excluded
        .gcd_poly(excluded)
        .map_err(StepError::Canon)?
        .squarefree()
        .map_err(StepError::Canon)?;
    Ok(())
}

pub(super) fn solve_list(input: &str) -> Result<SolutionList, StepError> {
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

pub(super) fn all_solutions() -> Solutions {
    Solutions {
        everything: true,
        roots: Polynomial::constant(Rational::ONE),
    }
}

pub(super) fn no_solutions() -> Solutions {
    Solutions {
        everything: false,
        roots: Polynomial::constant(Rational::ONE),
    }
}

/// The exact rational roots of one polynomial, or every value when the
/// polynomial is identically zero. A real root that is not rational is not
/// approximated: the caller abstains.
#[derive(Clone, Debug)]
pub(super) enum RootSet {
    All,
    Finite(Vec<Rational>),
}

pub(super) fn rational_root_set(poly: &Polynomial) -> Result<RootSet, StepError> {
    if poly.is_zero() {
        return Ok(RootSet::All);
    }
    let mut roots = rational_roots(poly).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    let real = poly
        .squarefree()
        .map_err(StepError::Canon)?
        .real_roots()
        .map_err(StepError::Canon)?;
    if real != roots.len() {
        return Err(StepError::NoRationalRoots);
    }
    Ok(RootSet::Finite(roots))
}

pub(super) fn polynomial_from_roots(roots: &[Rational]) -> Result<Polynomial, StepError> {
    let x = Polynomial::variable();
    let mut out = Polynomial::constant(Rational::ONE);
    for root in roots {
        out = out
            .mul(
                &x.sub(&Polynomial::constant(*root))
                    .map_err(StepError::Canon)?,
            )
            .map_err(StepError::Canon)?;
    }
    Ok(out)
}

pub(super) fn solutions_from_polynomial(poly: Polynomial) -> Result<Solutions, StepError> {
    match rational_root_set(&poly)? {
        RootSet::All => Ok(all_solutions()),
        RootSet::Finite(roots) => Ok(Solutions {
            everything: false,
            roots: polynomial_from_roots(&roots)?,
        }),
    }
}

pub(super) fn solutions_with_filter(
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
    Ok(Solutions {
        everything: false,
        roots: polynomial_from_roots(&kept)?,
    })
}

pub(super) fn nonnegative(poly: &Polynomial, at: Rational) -> Result<bool, StepError> {
    let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
    Ok(value.numer() >= 0)
}

pub(super) fn positive(poly: &Polynomial, at: Rational) -> Result<bool, StepError> {
    let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
    Ok(value.numer() > 0)
}

pub(super) fn small_polynomial(poly: &Polynomial) -> bool {
    poly.degree().unwrap_or(0) <= 1
}

/// A square root with a constant scale, as in `sqrt(x)` or `-2 sqrt(x+1)`.
#[derive(Clone, Debug)]
pub(super) struct RadicalForm {
    pub(super) scale: Rational,
    pub(super) radicand: Polynomial,
}

pub(super) fn radical_form(expr: &Expr) -> Option<RadicalForm> {
    match expr {
        Expr::Sqrt(inner) => Some(RadicalForm {
            scale: Rational::ONE,
            radicand: Polynomial::from_expr(inner).ok()?,
        }),
        Expr::Neg(inner) => {
            let form = radical_form(inner)?;
            Some(RadicalForm {
                scale: form.scale.negated()?,
                radicand: form.radicand,
            })
        }
        Expr::Mul(a, b) => match (&**a, &**b) {
            (Expr::Number(scale), other) | (other, Expr::Number(scale)) => {
                let form = radical_form(other)?;
                Some(RadicalForm {
                    scale: scale.times(form.scale)?,
                    radicand: form.radicand,
                })
            }
            _ => None,
        },
        _ => None,
    }
}

/// A root equation is bounded to one linear or constant radicand on each side.
/// Two radicals, or one radical against a linear polynomial, are solved by
/// squaring; every candidate is checked in the original domain exactly.
pub(super) fn solve_radical(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    let l = radical_form(left);
    let r = radical_form(right);
    match (l, r) {
        (Some(l), Some(r)) => {
            if !small_polynomial(&l.radicand) || !small_polynomial(&r.radicand) {
                return Err(StepError::NotLinearOrQuadratic);
            }
            if l.scale.numer().signum() != r.scale.numer().signum()
                || l.scale.is_zero()
                || r.scale.is_zero()
            {
                return Err(StepError::NotLinearOrQuadratic);
            }
            if l.radicand.is_constant() && l.radicand.coeff(0).numer() < 0
                || r.radicand.is_constant() && r.radicand.coeff(0).numer() < 0
            {
                return Err(StepError::NotLinearOrQuadratic);
            }
            let left_square = l
                .radicand
                .mul(&Polynomial::constant(
                    l.scale.times(l.scale).ok_or(StepError::Overflow)?,
                ))
                .map_err(StepError::Canon)?;
            let right_square = r
                .radicand
                .mul(&Polynomial::constant(
                    r.scale.times(r.scale).ok_or(StepError::Overflow)?,
                ))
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

pub(super) fn solve_one_radical(form: RadicalForm, other: &Expr) -> Result<Solutions, StepError> {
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
        .mul(&Polynomial::constant(
            form.scale.times(form.scale).ok_or(StepError::Overflow)?,
        ))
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
pub(super) fn exponent_form(expr: &Expr) -> Option<(Rational, Polynomial)> {
    let Expr::Exp(base, exponent) = expr else {
        return None;
    };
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

pub(super) fn solve_for_written_exponent(
    base: Rational,
    value: Rational,
    exponent: Polynomial,
) -> Result<Solutions, StepError> {
    if value.numer() <= 0 {
        return Ok(no_solutions());
    }
    let power = rational_log(base, value).ok_or(StepError::NoRationalRoots)?;
    let delta = exponent
        .sub(&Polynomial::constant(power))
        .map_err(StepError::Canon)?;
    solutions_from_polynomial(delta)
}

pub(super) fn solve_exponent(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    match (exponent_form(left), exponent_form(right)) {
        (Some((a, exponent)), None) | (None, Some((a, exponent))) => {
            let value = if exponent_form(left).is_some() {
                right
            } else {
                left
            }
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
pub(super) fn logarithm_form(expr: &Expr) -> Option<(Rational, Polynomial)> {
    let Expr::Log { base, arg } = expr else {
        return None;
    };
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

pub(super) fn solve_logarithm(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    match (logarithm_form(left), logarithm_form(right)) {
        (Some((base, arg)), None) | (None, Some((base, arg))) => {
            let value = if logarithm_form(left).is_some() {
                right
            } else {
                left
            }
            .constant()
            .ok_or(StepError::NotLinearOrQuadratic)?;
            let power = rational_power(base, value).ok_or(StepError::NoRationalRoots)?;
            let delta = arg
                .sub(&Polynomial::constant(power))
                .map_err(StepError::Canon)?;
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
pub(super) fn solve_special(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    if left.has_hidden_domain() || right.has_hidden_domain() {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if let (Some(a), Some(b)) = (left.constant(), right.constant()) {
        return Ok(if a == b {
            all_solutions()
        } else {
            no_solutions()
        });
    }
    if let Some(value) = left.constant() {
        if !right.has_special() {
            let poly = Polynomial::from_expr(right).map_err(StepError::Canon)?;
            let delta = poly
                .sub(&Polynomial::constant(value))
                .map_err(StepError::Canon)?;
            return solutions_from_polynomial(delta);
        }
    }
    if let Some(value) = right.constant() {
        if !left.has_special() {
            let poly = Polynomial::from_expr(left).map_err(StepError::Canon)?;
            let delta = poly
                .sub(&Polynomial::constant(value))
                .map_err(StepError::Canon)?;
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

pub(super) fn same_real_roots(a: &Polynomial, b: &Polynomial) -> Result<bool, StepError> {
    let shared = a.gcd_poly(b).map_err(StepError::Canon)?;
    let a_only = a.div_exact(&shared).map_err(StepError::Canon)?;
    let b_only = b.div_exact(&shared).map_err(StepError::Canon)?;
    Ok(a_only.real_roots().map_err(StepError::Canon)? == 0
        && b_only.real_roots().map_err(StepError::Canon)? == 0)
}

pub(super) fn same_solution_lists(a: &SolutionList, b: &SolutionList) -> Result<bool, StepError> {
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

pub(super) fn contains(list: &SolutionList, value: Rational) -> Option<bool> {
    if list.everything {
        Some(!list.excluded.evaluate(value)?.is_zero())
    } else {
        Some(list.roots.evaluate(value)?.is_zero())
    }
}

pub(super) fn positive_divisors(value: i128) -> Result<Vec<i128>, CanonError> {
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
pub(super) fn rational_roots(poly: &Polynomial) -> Result<Vec<Rational>, CanonError> {
    // Linear and quadratic roots are exact by formula, so large coefficients
    // never reach the capped divisor scan below.
    match poly.degree() {
        None | Some(0) => return Ok(Vec::new()),
        Some(1) => {
            let (a, b) = (poly.coeff(1), poly.coeff(0));
            let root = b
                .negated()
                .and_then(|b| b.over(a))
                .ok_or(CanonError::Overflow)?;
            return Ok(vec![root]);
        }
        Some(2) => {
            let (a, b, c) = (poly.coeff(2), poly.coeff(1), poly.coeff(0));
            let discriminant = b
                .times(b)
                .and_then(|b2| {
                    a.times(c)
                        .and_then(|ac| ac.times(Rational::from_int(4)))
                        .and_then(|ac4| b2.minus(ac4))
                })
                .ok_or(CanonError::Overflow)?;
            let Some(root) = discriminant.exact_sqrt() else {
                return Ok(Vec::new());
            };
            let two_a = a.times(Rational::from_int(2)).ok_or(CanonError::Overflow)?;
            let negative_b = b.negated().ok_or(CanonError::Overflow)?;
            let one = negative_b
                .plus(root)
                .and_then(|v| v.over(two_a))
                .ok_or(CanonError::Overflow)?;
            if root.is_zero() {
                return Ok(vec![one]);
            }
            let two = negative_b
                .minus(root)
                .and_then(|v| v.over(two_a))
                .ok_or(CanonError::Overflow)?;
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
    if numerators
        .len()
        .checked_mul(denominators.len())
        .ok_or(CanonError::Overflow)?
        > MAX_ROOT_CANDIDATES
    {
        return Err(CanonError::RootSearchLimit);
    }
    for numerator in numerators {
        for denominator in &denominators {
            for sign in [1i128, -1] {
                let Some(candidate) = Rational::new(sign * numerator, *denominator) else {
                    continue;
                };
                if poly
                    .evaluate(candidate)
                    .is_some_and(|value| value.is_zero())
                {
                    roots.push(candidate);
                }
            }
        }
    }
    Ok(roots)
}

/// A rational value where the two solution sets disagree, when one is found.
/// The sets are already known to differ, so this only supplies evidence.
pub(super) fn rational_witness(a: &SolutionList, b: &SolutionList) -> Option<Rational> {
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

/// Compares two expressions as functions over the reals: the same value
/// wherever both are written, and the same written domain. A different domain
/// with only irrational excluded points is refused, never guessed.
pub(super) fn check_identity(previous: &str, current: &str) -> Result<Step, StepError> {
    let left = parse(previous).map_err(StepError::Parse)?;
    let right = parse(current).map_err(StepError::Parse)?;
    check_function_expressions(&left, &right)
}

/// Compares two already-parsed expressions as rational functions over the
/// reals. This is the shared exact core behind identity rewrites and given
/// function claims; unsupported forms are refused, never guessed.
pub(super) fn check_function_expressions(left_expr: &Expr, right_expr: &Expr) -> Result<Step, StepError> {
    if left_expr.has_special() || right_expr.has_special() {
        return Err(StepError::Canon(CanonError::NotPolynomial));
    }
    let left = RationalFunction::from_expr(left_expr).map_err(StepError::Canon)?;
    let right = RationalFunction::from_expr(right_expr).map_err(StepError::Canon)?;
    // Cross-multiplication compares the two rational functions exactly. The
    // written denominators are nonzero wherever their exclusions hold.
    let a = left
        .numerator
        .mul(&right.denominator)
        .map_err(StepError::Canon)?;
    let b = right
        .numerator
        .mul(&left.denominator)
        .map_err(StepError::Canon)?;
    let difference = a.sub(&b).map_err(StepError::Canon)?;
    if !difference.is_zero() {
        let at = identity_point(&difference, &left, &right)?;
        return Ok(Step::Wrong {
            counterexample: Counterexample::identity(at),
        });
    }
    match domain_witness(&left, &right)? {
        Some(at) => Ok(Step::Wrong {
            counterexample: Counterexample::domain(at),
        }),
        None => Ok(Step::Right),
    }
}

/// A rational point where both sides are defined and their exact values
/// differ. One such point is proof; a capped search that finds none refuses.
pub(super) fn identity_point(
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
        let Some(value) = difference.evaluate(at) else {
            continue;
        };
        if !value.is_zero() {
            return Ok(at);
        }
    }
    Err(StepError::NoCounterexample)
}

pub(super) fn exclusion_degrees(function: &RationalFunction) -> Result<usize, StepError> {
    let mut total = 0usize;
    for poly in &function.exclusions {
        total = total
            .checked_add(poly.degree().unwrap_or(0))
            .ok_or(StepError::Overflow)?;
    }
    Ok(total)
}

pub(super) fn defined_at(function: &RationalFunction, at: Rational) -> bool {
    if function
        .denominator
        .evaluate(at)
        .is_none_or(|value| value.is_zero())
    {
        return false;
    }
    function
        .exclusions
        .iter()
        .all(|poly| poly.evaluate(at).is_some_and(|value| !value.is_zero()))
}

/// A rational point that one written expression excludes and the other can
/// use. When the difference is real but has no rational point, refuse.
pub(super) fn domain_witness(
    left: &RationalFunction,
    right: &RationalFunction,
) -> Result<Option<Rational>, StepError> {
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

pub(super) fn missing_point(
    poly: &Polynomial,
    other: &RationalFunction,
) -> Result<Option<Rational>, StepError> {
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
