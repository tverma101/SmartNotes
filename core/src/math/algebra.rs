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

pub(super) const MAX_DEGREE: usize = 24;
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
                    // 0^0 is undefined.
                    if base.is_zero() {
                        return Err(CanonError::ZeroDivisor);
                    }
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
            | Expr::Abs(_)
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

    pub(crate) fn constant(v: Rational) -> Self {
        Polynomial {
            coeffs: if v.is_zero() { Vec::new() } else { vec![v] },
        }
    }

    pub(crate) fn trimmed(mut coeffs: Vec<Rational>) -> Self {
        while coeffs.last().is_some_and(|c| c.is_zero()) {
            coeffs.pop();
        }
        Polynomial { coeffs }
    }

    pub(crate) fn add(&self, o: &Self) -> Result<Self, CanonError> {
        let len = self.coeffs.len().max(o.coeffs.len());
        let mut coeffs = Vec::with_capacity(len);
        for i in 0..len {
            coeffs.push(self.coeff(i).plus(o.coeff(i)).ok_or(CanonError::Overflow)?);
        }
        Ok(Self::trimmed(coeffs))
    }

    pub(crate) fn sub(&self, o: &Self) -> Result<Self, CanonError> {
        self.add(&o.neg()?)
    }

    pub(crate) fn neg(&self) -> Result<Self, CanonError> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.negated().ok_or(CanonError::Overflow)?);
        }
        Ok(Polynomial { coeffs })
    }

    pub(crate) fn mul(&self, o: &Self) -> Result<Self, CanonError> {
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

    pub(crate) fn divide(&self, by: Rational) -> Result<Self, CanonError> {
        if by.is_zero() {
            return Err(CanonError::ZeroDivisor);
        }
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            coeffs.push(c.over(by).ok_or(CanonError::Overflow)?);
        }
        Ok(Self::trimmed(coeffs))
    }

    pub(crate) fn pow(&self, by: u32) -> Result<Self, CanonError> {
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
    pub(crate) fn leading(&self) -> Rational {
        self.coeffs.last().copied().unwrap_or(Rational::ZERO)
    }

    pub(crate) fn is_constant(&self) -> bool {
        self.coeffs.len() <= 1
    }

    pub(crate) fn variable() -> Self {
        Polynomial {
            coeffs: vec![Rational::ZERO, Rational::ONE],
        }
    }

    /// One term, or zero when the value is zero.
    pub(crate) fn monomial(power: usize, value: Rational) -> Result<Self, CanonError> {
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

    pub(crate) fn derivative(&self) -> Result<Self, CanonError> {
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

    pub(crate) fn div_rem(&self, by: &Self) -> Result<(Self, Self), CanonError> {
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

    pub(crate) fn div_exact(&self, by: &Self) -> Result<Self, CanonError> {
        let (quotient, remainder) = self.div_rem(by)?;
        if !remainder.is_zero() {
            return Err(CanonError::NotDivisible);
        }
        Ok(quotient)
    }

    /// The monic-up-to-scale greatest common divisor by Euclid's algorithm.
    pub(crate) fn gcd_poly(&self, o: &Self) -> Result<Self, CanonError> {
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

    pub(crate) fn evaluate(&self, at: Rational) -> Option<Rational> {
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
pub(crate) struct RationalFunction {
    pub(crate) numerator: Polynomial,
    pub(crate) denominator: Polynomial,
    pub(crate) exclusions: Vec<Polynomial>,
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

    pub(crate) fn from_expr(e: &Expr) -> Result<Self, CanonError> {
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
            | Expr::Abs(_)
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

/// Splits on a top-level whole word, such as `or` or `and`. The word must
/// stand alone, so `sqrt` and `error` are not separators.
pub(crate) fn split_word<'a>(input: &'a str, word: &[u8]) -> Vec<&'a str> {
    let bytes = input.as_bytes();
    let mut pieces = Vec::new();
    let mut start = 0;
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ if depth == 0 && bytes[i..].starts_with(word) => {
                let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
                let after = i + word.len();
                let after_ok = after >= bytes.len() || !bytes[after].is_ascii_alphanumeric();
                if before_ok && after_ok {
                    pieces.push(&input[start..i]);
                    start = after;
                    i = after;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    pieces.push(&input[start..]);
    pieces
}

/// Splits on a top-level `or`, as in `x = 2 or x = -2`.
pub(super) fn split_disjunction(input: &str) -> Result<Vec<&str>, StepError> {
    let pieces = split_word(input, b"or");
    if pieces.len() > MAX_DISJUNCTS {
        return Err(StepError::ListTooLong);
    }
    Ok(pieces)
}

/// Splits one relation piece at top-level occurrences of the word `and`, for
/// the intersection reading of a conjunction of supported inequalities.
pub(super) fn split_conjunction(input: &str) -> Result<Vec<&str>, StepError> {
    let pieces: Vec<&str> = split_word(input, b"and").into_iter().map(str::trim).collect();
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

fn finite_solution_list(roots: Polynomial) -> SolutionList {
    SolutionList {
        everything: false,
        excluded: Polynomial::constant(Rational::ZERO),
        roots,
    }
}

fn roots_without(roots: &Polynomial, excluded: &Polynomial) -> Result<Polynomial, StepError> {
    if excluded.is_zero() {
        return Ok(roots.clone());
    }
    let shared = roots.gcd_poly(excluded).map_err(StepError::Canon)?;
    roots
        .div_exact(&shared)
        .map_err(StepError::Canon)?
        .squarefree()
        .map_err(StepError::Canon)
}

fn lcm_polynomial(a: &Polynomial, b: &Polynomial) -> Result<Polynomial, StepError> {
    if a.is_zero() {
        return Ok(b.clone());
    }
    if b.is_zero() {
        return Ok(a.clone());
    }
    let shared = a.gcd_poly(b).map_err(StepError::Canon)?;
    a.mul(b)
        .map_err(StepError::Canon)?
        .div_exact(&shared)
        .map_err(StepError::Canon)?
        .squarefree()
        .map_err(StepError::Canon)
}

/// Intersects two solution lists exactly, for an equality chain read as
/// every adjacent pair holding at once.
pub(super) fn intersect_solution_lists(
    left: &SolutionList,
    right: &SolutionList,
) -> Result<SolutionList, StepError> {
    match (left.everything, right.everything) {
        (false, false) => {
            let shared = left.roots.gcd_poly(&right.roots).map_err(StepError::Canon)?;
            Ok(finite_solution_list(
                shared.squarefree().map_err(StepError::Canon)?,
            ))
        }
        (false, true) => Ok(finite_solution_list(roots_without(
            &left.roots,
            &right.excluded,
        )?)),
        (true, false) => Ok(finite_solution_list(roots_without(
            &right.roots,
            &left.excluded,
        )?)),
        (true, true) => Ok(SolutionList {
            everything: true,
            excluded: lcm_polynomial(&left.excluded, &right.excluded)?,
            roots: Polynomial::constant(Rational::ONE),
        }),
    }
}

/// Unions one more solution list into an accumulator, reusing the exact
/// union rules of `solve_list`.
pub(super) fn union_solution_lists(
    mut acc: SolutionList,
    other: &SolutionList,
) -> Result<SolutionList, StepError> {
    if other.everything {
        add_everything(&mut acc, &other.excluded)?;
    } else {
        add_finite(&mut acc, &other.roots)?;
    }
    Ok(acc)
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

/// A sqrt-free subexpression as a polynomial, keeping its written domain:
/// a subexpression with a hidden domain (a variable divisor or a nonpositive
/// power of a variable) is refused instead of read as its polynomial.
pub(super) fn plain_polynomial(expr: &Expr) -> Option<Polynomial> {
    if expr.has_hidden_domain() {
        return None;
    }
    Polynomial::from_expr(expr).ok()
}

/// One square-root term of a decomposed side: `factor * sqrt(radicand)`, or
/// `numerator / (factor * sqrt(radicand))` when `reciprocal` holds, as a
/// written negative half power desugars. A side reads as a polynomial plus
/// at most one term of this shape.
#[derive(Clone, Debug)]
pub(super) struct SqrtTerm {
    pub(super) radicand: Polynomial,
    pub(super) factor: Polynomial,
    pub(super) numerator: Polynomial,
    pub(super) reciprocal: bool,
}

#[derive(Clone, Debug)]
pub(super) struct SqrtDecomp {
    pub(super) rest: Polynomial,
    pub(super) term: Option<SqrtTerm>,
}

fn neg_sqrt_term(term: SqrtTerm) -> Option<SqrtTerm> {
    // One sign, on the part that carries it: both would cancel.
    scale_sqrt_term(term, &Polynomial::constant(Rational::from_int(-1)))
}

fn scale_sqrt_term(term: SqrtTerm, by: &Polynomial) -> Option<SqrtTerm> {
    if term.reciprocal {
        Some(SqrtTerm {
            numerator: term.numerator.mul(by).ok()?,
            ..term
        })
    } else {
        Some(SqrtTerm {
            factor: term.factor.mul(by).ok()?,
            ..term
        })
    }
}

/// Adds two decomposed terms, subtracting the second when `subtract` holds.
/// Terms combine only over the same radicand with the same orientation.
fn add_sqrt_terms(
    left: Option<SqrtTerm>,
    right: Option<SqrtTerm>,
    subtract: bool,
) -> Option<Option<SqrtTerm>> {
    match (left, right) {
        (None, None) => Some(None),
        (Some(term), None) => Some(Some(term)),
        (None, Some(term)) => Some(Some(if subtract { neg_sqrt_term(term)? } else { term })),
        (Some(a), Some(b)) => {
            if a.radicand != b.radicand || a.reciprocal != b.reciprocal {
                return None;
            }
            if !a.reciprocal {
                let factor = if subtract {
                    a.factor.sub(&b.factor).ok()?
                } else {
                    a.factor.add(&b.factor).ok()?
                };
                Some(Some(SqrtTerm {
                    radicand: a.radicand,
                    factor,
                    numerator: a.numerator,
                    reciprocal: false,
                }))
            } else {
                let first = a.numerator.mul(&b.factor).ok()?;
                let second = b.numerator.mul(&a.factor).ok()?;
                let numerator = if subtract {
                    first.sub(&second).ok()?
                } else {
                    first.add(&second).ok()?
                };
                Some(Some(SqrtTerm {
                    radicand: a.radicand,
                    factor: a.factor.mul(&b.factor).ok()?,
                    numerator,
                    reciprocal: true,
                }))
            }
        }
    }
}

/// Reads a side as a polynomial plus at most one square-root term. Anything
/// the decomposition does not model — a second different radical, a radical
/// under a polynomial power, an unmodelled written domain — is refused.
pub(super) fn sqrt_decompose(expr: &Expr) -> Option<SqrtDecomp> {
    match expr {
        Expr::Add(a, b) => {
            let x = sqrt_decompose(a)?;
            let y = sqrt_decompose(b)?;
            Some(SqrtDecomp {
                rest: x.rest.add(&y.rest).ok()?,
                term: add_sqrt_terms(x.term, y.term, false)?,
            })
        }
        Expr::Sub(a, b) => {
            let x = sqrt_decompose(a)?;
            let y = sqrt_decompose(b)?;
            Some(SqrtDecomp {
                rest: x.rest.sub(&y.rest).ok()?,
                term: add_sqrt_terms(x.term, y.term, true)?,
            })
        }
        Expr::Neg(a) => {
            let x = sqrt_decompose(a)?;
            Some(SqrtDecomp {
                rest: x.rest.neg().ok()?,
                term: match x.term {
                    None => None,
                    Some(term) => Some(neg_sqrt_term(term)?),
                },
            })
        }
        Expr::Mul(a, b) => {
            let x = sqrt_decompose(a)?;
            let y = sqrt_decompose(b)?;
            match (x.term, y.term) {
                (None, None) => Some(SqrtDecomp {
                    rest: x.rest.mul(&y.rest).ok()?,
                    term: None,
                }),
                (Some(term), None) => Some(SqrtDecomp {
                    rest: x.rest.mul(&y.rest).ok()?,
                    term: Some(scale_sqrt_term(term, &y.rest)?),
                }),
                (None, Some(term)) => Some(SqrtDecomp {
                    rest: x.rest.mul(&y.rest).ok()?,
                    term: Some(scale_sqrt_term(term, &x.rest)?),
                }),
                (Some(_), Some(_)) => None,
            }
        }
        Expr::Div(a, b) => {
            if let Some(by) = b.constant() {
                if by.is_zero() {
                    return None;
                }
                let x = sqrt_decompose(a)?;
                return Some(SqrtDecomp {
                    rest: x.rest.divide(by).ok()?,
                    term: match x.term {
                        None => None,
                        Some(term) => Some(if term.reciprocal {
                            SqrtTerm {
                                numerator: term.numerator.divide(by).ok()?,
                                ..term
                            }
                        } else {
                            SqrtTerm {
                                factor: term.factor.divide(by).ok()?,
                                ..term
                            }
                        }),
                    },
                });
            }
            let numer = a.constant()?;
            let y = sqrt_decompose(b)?;
            if !y.rest.is_zero() {
                return None;
            }
            let term = y.term?;
            if term.reciprocal {
                return None;
            }
            Some(SqrtDecomp {
                rest: Polynomial::constant(Rational::ZERO),
                term: Some(SqrtTerm {
                    radicand: term.radicand,
                    factor: term.factor,
                    numerator: Polynomial::constant(numer),
                    reciprocal: true,
                }),
            })
        }
        Expr::Sqrt(inner) => {
            let radicand = plain_polynomial(inner)?;
            Some(SqrtDecomp {
                rest: Polynomial::constant(Rational::ZERO),
                term: Some(SqrtTerm {
                    radicand,
                    factor: Polynomial::constant(Rational::ONE),
                    numerator: Polynomial::constant(Rational::ONE),
                    reciprocal: false,
                }),
            })
        }
        _ => Some(SqrtDecomp {
            rest: plain_polynomial(expr)?,
            term: None,
        }),
    }
}

fn sqrt_term_bounds(term: &SqrtTerm) -> bool {
    small_polynomial(&term.radicand)
        && term.factor.degree().unwrap_or(0) <= 6
        && term.numerator.degree().unwrap_or(0) <= 6
        && !(term.radicand.is_constant() && term.radicand.coeff(0).numer() < 0)
        && !term.factor.is_zero()
        && !term.numerator.is_zero()
}

fn sqrt_term_domain(term: &SqrtTerm, at: Rational) -> Result<bool, StepError> {
    if term.reciprocal {
        let factor = term.factor.evaluate(at).ok_or(StepError::Overflow)?;
        Ok(positive(&term.radicand, at)? && !factor.is_zero())
    } else {
        nonnegative(&term.radicand, at)
    }
}

fn sqrt_term_sign(term: &SqrtTerm, at: Rational) -> Result<i32, StepError> {
    let radicand = term.radicand.evaluate(at).ok_or(StepError::Overflow)?;
    let factor = term.factor.evaluate(at).ok_or(StepError::Overflow)?;
    if !term.reciprocal {
        if factor.is_zero() || radicand.is_zero() {
            return Ok(0);
        }
        return Ok(factor.numer().signum() as i32);
    }
    let numerator = term.numerator.evaluate(at).ok_or(StepError::Overflow)?;
    if numerator.is_zero() || factor.is_zero() {
        return Ok(0);
    }
    Ok((factor.numer().signum() * numerator.numer().signum()) as i32)
}

/// Solves `term = other` by squaring once. A candidate survives only inside
/// the written domain and with matching signs, read exactly at the point.
fn solve_single_sqrt_term(term: &SqrtTerm, other: &Polynomial) -> Result<Solutions, StepError> {
    let squared_other = other.mul(other).map_err(StepError::Canon)?;
    let delta = if !term.reciprocal {
        term.factor
            .mul(&term.factor)
            .map_err(StepError::Canon)?
            .mul(&term.radicand)
            .map_err(StepError::Canon)?
            .sub(&squared_other)
            .map_err(StepError::Canon)?
    } else {
        term.factor
            .mul(&term.factor)
            .map_err(StepError::Canon)?
            .mul(&term.radicand)
            .map_err(StepError::Canon)?
            .mul(&squared_other)
            .map_err(StepError::Canon)?
            .neg()
            .map_err(StepError::Canon)?
            .add(
                &term
                    .numerator
                    .mul(&term.numerator)
                    .map_err(StepError::Canon)?,
            )
            .map_err(StepError::Canon)?
    };
    if delta.is_zero() {
        return sqrt_term_identity(term, other);
    }
    solutions_with_filter(rational_root_set(&delta)?, |at| {
        if !sqrt_term_domain(term, at)? {
            return Ok(false);
        }
        let factor = term.factor.evaluate(at).ok_or(StepError::Overflow)?;
        let side = other.evaluate(at).ok_or(StepError::Overflow)?;
        let own = if term.reciprocal {
            let numerator = term.numerator.evaluate(at).ok_or(StepError::Overflow)?;
            numerator.times(factor).ok_or(StepError::Overflow)?
        } else {
            factor
        };
        Ok(own.times(side).ok_or(StepError::Overflow)?.numer() >= 0)
    })
}

/// The squared equation holds identically. Only constant pieces have a
/// finite-or-everything answer; anything else stays grey.
fn sqrt_term_identity(term: &SqrtTerm, other: &Polynomial) -> Result<Solutions, StepError> {
    let pieces = [&term.factor, &term.numerator, &term.radicand, other];
    if pieces.iter().any(|p| p.degree().unwrap_or(0) > 0) {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let domain = if term.reciprocal {
        term.radicand.coeff(0).numer() > 0 && !term.factor.coeff(0).is_zero()
    } else {
        term.radicand.coeff(0).numer() >= 0
    };
    let own = if term.reciprocal {
        term.numerator
            .coeff(0)
            .times(term.factor.coeff(0))
            .ok_or(StepError::Overflow)?
    } else {
        term.factor.coeff(0)
    };
    let agrees = own
        .times(other.coeff(0))
        .ok_or(StepError::Overflow)?
        .numer()
        >= 0;
    if domain && agrees {
        Ok(all_solutions())
    } else {
        Ok(no_solutions())
    }
}

/// Solves two different radical terms set equal, the rests already equal, by
/// squaring both term values and filtering domains and signs exactly.
fn solve_two_sqrt_terms(left: &SqrtTerm, right: &SqrtTerm) -> Result<Solutions, StepError> {
    fn square(term: &SqrtTerm) -> Result<(Polynomial, Polynomial), StepError> {
        if term.reciprocal {
            Ok((
                term.numerator
                    .mul(&term.numerator)
                    .map_err(StepError::Canon)?,
                term.factor
                    .mul(&term.factor)
                    .map_err(StepError::Canon)?
                    .mul(&term.radicand)
                    .map_err(StepError::Canon)?,
            ))
        } else {
            Ok((
                term.factor
                    .mul(&term.factor)
                    .map_err(StepError::Canon)?
                    .mul(&term.radicand)
                    .map_err(StepError::Canon)?,
                Polynomial::constant(Rational::ONE),
            ))
        }
    }
    let (left_numer, left_denom) = square(left)?;
    let (right_numer, right_denom) = square(right)?;
    let delta = left_numer
        .mul(&right_denom)
        .map_err(StepError::Canon)?
        .sub(&right_numer.mul(&left_denom).map_err(StepError::Canon)?)
        .map_err(StepError::Canon)?;
    if delta.is_zero() {
        return Err(StepError::NotLinearOrQuadratic);
    }
    solutions_with_filter(rational_root_set(&delta)?, |at| {
        if !sqrt_term_domain(left, at)? || !sqrt_term_domain(right, at)? {
            return Ok(false);
        }
        Ok(sqrt_term_sign(left, at)? * sqrt_term_sign(right, at)? >= 0)
    })
}

/// Solves a radical equation with one square-root term per side. Terms over
/// the same radicand combine first; two different radicands are squared
/// against each other only when the polynomial rests already agree.
pub(super) fn solve_radical(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    let l = sqrt_decompose(left).ok_or(StepError::NotLinearOrQuadratic)?;
    let r = sqrt_decompose(right).ok_or(StepError::NotLinearOrQuadratic)?;
    if !small_polynomial(&l.rest) || !small_polynomial(&r.rest) {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if l.term.as_ref().is_some_and(|t| !sqrt_term_bounds(t))
        || r.term.as_ref().is_some_and(|t| !sqrt_term_bounds(t))
    {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let difference = r.rest.sub(&l.rest).map_err(StepError::Canon)?;
    match (l.term, r.term) {
        (None, None) => Err(StepError::NotLinearOrQuadratic),
        (Some(term), None) => solve_single_sqrt_term(&term, &difference),
        (None, Some(term)) => {
            let other = difference.neg().map_err(StepError::Canon)?;
            solve_single_sqrt_term(&term, &other)
        }
        (Some(a), Some(b)) => {
            if a.radicand == b.radicand && a.reciprocal == b.reciprocal {
                let combined = add_sqrt_terms(Some(a), Some(b), true)
                    .ok_or(StepError::NotLinearOrQuadratic)?
                    .ok_or(StepError::NotLinearOrQuadratic)?;
                if !sqrt_term_bounds(&combined) {
                    return Err(StepError::NotLinearOrQuadratic);
                }
                solve_single_sqrt_term(&combined, &difference)
            } else if difference.is_zero() {
                solve_two_sqrt_terms(&a, &b)
            } else {
                Err(StepError::NotLinearOrQuadratic)
            }
        }
    }
}

/// One written-power term of a decomposed side: a constant coefficient times
/// a positive constant base, other than 1, to a linear polynomial exponent.
#[derive(Clone, Debug)]
pub(super) struct ExpTerm {
    pub(super) coeff: Rational,
    pub(super) base: Rational,
    pub(super) exponent: Polynomial,
}

#[derive(Clone, Debug)]
pub(super) struct ExpDecomp {
    pub(super) rest: Polynomial,
    pub(super) term: Option<ExpTerm>,
}

fn scale_exp_decomp(decomp: ExpDecomp, by: Rational) -> Option<ExpDecomp> {
    Some(ExpDecomp {
        rest: decomp.rest.mul(&Polynomial::constant(by)).ok()?,
        term: match decomp.term {
            None => None,
            Some(term) => Some(ExpTerm {
                coeff: term.coeff.times(by)?,
                ..term
            }),
        },
    })
}

/// Folds two power terms of one base into one when their exponents differ by
/// a constant, exactly, through `rational_power`.
fn combine_exp_terms(
    left: Option<ExpTerm>,
    right: Option<ExpTerm>,
    subtract: bool,
) -> Option<Option<ExpTerm>> {
    match (left, right) {
        (None, None) => Some(None),
        (Some(term), None) => Some(Some(term)),
        (None, Some(term)) => Some(Some(if subtract {
            ExpTerm {
                coeff: term.coeff.negated()?,
                ..term
            }
        } else {
            term
        })),
        (Some(a), Some(b)) => {
            if a.base != b.base {
                return None;
            }
            let signed = if subtract {
                b.coeff.negated()?
            } else {
                b.coeff
            };
            let shift = b.exponent.sub(&a.exponent).ok()?;
            if shift.degree().unwrap_or(0) > 0 {
                return None;
            }
            let factor = rational_power(a.base, shift.coeff(0))?;
            Some(Some(ExpTerm {
                coeff: a.coeff.plus(signed.times(factor)?)?,
                base: a.base,
                exponent: a.exponent,
            }))
        }
    }
}

/// Reads a side as a polynomial plus at most one written-power term, folding
/// same-base powers whose exponents differ by a constant. A hidden written
/// domain anywhere in the side is refused.
pub(super) fn exp_decompose(expr: &Expr) -> Option<ExpDecomp> {
    match expr {
        Expr::Exp(base, exponent) => {
            if expr.has_hidden_domain() {
                return None;
            }
            let base = base.constant()?;
            if base.numer() <= 0 || base == Rational::ONE {
                return None;
            }
            let exponent = Polynomial::from_expr(exponent).ok()?;
            if !small_polynomial(&exponent) {
                return None;
            }
            Some(ExpDecomp {
                rest: Polynomial::constant(Rational::ZERO),
                term: Some(ExpTerm {
                    coeff: Rational::ONE,
                    base,
                    exponent,
                }),
            })
        }
        Expr::Add(a, b) => {
            let x = exp_decompose(a)?;
            let y = exp_decompose(b)?;
            Some(ExpDecomp {
                rest: x.rest.add(&y.rest).ok()?,
                term: combine_exp_terms(x.term, y.term, false)?,
            })
        }
        Expr::Sub(a, b) => {
            let x = exp_decompose(a)?;
            let y = exp_decompose(b)?;
            Some(ExpDecomp {
                rest: x.rest.sub(&y.rest).ok()?,
                term: combine_exp_terms(x.term, y.term, true)?,
            })
        }
        Expr::Neg(a) => {
            let x = exp_decompose(a)?;
            Some(ExpDecomp {
                rest: x.rest.neg().ok()?,
                term: match x.term {
                    None => None,
                    Some(term) => Some(ExpTerm {
                        coeff: term.coeff.negated()?,
                        ..term
                    }),
                },
            })
        }
        Expr::Mul(a, b) => {
            if let Some(by) = a.constant() {
                return scale_exp_decomp(exp_decompose(b)?, by);
            }
            if let Some(by) = b.constant() {
                return scale_exp_decomp(exp_decompose(a)?, by);
            }
            None
        }
        Expr::Div(a, b) => {
            if let Some(by) = b.constant() {
                if by.is_zero() {
                    return None;
                }
                return scale_exp_decomp(exp_decompose(a)?, Rational::ONE.over(by)?);
            }
            // A division by a power term, such as `8/2^x`, is a written
            // hidden domain, so `solve_special` refuses it before this point.
            None
        }
        _ => Some(ExpDecomp {
            rest: plain_polynomial(expr)?,
            term: None,
        }),
    }
}

/// Solves an affine exponential equation: the power terms of both sides fold
/// over one base and one exponent, the polynomial rests must cancel to a
/// constant, and that constant over the folded coefficient must be an exact
/// rational power of the base. Anything else stays grey.
pub(super) fn solve_exponent(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    let l = exp_decompose(left).ok_or(StepError::NotLinearOrQuadratic)?;
    let r = exp_decompose(right).ok_or(StepError::NotLinearOrQuadratic)?;
    let mut terms: Vec<ExpTerm> = Vec::new();
    if let Some(term) = l.term {
        terms.push(term);
    }
    if let Some(mut term) = r.term {
        term.coeff = term.coeff.negated().ok_or(StepError::Overflow)?;
        terms.push(term);
    }
    let first = terms.first().ok_or(StepError::NotLinearOrQuadratic)?;
    let (base, exponent) = (first.base, first.exponent.clone());
    let mut coeff = Rational::ZERO;
    for term in &terms {
        if term.base != base {
            return Err(StepError::NotLinearOrQuadratic);
        }
        let shift = term.exponent.sub(&exponent).map_err(StepError::Canon)?;
        if shift.degree().unwrap_or(0) > 0 {
            return Err(StepError::NotLinearOrQuadratic);
        }
        let factor = rational_power(base, shift.coeff(0)).ok_or(StepError::NoRationalRoots)?;
        coeff = coeff
            .plus(term.coeff.times(factor).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
    }
    let rest = r.rest.sub(&l.rest).map_err(StepError::Canon)?;
    if rest.degree().unwrap_or(0) > 0 {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let constant = rest.coeff(0);
    if coeff.is_zero() {
        return if constant.is_zero() {
            Ok(all_solutions())
        } else {
            Ok(no_solutions())
        };
    }
    let value = constant.over(coeff).ok_or(StepError::Overflow)?;
    if value.numer() <= 0 {
        return Ok(no_solutions());
    }
    let power = rational_log(base, value).ok_or(StepError::NoRationalRoots)?;
    solutions_from_polynomial(
        exponent
            .sub(&Polynomial::constant(power))
            .map_err(StepError::Canon)?,
    )
}

/// One logarithm term of a decomposed side: a constant coefficient times a
/// logarithm with a positive constant base, other than 1, and a polynomial
/// argument of degree at most two.
#[derive(Clone, Debug)]
pub(super) struct LogTerm {
    pub(super) coeff: Rational,
    pub(super) base: Rational,
    pub(super) arg: Polynomial,
}

#[derive(Clone, Debug)]
pub(super) struct LogDecomp {
    pub(super) rest: Polynomial,
    pub(super) terms: Vec<LogTerm>,
}

fn scale_log_decomp(mut decomp: LogDecomp, by: Rational) -> Option<LogDecomp> {
    decomp.rest = decomp.rest.mul(&Polynomial::constant(by)).ok()?;
    for term in &mut decomp.terms {
        term.coeff = term.coeff.times(by)?;
    }
    Some(decomp)
}

fn neg_log_decomp(mut decomp: LogDecomp) -> Option<LogDecomp> {
    decomp.rest = decomp.rest.neg().ok()?;
    for term in &mut decomp.terms {
        term.coeff = term.coeff.negated()?;
    }
    Some(decomp)
}

/// Reads a side as a polynomial plus a bounded number of logarithm terms.
/// A hidden written domain anywhere in the side is refused.
pub(super) fn log_decompose(expr: &Expr) -> Option<LogDecomp> {
    match expr {
        Expr::Log { base, arg } => {
            if expr.has_hidden_domain() {
                return None;
            }
            let base = base.constant()?;
            if base.numer() <= 0 || base == Rational::ONE {
                return None;
            }
            let arg = Polynomial::from_expr(arg).ok()?;
            if arg.degree().unwrap_or(0) > 2 {
                return None;
            }
            Some(LogDecomp {
                rest: Polynomial::constant(Rational::ZERO),
                terms: vec![LogTerm {
                    coeff: Rational::ONE,
                    base,
                    arg,
                }],
            })
        }
        Expr::Add(a, b) => {
            let mut x = log_decompose(a)?;
            let y = log_decompose(b)?;
            x.rest = x.rest.add(&y.rest).ok()?;
            x.terms.extend(y.terms);
            if x.terms.len() > 6 {
                return None;
            }
            Some(x)
        }
        Expr::Sub(a, b) => {
            let mut x = log_decompose(a)?;
            let y = neg_log_decomp(log_decompose(b)?)?;
            x.rest = x.rest.add(&y.rest).ok()?;
            x.terms.extend(y.terms);
            if x.terms.len() > 6 {
                return None;
            }
            Some(x)
        }
        Expr::Neg(a) => neg_log_decomp(log_decompose(a)?),
        Expr::Mul(a, b) => {
            if let Some(by) = a.constant() {
                return scale_log_decomp(log_decompose(b)?, by);
            }
            if let Some(by) = b.constant() {
                return scale_log_decomp(log_decompose(a)?, by);
            }
            None
        }
        Expr::Div(a, b) => {
            if let Some(by) = b.constant() {
                if by.is_zero() {
                    return None;
                }
                return scale_log_decomp(log_decompose(a)?, Rational::ONE.over(by)?);
            }
            None
        }
        _ => Some(LogDecomp {
            rest: plain_polynomial(expr)?,
            terms: Vec::new(),
        }),
    }
}

fn polynomial_power(poly: &Polynomial, by: u32) -> Result<Polynomial, StepError> {
    let mut out = Polynomial::constant(Rational::ONE);
    for _ in 0..by {
        out = out.mul(poly).map_err(StepError::Canon)?;
    }
    Ok(out)
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let rest = a % b;
        a = b;
        b = rest;
    }
    a.abs()
}

/// Solves a logarithm equation over one base. Clearing coefficient
/// denominators turns the term sum into a product of argument powers set
/// equal to an exact power of the base; candidates survive only where every
/// written argument is positive.
pub(super) fn solve_logarithm(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    let l = log_decompose(left).ok_or(StepError::NotLinearOrQuadratic)?;
    let r = log_decompose(right).ok_or(StepError::NotLinearOrQuadratic)?;
    let mut terms: Vec<LogTerm> = Vec::new();
    terms.extend(l.terms);
    for mut term in r.terms {
        term.coeff = term.coeff.negated().ok_or(StepError::Overflow)?;
        terms.push(term);
    }
    if terms.is_empty() || terms.len() > 6 {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if terms.iter().any(|t| t.coeff.is_zero()) {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let base = terms[0].base;
    if terms.iter().any(|t| t.base != base) {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let rest = r.rest.sub(&l.rest).map_err(StepError::Canon)?;
    if rest.degree().unwrap_or(0) > 0 {
        return Err(StepError::NotLinearOrQuadratic);
    }
    let mut scale = 1i128;
    for term in &terms {
        let denom = term.coeff.denom();
        let gcd = gcd_i128(scale, denom);
        scale = (scale / gcd)
            .checked_mul(denom)
            .ok_or(StepError::Overflow)?;
        if scale > 16 {
            return Err(StepError::NotLinearOrQuadratic);
        }
    }
    let scale_rational = Rational::new(scale, 1).ok_or(StepError::Overflow)?;
    let scaled_constant = rest
        .coeff(0)
        .times(scale_rational)
        .ok_or(StepError::Overflow)?;
    let value = rational_power(base, scaled_constant).ok_or(StepError::NoRationalRoots)?;
    let mut lhs = Polynomial::constant(Rational::ONE);
    let mut rhs = Polynomial::constant(value);
    let mut args: Vec<Polynomial> = Vec::new();
    for term in &terms {
        let exponent = term
            .coeff
            .times(scale_rational)
            .ok_or(StepError::Overflow)?;
        if exponent.denom() != 1 {
            return Err(StepError::NotLinearOrQuadratic);
        }
        let power = exponent.numer();
        if !(-8..=8).contains(&power) {
            return Err(StepError::NotLinearOrQuadratic);
        }
        if power > 0 {
            lhs = lhs
                .mul(&polynomial_power(&term.arg, power as u32)?)
                .map_err(StepError::Canon)?;
        } else if power < 0 {
            rhs = rhs
                .mul(&polynomial_power(&term.arg, (-power) as u32)?)
                .map_err(StepError::Canon)?;
        }
        args.push(term.arg.clone());
    }
    let delta = lhs.sub(&rhs).map_err(StepError::Canon)?;
    solutions_with_filter(rational_root_set(&delta)?, |at| {
        for arg in &args {
            if arg.evaluate(at).ok_or(StepError::Overflow)?.numer() <= 0 {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// Equations with roots, logs, or written exponents are solved only in the
/// bounded shapes above. A constant side against a plain polynomial keeps the
/// existing exact polynomial path. A pure radical equation goes to the
/// radical solver first: its decomposition refuses every written domain it
/// does not model, which is exactly the hidden-domain refusal, while a
/// modelled reciprocal radical keeps its domain through candidate filtering.
pub(super) fn solve_special(left: &Expr, right: &Expr) -> Result<Solutions, StepError> {
    let sqrt = left.contains_sqrt() || right.contains_sqrt();
    let log = left.contains_log() || right.contains_log();
    let exponent = left.contains_written_exponent() || right.contains_written_exponent();
    if sqrt && !log && !exponent {
        return solve_radical(left, right);
    }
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
pub(crate) fn rational_roots(poly: &Polynomial) -> Result<Vec<Rational>, CanonError> {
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
    candidates.extend(probe_values());
    for candidate in candidates {
        if let (Some(in_a), Some(in_b)) = (contains(a, candidate), contains(b, candidate)) {
            if in_a != in_b {
                return Some(candidate);
            }
        }
    }
    None
}

/// Small exact probe values that separate a cofinite set (or the empty
/// set) from another when no root candidate does.
fn probe_values() -> Vec<Rational> {
    let mut candidates = Vec::new();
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
    candidates
}

/// A rational value the claimed set `b` contains but the proven set `a`
/// does not: a false solution as written. Preferred over a merely
/// missing value, because that written value is what makes the step red.
pub(super) fn rational_extra_witness(a: &SolutionList, b: &SolutionList) -> Option<Rational> {
    let b_poly = if b.everything { &b.excluded } else { &b.roots };
    let mut candidates = Vec::new();
    if let Ok(roots) = rational_roots(b_poly) {
        candidates.extend(roots);
    }
    candidates.extend(probe_values());
    for candidate in candidates {
        if let (Some(in_a), Some(in_b)) = (contains(a, candidate), contains(b, candidate)) {
            if in_b && !in_a {
                return Some(candidate);
            }
        }
    }
    None
}

/// Whether every real root of `inner` is a real root of `outer`, exactly:
/// after removing the shared factor, no real root of `inner` remains.
fn roots_subset(inner: &Polynomial, outer: &Polynomial) -> Result<bool, StepError> {
    if inner.is_zero() || outer.is_zero() {
        return Ok(false);
    }
    let shared = inner.gcd_poly(outer).map_err(StepError::Canon)?;
    let only = inner.div_exact(&shared).map_err(StepError::Canon)?;
    Ok(only.real_roots().map_err(StepError::Canon)? == 0)
}

/// Whether `claimed` is a nonempty proper subset of `proven`: every
/// written solution is a true one, but the full set is not claimed. The
/// caller has already established that the sets differ.
fn is_incomplete_solution_set(
    proven: &SolutionList,
    claimed: &SolutionList,
) -> Result<bool, StepError> {
    let nonempty = |poly: &Polynomial| -> Result<bool, StepError> {
        Ok(!poly.is_zero() && poly.real_roots().map_err(StepError::Canon)? > 0)
    };
    match (proven.everything, claimed.everything) {
        (false, false) => {
            Ok(nonempty(&claimed.roots)?
                && roots_subset(&claimed.roots, &proven.roots)?)
        }
        (true, true) => {
            // Both cofinite: the claimed set is smaller exactly when it
            // excludes every point the proven set excludes, and more.
            roots_subset(&proven.excluded, &claimed.excluded)
        }
        (true, false) => {
            // A finite claimed set inside a cofinite proven set: it must
            // avoid every excluded point, and it is never the whole set.
            if !nonempty(&claimed.roots)? || proven.excluded.is_zero() {
                Ok(false)
            } else {
                let shared = claimed
                    .roots
                    .gcd_poly(&proven.excluded)
                    .map_err(StepError::Canon)?;
                Ok(shared.real_roots().map_err(StepError::Canon)? == 0)
            }
        }
        (false, true) => Ok(false),
    }
}

/// Compares a claimed equation solution set `b` with the proven set `a`
/// it follows from. Equal sets are proven right. A nonempty proper
/// subset with no false solution is grey as incomplete, never red. Any
/// false solution is red with that exact counterexample, preferred over
/// a merely missing one.
pub(super) fn compare_equation_lists(
    a: &SolutionList,
    b: &SolutionList,
) -> Result<Step, StepError> {
    if same_solution_lists(a, b)? {
        return Ok(Step::Right);
    }
    if is_incomplete_solution_set(a, b)? {
        return Ok(Step::Unsupported(StepError::IncompleteSolutions));
    }
    match rational_extra_witness(a, b).or_else(|| rational_witness(a, b)) {
        Some(counterexample) => Ok(Step::Wrong {
            counterexample: Counterexample::x(counterexample),
        }),
        None => Err(StepError::NoCounterexample),
    }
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
            counterexample: Counterexample::hole(at),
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
