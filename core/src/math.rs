//! Exact one-variable expressions: rational numbers, canonical polynomials,
//! and step checking. No value is ever a float, and unsupported input is a
//! refusal rather than a guess.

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
}

/// Whether two expressions are the same polynomial. Unsupported input returns
/// an error; callers must keep it grey rather than treating it as unequal.
pub fn equivalent(a: &Expr, b: &Expr) -> Result<bool, CanonError> {
    Ok(Polynomial::from_expr(a)? == Polynomial::from_expr(b)?)
}

/// A linear equation in `x`, held as the polynomial `left - right = 0`.
struct Equation {
    poly: Polynomial,
}

impl Equation {
    fn parse(s: &str) -> Result<Self, StepError> {
        let mut parts = s.split('=');
        let left = parts.next().unwrap_or_default().trim();
        let right = parts.next().ok_or(StepError::NoEquals)?.trim();
        if parts.next().is_some() {
            return Err(StepError::ManyEquals);
        }
        if left.is_empty() || right.is_empty() {
            return Err(StepError::EmptySide);
        }
        let left = parse(left).map_err(StepError::Parse)?;
        let right = parse(right).map_err(StepError::Parse)?;
        let poly = Polynomial::from_expr(&Expr::Sub(Box::new(left), Box::new(right))).map_err(StepError::Canon)?;
        Ok(Equation { poly })
    }

    /// Every exact solution, for a linear or factorable quadratic equation.
    /// Anything else is outside this slice and stays grey.
    fn solutions(&self) -> Result<Vec<Rational>, StepError> {
        match self.poly.degree() {
            Some(1) => {
                let (a, b) = (self.poly.coeff(1), self.poly.coeff(0));
                let root = b.negated().and_then(|b| b.over(a)).ok_or(StepError::Overflow)?;
                Ok(vec![root])
            }
            Some(2) => {
                let (a, b, c) = (self.poly.coeff(2), self.poly.coeff(1), self.poly.coeff(0));
                let discriminant = b
                    .times(b)
                    .and_then(|b2| a.times(c).and_then(|ac| ac.times(Rational::from_int(4))).and_then(|ac4| b2.minus(ac4)))
                    .ok_or(StepError::Overflow)?;
                let root = discriminant.exact_sqrt().ok_or(StepError::NoRationalRoots)?;
                let two_a = a.times(Rational::from_int(2)).ok_or(StepError::Overflow)?;
                let negative_b = b.negated().ok_or(StepError::Overflow)?;
                let one = negative_b.plus(root).and_then(|v| v.over(two_a)).ok_or(StepError::Overflow)?;
                if root.is_zero() {
                    return Ok(vec![one]);
                }
                let two = negative_b.minus(root).and_then(|v| v.over(two_a)).ok_or(StepError::Overflow)?;
                Ok(vec![one, two])
            }
            _ => Err(StepError::NotLinearOrQuadratic),
        }
    }
}

fn same_solutions(a: &[Rational], b: &[Rational]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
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
    NotLinearOrQuadratic,
    NoRationalRoots,
    Overflow,
    NoCounterexample,
    /// A previous unreadable line left no proven line to check against.
    NoContext,
    /// The reader could not produce a confident, well-formed transcript.
    Unreadable,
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

fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    let previous = Equation::parse(previous)?;
    let current = Equation::parse(current)?;
    let (a, b) = (previous.solutions()?, current.solutions()?);
    if same_solutions(&a, &b) {
        return Ok(Step::Right);
    }
    // Prefer a root the previous line has and the current one lost; if the
    // step added a root instead, that root is the distinguishing value.
    let counterexample = a
        .iter()
        .find(|x| !b.contains(x))
        .or_else(|| b.iter().find(|x| !a.contains(x)))
        .ok_or(StepError::NoCounterexample)?;
    Ok(Step::Wrong { counterexample: *counterexample })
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
        assert_eq!(check_step("x^3=8", "x=2"), Step::Unsupported(StepError::NotLinearOrQuadratic));
        assert_eq!(check_step("x^2=2", "x=1.414"), Step::Unsupported(StepError::NoRationalRoots));
        assert_eq!(check_step("x^2+1=0", "x=1"), Step::Unsupported(StepError::NoRationalRoots));
        assert_eq!(check_step("2x+3", "2x=4"), Step::Unsupported(StepError::NoEquals));
        assert_eq!(check_step("x==3", "x=3"), Step::Unsupported(StepError::ManyEquals));
        assert_eq!(check_step("x=", "x=3"), Step::Unsupported(StepError::EmptySide));
        assert_eq!(check_step("x+y=3", "x=3"), Step::Unsupported(StepError::Parse(ParseError::MultipleVariables)));
        assert_eq!(check_step("1/x=2", "x=1/2"), Step::Unsupported(StepError::Canon(CanonError::DivisorHasVariable)));
        assert_eq!(check_step("0=0", "0=0"), Step::Unsupported(StepError::NotLinearOrQuadratic));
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
