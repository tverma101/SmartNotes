//! Exact coordinate-geometry claims: distance, midpoint, slope and circles.
//!
//! The shared parser accepts one variable only, so this lane carries its own
//! small reader for expressions in the plain variables `x` and `y` (circle
//! equations) and in the named coordinates `x1`, `x2`, `y1` and `y2` (the
//! two written points of a distance, midpoint or slope formula), exactly as
//! `multivar` and `trig_two` do for their shapes. It never changes the
//! shared parser or the meaning of any existing lane.
//!
//! Forms, each documented in `docs/checking.md`:
//!
//! - a distance claim: `sqrt((x2-x1)^2 + (y2-y1)^2) = sqrt((x1-x2)^2 +
//!   (y1-y2)^2)`, `distance((1, 2), (4, 6)) = 5`, or the bare distance
//!   formula as one derivation line;
//! - a slope claim: `(y2-y1)/(x2-x1) = (y1-y2)/(x1-x2)`, the bare slope
//!   formula, `slope((1, 2), (4, 6)) = 4/3`, and a vertical slope claimed
//!   as `undefined`;
//! - a midpoint claim: `((x1+x2)/2, (y1+y2)/2) = ((x2+x1)/2, (y2+y1)/2)`,
//!   `((1+5)/2, (2+6)/2) = (3, 4)`, or `midpoint((1, 2), (5, 6)) = (3, 4)`;
//! - a circle equation step: `(x-1)^2 + (y-2)^2 = 9` followed by its
//!   expanded form `x^2 + y^2 - 2x - 4y - 5 = 0` is the same conic, and a
//!   wrong centre or radius is red at an exact point on one circle but not
//!   the other.
//!
//! No point is sampled for a proof: identities are cross-multiplied exact
//! rational functions, circles are compared as polynomials up to a nonzero
//! rational multiple, and a wrong claim is red only with an exact witness
//! (a named-coordinate assignment, or a point on exactly one circle). With
//! no such witness the line stays grey. A three-dimensional distance claim
//! with constant rational points is read the same way; three-dimensional
//! midpoint or slope claims, three-dimensional points with variables or
//! non-rational coordinates, conics that are not circles and polar
//! coordinates stay grey by name.

use super::*;
use std::collections::BTreeMap;

/// Variable indices in every polynomial here.
const VAR_X: usize = 0;
const VAR_Y: usize = 1;
const VAR_X1: usize = 2;
const VAR_X2: usize = 3;
const VAR_Y1: usize = 4;
const VAR_Y2: usize = 5;
/// Names for witness assignments, in variable-index order.
const VAR_NAMES: [&str; 6] = ["x", "y", "x1", "x2", "y1", "y2"];
/// The largest exponent of one variable in a polynomial here.
const MAX_COORD_EXPONENT: u32 = 8;
/// The largest number of monomials one polynomial here may hold.
const MAX_COORD_TERMS: usize = 128;
/// Deepest expression tree this lane walks, as in the trig walkers.
const MAX_COORD_DEPTH: usize = 48;

/// One parsed expression in the bounded grammar this lane reads.
#[derive(Clone, Debug, PartialEq, Eq)]
enum CExpr {
    Number(Rational),
    Var(usize),
    Neg(Box<CExpr>),
    Add(Box<CExpr>, Box<CExpr>),
    Sub(Box<CExpr>, Box<CExpr>),
    Mul(Box<CExpr>, Box<CExpr>),
    Div(Box<CExpr>, Box<CExpr>),
    Pow(Box<CExpr>, i32),
    Sqrt(Box<CExpr>),
}

impl CExpr {
    /// Whether the expression names any variable.
    fn has_var(&self) -> bool {
        match self {
            CExpr::Number(_) => false,
            CExpr::Var(_) => true,
            CExpr::Neg(a) | CExpr::Pow(a, _) | CExpr::Sqrt(a) => a.has_var(),
            CExpr::Add(a, b) | CExpr::Sub(a, b) | CExpr::Mul(a, b) | CExpr::Div(a, b) => {
                a.has_var() || b.has_var()
            }
        }
    }

    /// Whether the expression names a named coordinate (`x1` and friends)
    /// rather than only a plain `x` or `y`.
    fn has_named(&self) -> bool {
        match self {
            CExpr::Number(_) => false,
            CExpr::Var(v) => *v >= VAR_X1,
            CExpr::Neg(a) | CExpr::Pow(a, _) | CExpr::Sqrt(a) => a.has_named(),
            CExpr::Add(a, b) | CExpr::Sub(a, b) | CExpr::Mul(a, b) | CExpr::Div(a, b) => {
                a.has_named() || b.has_named()
            }
        }
    }
}

/// Why a coordinate expression could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CoordRead {
    Form,
    Unsupported,
    Overflow,
}

impl From<CoordRead> for StepError {
    fn from(read: CoordRead) -> Self {
        match read {
            CoordRead::Overflow => StepError::Overflow,
            CoordRead::Form | CoordRead::Unsupported => StepError::UnsupportedCoord,
        }
    }
}

struct CoordReader {
    s: Vec<char>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl CoordReader {
    fn new(text: &str) -> Self {
        CoordReader {
            s: text.chars().collect(),
            at: 0,
            deep: 0,
            nodes: 0,
        }
    }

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

    fn bump(&mut self) -> Result<(), CoordRead> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Err(CoordRead::Unsupported);
        }
        Ok(())
    }

    fn word_at(&self, word: &str) -> bool {
        let mut at = self.at;
        for c in word.chars() {
            if self.s.get(at) != Some(&c) {
                return false;
            }
            at += 1;
        }
        !self.s.get(at).is_some_and(|c| c.is_ascii_alphanumeric())
    }

    fn keyword(&mut self, word: &str) -> bool {
        if !self.word_at(word) {
            return false;
        }
        self.at += word.chars().count();
        true
    }

    fn at_factor_start(&self) -> bool {
        match self.peek() {
            Some(c) => {
                c == '('
                    || c == '√'
                    || c.is_ascii_alphabetic()
                    || matches!(c, 'x' | 'y' | 'X' | 'Y' | '₁' | '₂')
            }
            None => false,
        }
    }

    fn expr(&mut self) -> Result<CExpr, CoordRead> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = CExpr::Add(Box::new(left), Box::new(right));
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = CExpr::Sub(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<CExpr, CoordRead> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = CExpr::Mul(Box::new(left), Box::new(right));
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = CExpr::Div(Box::new(left), Box::new(right));
                }
                _ if self.at_factor_start() => {
                    let right = self.unary()?;
                    self.bump()?;
                    left = CExpr::Mul(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<CExpr, CoordRead> {
        self.deep += 1;
        if self.deep > MAX_COORD_DEPTH {
            self.deep -= 1;
            return Err(CoordRead::Unsupported);
        }
        let out = self.unary_inner();
        self.deep -= 1;
        out
    }

    fn unary_inner(&mut self) -> Result<CExpr, CoordRead> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.bump()?;
                Ok(CExpr::Neg(Box::new(self.unary()?)))
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Result<CExpr, CoordRead> {
        let base = self.primary()?;
        self.space();
        if self.eat("^").is_some() {
            return self.power_tail(base);
        }
        if self.peek().is_some_and(is_coord_superscript) {
            let by = self.superscript()?;
            self.bump()?;
            return Ok(CExpr::Pow(Box::new(base), by));
        }
        Ok(base)
    }

    fn power_tail(&mut self, base: CExpr) -> Result<CExpr, CoordRead> {
        self.space();
        // A written half power is a square root, as in `x^(1/2)`.
        let saved = self.at;
        let half = self.eat("(").is_some()
            && self.eat("1").is_some()
            && self.eat("/").is_some()
            && self.eat("2").is_some()
            && self.eat(")").is_some();
        if half {
            self.bump()?;
            return Ok(CExpr::Sqrt(Box::new(base)));
        }
        self.at = saved;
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
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(v as i64))
                .ok_or(CoordRead::Unsupported)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(CoordRead::Unsupported);
        }
        let next = self.peek();
        self.space();
        if paren {
            if self.eat(")").is_none() {
                return Err(CoordRead::Unsupported);
            }
        } else if next.is_some_and(|c| c == '.' || c == '(' || c == '^' || c.is_alphabetic()) {
            return Err(CoordRead::Unsupported);
        }
        let by = i32::try_from(sign * n).map_err(|_| CoordRead::Unsupported)?;
        self.bump()?;
        Ok(CExpr::Pow(Box::new(base), by))
    }

    fn superscript(&mut self) -> Result<i32, CoordRead> {
        let mut n = 0i64;
        let mut any = false;
        while let Some(v) = self.peek().and_then(coord_superscript_digit) {
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(v))
                .ok_or(CoordRead::Unsupported)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(CoordRead::Unsupported);
        }
        i32::try_from(n).map_err(|_| CoordRead::Unsupported)
    }

    fn primary(&mut self) -> Result<CExpr, CoordRead> {
        self.bump()?;
        self.space();
        if self.eat("(").is_some() {
            let out = self.expr()?;
            self.space();
            if self.eat(")").is_none() {
                return Err(CoordRead::Form);
            }
            return Ok(out);
        }
        if self.keyword("sqrt") {
            return Ok(CExpr::Sqrt(Box::new(self.call_arg()?)));
        }
        if self.eat("√").is_some() {
            self.space();
            if self.peek() == Some('(') {
                return Ok(CExpr::Sqrt(Box::new(self.call_arg()?)));
            }
            return Ok(CExpr::Sqrt(Box::new(self.primary()?)));
        }
        match self.peek() {
            Some(c) if c.is_ascii_alphabetic() || matches!(c, '₁' | '₂') => self.variable(),
            Some(c) if c.is_ascii_digit() || c == '.' => self.number(),
            _ => Err(CoordRead::Form),
        }
    }

    fn call_arg(&mut self) -> Result<CExpr, CoordRead> {
        self.space();
        if self.eat("(").is_none() {
            return Err(CoordRead::Form);
        }
        let out = self.expr()?;
        self.space();
        if self.eat(")").is_none() {
            return Err(CoordRead::Form);
        }
        Ok(out)
    }

    /// One variable: `x`, `y`, or a named coordinate `x1`, `x_1`, `x_{1}`
    /// or `x₁` (and the `2` forms). Any other name is refused.
    fn variable(&mut self) -> Result<CExpr, CoordRead> {
        let first = self.peek().ok_or(CoordRead::Form)?;
        let base = match first {
            'x' | 'X' => VAR_X,
            'y' | 'Y' => VAR_Y,
            _ => return Err(CoordRead::Unsupported),
        };
        self.at += 1;
        // A subscript digit, plain, underscored, braced or unicode.
        let subscript = match self.peek() {
            Some('1') => {
                self.at += 1;
                Some(1)
            }
            Some('2') => {
                self.at += 1;
                Some(2)
            }
            Some('₁') => {
                self.at += 1;
                Some(1)
            }
            Some('₂') => {
                self.at += 1;
                Some(2)
            }
            Some('_') => {
                let save = self.at;
                self.at += 1;
                let braced = self.eat("{").is_some();
                let digit = match self.peek() {
                    Some('1') => Some(1),
                    Some('2') => Some(2),
                    _ => None,
                };
                match digit {
                    Some(d) => {
                        self.at += 1;
                        if braced && self.eat("}").is_none() {
                            return Err(CoordRead::Form);
                        }
                        Some(d)
                    }
                    None => {
                        self.at = save;
                        None
                    }
                }
            }
            _ => None,
        };
        if self.peek().is_some_and(|c| c.is_ascii_alphanumeric()) {
            return Err(CoordRead::Unsupported);
        }
        let var = match subscript {
            None => base,
            Some(1) => {
                if base == VAR_X {
                    VAR_X1
                } else {
                    VAR_Y1
                }
            }
            Some(_) => {
                if base == VAR_X {
                    VAR_X2
                } else {
                    VAR_Y2
                }
            }
        };
        Ok(CExpr::Var(var))
    }

    fn number(&mut self) -> Result<CExpr, CoordRead> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n
                        .checked_mul(10)
                        .and_then(|v| v.checked_add(c as i128 - '0' as i128))
                        .ok_or(CoordRead::Overflow)?;
                    if dot {
                        d = d.checked_mul(10).ok_or(CoordRead::Overflow)?;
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
        if digits == 0 || (dot && places == 0) {
            return Err(CoordRead::Form);
        }
        let value = Rational::new(n, d).ok_or(CoordRead::Overflow)?;
        Ok(CExpr::Number(value))
    }
}

/// Whether `c` is a superscript digit this reader accepts.
fn is_coord_superscript(c: char) -> bool {
    coord_superscript_digit(c).is_some()
}

fn coord_superscript_digit(c: char) -> Option<i64> {
    match c {
        '⁰' => Some(0),
        '¹' => Some(1),
        '²' => Some(2),
        '³' => Some(3),
        '⁴' => Some(4),
        '⁵' => Some(5),
        '⁶' => Some(6),
        '⁷' => Some(7),
        '⁸' => Some(8),
        '⁹' => Some(9),
        _ => None,
    }
}

/// Parses one whole coordinate expression, or refuses it.
fn parse_coord_expr(text: &str) -> Result<CExpr, StepError> {
    let mut reader = CoordReader::new(text);
    let expr = reader.expr().map_err(StepError::from)?;
    reader.space();
    if reader.at != reader.s.len() {
        return Err(StepError::UnsupportedCoord);
    }
    Ok(expr)
}

/// An exact polynomial in the six variables above: one rational coefficient
/// per exponent vector. Zero coefficients are never stored.
#[derive(Clone, Debug, PartialEq, Eq)]
struct CoordPoly {
    terms: BTreeMap<[u32; 6], Rational>,
}

impl CoordPoly {
    fn zero() -> Self {
        CoordPoly {
            terms: BTreeMap::new(),
        }
    }

    fn constant(value: Rational) -> Result<Self, StepError> {
        let mut poly = Self::zero();
        poly.add_term([0; 6], value)?;
        Ok(poly)
    }

    fn variable(var: usize) -> Self {
        let mut exps = [0; 6];
        exps[var] = 1;
        let mut poly = Self::zero();
        poly.terms.insert(exps, Rational::ONE);
        poly
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn coeff(&self, exps: [u32; 6]) -> Rational {
        self.terms.get(&exps).copied().unwrap_or(Rational::ZERO)
    }

    fn add_term(&mut self, exps: [u32; 6], value: Rational) -> Result<(), StepError> {
        if value.is_zero() {
            return Ok(());
        }
        if exps.iter().any(|e| *e > MAX_COORD_EXPONENT) {
            return Err(StepError::UnsupportedCoord);
        }
        let slot = self.terms.entry(exps).or_insert(Rational::ZERO);
        *slot = slot.plus(value).ok_or(StepError::Overflow)?;
        if slot.is_zero() {
            self.terms.remove(&exps);
        }
        if self.terms.len() > MAX_COORD_TERMS {
            return Err(StepError::UnsupportedCoord);
        }
        Ok(())
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (exps, value) in &self.terms {
            out.add_term(*exps, value.negated().ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (exps, value) in &other.terms {
            out.add_term(*exps, *value)?;
        }
        Ok(out)
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        self.add(&other.neg()?)
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (aexps, a) in &self.terms {
            for (bexps, b) in &other.terms {
                let mut exps = [0; 6];
                for i in 0..6 {
                    exps[i] = aexps[i] + bexps[i];
                }
                out.add_term(exps, a.times(*b).ok_or(StepError::Overflow)?)?;
            }
        }
        Ok(out)
    }

    fn pow(&self, by: u32) -> Result<Self, StepError> {
        let mut out = Self::constant(Rational::ONE)?;
        for _ in 0..by {
            out = out.mul(self)?;
        }
        Ok(out)
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (exps, value) in &self.terms {
            out.add_term(*exps, value.times(by).ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    /// The one rational value, when every term is constant.
    fn as_constant(&self) -> Option<Rational> {
        match self.terms.len() {
            0 => Some(Rational::ZERO),
            1 => {
                let (exps, value) = self.terms.iter().next()?;
                if exps.iter().all(|e| *e == 0) {
                    Some(*value)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// The variables this polynomial names.
    fn variables(&self) -> Vec<usize> {
        let mut vars = Vec::new();
        for exps in self.terms.keys() {
            for (var, e) in exps.iter().enumerate() {
                if *e > 0 && !vars.contains(&var) {
                    vars.push(var);
                }
            }
        }
        vars.sort_unstable();
        vars
    }

    fn evaluate(&self, at: &[Rational; 6]) -> Result<Rational, StepError> {
        let mut total = Rational::ZERO;
        for (exps, value) in &self.terms {
            let mut term = *value;
            for (var, e) in exps.iter().enumerate() {
                if *e > 0 {
                    let power = i32::try_from(*e).map_err(|_| StepError::Overflow)?;
                    term = term
                        .times(at[var].pow(power).ok_or(StepError::Overflow)?)
                        .ok_or(StepError::Overflow)?;
                }
            }
            total = total.plus(term).ok_or(StepError::Overflow)?;
        }
        Ok(total)
    }
}

/// An exact rational function: a numerator over a denominator polynomial.
/// The denominator is never the zero polynomial.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RatFunc {
    num: CoordPoly,
    den: CoordPoly,
}

impl RatFunc {
    fn constant(value: Rational) -> Result<Self, StepError> {
        Ok(RatFunc {
            num: CoordPoly::constant(value)?,
            den: CoordPoly::constant(Rational::ONE)?,
        })
    }

    fn variables(&self) -> Vec<usize> {
        let mut vars = self.num.variables();
        for var in self.den.variables() {
            if !vars.contains(&var) {
                vars.push(var);
            }
        }
        vars.sort_unstable();
        vars
    }

    /// The exact value at one assignment, or None where the denominator
    /// vanishes there (or the arithmetic overflows).
    fn evaluate(&self, at: &[Rational; 6]) -> Option<Rational> {
        let den = self.den.evaluate(at).ok()?;
        if den.is_zero() {
            return None;
        }
        self.num.evaluate(at).ok()?.over(den)
    }

    /// The one rational value, when numerator and denominator are constant.
    fn as_constant(&self) -> Option<Rational> {
        let num = self.num.as_constant()?;
        let den = self.den.as_constant()?;
        if den.is_zero() {
            None
        } else {
            num.over(den)
        }
    }

    fn square(&self) -> Result<Self, StepError> {
        Ok(RatFunc {
            num: self.num.pow(2)?,
            den: self.den.pow(2)?,
        })
    }
}

/// Reads an expression with no square root as a rational function.
fn ratfunc_of(expr: &CExpr) -> Result<RatFunc, StepError> {
    match expr {
        CExpr::Number(value) => RatFunc::constant(*value),
        CExpr::Var(var) => Ok(RatFunc {
            num: CoordPoly::variable(*var),
            den: CoordPoly::constant(Rational::ONE)?,
        }),
        CExpr::Neg(inner) => {
            let inner = ratfunc_of(inner)?;
            Ok(RatFunc {
                num: inner.num.neg()?,
                den: inner.den,
            })
        }
        CExpr::Add(a, b) => {
            let (a, b) = (ratfunc_of(a)?, ratfunc_of(b)?);
            if a.den == b.den {
                return Ok(RatFunc {
                    num: a.num.add(&b.num)?,
                    den: a.den,
                });
            }
            Ok(RatFunc {
                num: a.num.mul(&b.den)?.add(&b.num.mul(&a.den)?)?,
                den: a.den.mul(&b.den)?,
            })
        }
        CExpr::Sub(a, b) => {
            let (a, b) = (ratfunc_of(a)?, ratfunc_of(b)?);
            if a.den == b.den {
                return Ok(RatFunc {
                    num: a.num.sub(&b.num)?,
                    den: a.den,
                });
            }
            Ok(RatFunc {
                num: a.num.mul(&b.den)?.sub(&b.num.mul(&a.den)?)?,
                den: a.den.mul(&b.den)?,
            })
        }
        CExpr::Mul(a, b) => {
            let (a, b) = (ratfunc_of(a)?, ratfunc_of(b)?);
            Ok(RatFunc {
                num: a.num.mul(&b.num)?,
                den: a.den.mul(&b.den)?,
            })
        }
        CExpr::Div(a, b) => {
            let (a, b) = (ratfunc_of(a)?, ratfunc_of(b)?);
            if b.num.is_zero() {
                return Err(StepError::UnsupportedCoord);
            }
            Ok(RatFunc {
                num: a.num.mul(&b.den)?,
                den: a.den.mul(&b.num)?,
            })
        }
        CExpr::Pow(base, by) => {
            if by.unsigned_abs() > MAX_COORD_EXPONENT {
                return Err(StepError::UnsupportedCoord);
            }
            let base = ratfunc_of(base)?;
            if *by == 0 {
                if base.num.is_zero() {
                    return Err(StepError::UnsupportedCoord);
                }
                if base.num.as_constant().is_some() && base.den.as_constant().is_some() {
                    return RatFunc::constant(Rational::ONE);
                }
                let keep = base.num.mul(&base.den)?;
                return Ok(RatFunc {
                    num: keep.clone(),
                    den: keep,
                });
            }
            if *by > 0 {
                let by = u32::try_from(*by).map_err(|_| StepError::Overflow)?;
                Ok(RatFunc {
                    num: base.num.pow(by)?,
                    den: base.den.pow(by)?,
                })
            } else {
                if base.num.is_zero() {
                    return Err(StepError::UnsupportedCoord);
                }
                let by = by.unsigned_abs();
                Ok(RatFunc {
                    num: base.den.pow(by)?,
                    den: base.num.pow(by)?,
                })
            }
        }
        CExpr::Sqrt(_) => Err(StepError::UnsupportedCoord),
    }
}

/// Reads an expression as one polynomial, allowing only division by a
/// nonzero constant. Used for circle equations in `x` and `y`.
fn poly_of(expr: &CExpr) -> Result<CoordPoly, StepError> {
    match expr {
        CExpr::Number(value) => CoordPoly::constant(*value),
        CExpr::Var(var) => Ok(CoordPoly::variable(*var)),
        CExpr::Neg(inner) => poly_of(inner)?.neg(),
        CExpr::Add(a, b) => poly_of(a)?.add(&poly_of(b)?),
        CExpr::Sub(a, b) => poly_of(a)?.sub(&poly_of(b)?),
        CExpr::Mul(a, b) => poly_of(a)?.mul(&poly_of(b)?),
        CExpr::Div(a, b) => {
            let divisor = poly_of(b)?
                .as_constant()
                .ok_or(StepError::UnsupportedCoord)?;
            if divisor.is_zero() {
                return Err(StepError::UnsupportedCoord);
            }
            poly_of(a)?.scale(Rational::ONE.over(divisor).ok_or(StepError::Overflow)?)
        }
        CExpr::Pow(base, by) => {
            if *by == 0 {
                let b = poly_of(base)?;
                if b.as_constant().is_none_or(|v| v.is_zero()) {
                    return Err(StepError::UnsupportedCoord);
                }
                CoordPoly::constant(Rational::ONE)
            } else if *by < 0 {
                let value = poly_of(base)?
                    .as_constant()
                    .ok_or(StepError::UnsupportedCoord)?;
                let value = value.pow(*by).ok_or(StepError::Overflow)?;
                CoordPoly::constant(value)
            } else {
                let by = u32::try_from(*by).map_err(|_| StepError::Overflow)?;
                if by > MAX_COORD_EXPONENT {
                    return Err(StepError::UnsupportedCoord);
                }
                poly_of(base)?.pow(by)
            }
        }
        CExpr::Sqrt(_) => Err(StepError::UnsupportedCoord),
    }
}

/// The exact rational value of a variable-free expression, when every
/// square root in it is rational.
fn rational_of(expr: &CExpr) -> Option<Rational> {
    match expr {
        CExpr::Number(value) => Some(*value),
        CExpr::Var(_) => None,
        CExpr::Neg(inner) => rational_of(inner)?.negated(),
        CExpr::Add(a, b) => rational_of(a)?.plus(rational_of(b)?),
        CExpr::Sub(a, b) => rational_of(a)?.minus(rational_of(b)?),
        CExpr::Mul(a, b) => rational_of(a)?.times(rational_of(b)?),
        CExpr::Div(a, b) => rational_of(a)?.over(rational_of(b)?),
        CExpr::Pow(base, by) => {
            let value = rational_of(base)?;
            if *by == 0 && value.is_zero() {
                return None;
            }
            value.pow(*by)
        }
        CExpr::Sqrt(inner) => rational_of(inner)?.exact_sqrt(),
    }
}

/// The exact `a + b*sqrt(d)` value of a variable-free expression, when
/// every square root in it stays in that one-radical form.
fn surd_of(expr: &CExpr) -> Option<Surd> {
    match expr {
        CExpr::Number(value) => Some(Surd::of_rational(*value)),
        CExpr::Var(_) => None,
        CExpr::Neg(inner) => surd_of(inner)?.neg(),
        CExpr::Add(a, b) => surd_of(a)?.add(surd_of(b)?),
        CExpr::Sub(a, b) => surd_of(a)?.sub(surd_of(b)?),
        CExpr::Mul(a, b) => surd_of(a)?.mul(surd_of(b)?),
        CExpr::Div(a, b) => surd_of(a)?.div(surd_of(b)?),
        CExpr::Pow(base, by) => {
            let value = surd_of(base)?;
            if *by == 0 && value.rational() == Some(Rational::ZERO) {
                return None;
            }
            value.pow(*by)
        }
        CExpr::Sqrt(inner) => Surd::sqrt(surd_of(inner)?.rational()?),
    }
}

/// Whether two polynomials are one nonzero rational multiple of each
/// other, so they vanish at exactly the same points.
fn polys_proportional(a: &CoordPoly, b: &CoordPoly) -> bool {
    if a.is_zero() || b.is_zero() {
        return a.is_zero() && b.is_zero();
    }
    if a.terms.len() != b.terms.len() {
        return false;
    }
    let Some((_, first_b)) = b.terms.iter().next() else {
        return false;
    };
    let Some((first_exps, first_a)) = a.terms.iter().next() else {
        return false;
    };
    if !b.terms.contains_key(first_exps) {
        return false;
    }
    let Some(ratio) = first_a.over(*first_b) else {
        return false;
    };
    if ratio.is_zero() {
        return false;
    }
    a.terms.iter().all(|(exps, value)| {
        b.terms
            .get(exps)
            .and_then(|other| other.times(ratio))
            .is_some_and(|scaled| scaled == *value)
    })
}

/// Whether two rational functions name the same values on the same domain:
/// cross-multiplied numerators agree and denominators are proportional.
fn ratfuncs_equivalent(a: &RatFunc, b: &RatFunc) -> Result<bool, StepError> {
    let cross = a.num.mul(&b.den)?.sub(&b.num.mul(&a.den)?)?;
    Ok(cross.is_zero() && polys_proportional(&a.den, &b.den))
}

/// Finds one exact assignment to the named variables where `test` holds,
/// scanning a fixed small grid in a fixed order. This only ever produces a
/// witness; a proof of identity above never rests on it.
fn find_witness<F: Fn(&[Rational; 6]) -> bool>(
    vars: &[usize],
    test: F,
) -> Option<Vec<(String, Rational)>> {
    let values: &[i128] = if vars.len() <= 4 {
        &[0, 1, -1, 2, -2, 3]
    } else {
        &[0, 1, 2]
    };
    let total = values.len().pow(u32::try_from(vars.len()).unwrap_or(6));
    if total > 20_000 {
        return None;
    }
    for code in 0..total {
        let mut at = [Rational::ZERO; 6];
        let mut rest = code;
        for var in vars {
            at[*var] = Rational::from_int(values[rest % values.len()]);
            rest /= values.len();
        }
        if test(&at) {
            return Some(
                vars.iter()
                    .map(|var| (VAR_NAMES[*var].to_string(), at[*var]))
                    .collect(),
            );
        }
    }
    None
}

/// Renders `sqrt(r)` at an exact assignment: the surd form when this slice
/// can name it, otherwise the square root of the exact rational itself.
fn render_root(value: Rational) -> String {
    Surd::sqrt(value).map_or_else(
        || format!("sqrt({})", rational_text(value)),
        |surd| surd.written(),
    )
}

/// Splits at commas that sit outside every bracket pair.
fn split_top_commas(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(text[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim());
    parts
}

/// Whether a side text is a parenthesised pair `(a, b)`.
fn point_pair_parts(text: &str) -> Option<Vec<&str>> {
    let inner = text
        .trim()
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))?;
    let parts = split_top_commas(inner);
    if parts.len() == 2 && parts.iter().all(|part| !part.is_empty()) {
        Some(parts)
    } else {
        None
    }
}

/// The point of a keyword claim, as its two component expressions. A point
/// with any other number of components (three dimensions included) is
/// refused by name rather than read as a pair.
fn parse_point(text: &str) -> Result<[CExpr; 2], StepError> {
    let parts = point_pair_parts(text).ok_or(StepError::UnsupportedCoord)?;
    let first = parse_coord_expr(parts[0])?;
    let second = parse_coord_expr(parts[1])?;
    Ok([first, second])
}

/// Which quantity a keyword names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CoordKind {
    Distance,
    Midpoint,
    Slope,
}

/// A keyword at the very start of a side, with the byte count it consumed.
fn keyword_at_start(text: &str) -> Option<(CoordKind, usize)> {
    let lower = text.to_ascii_lowercase();
    let forms: [(&str, CoordKind); 8] = [
        ("distance between ", CoordKind::Distance),
        ("distance(", CoordKind::Distance),
        ("dist(", CoordKind::Distance),
        ("midpoint of ", CoordKind::Midpoint),
        ("midpoint(", CoordKind::Midpoint),
        ("slope between ", CoordKind::Slope),
        ("slope of ", CoordKind::Slope),
        ("slope(", CoordKind::Slope),
    ];
    for (prefix, kind) in forms {
        if let Some(rest) = lower.strip_prefix(prefix) {
            let boundary_ok = !prefix.ends_with('(')
                || rest
                    .chars()
                    .next()
                    .is_some_and(|c| c == '(' || c == '-' || c.is_ascii_digit());
            if boundary_ok {
                return Some((kind, prefix.len()));
            }
        }
    }
    None
}

/// The two written points of a keyword side, and the quantity it names.
fn keyword_points(text: &str) -> Result<(CoordKind, [[CExpr; 2]; 2]), StepError> {
    let trimmed = text.trim();
    let (kind, prefix_len) = keyword_at_start(trimmed).ok_or(StepError::UnsupportedCoord)?;
    let rest = trimmed[prefix_len..].trim();
    if trimmed[..prefix_len].ends_with('(') {
        let inner = rest.strip_suffix(')').ok_or(StepError::UnsupportedCoord)?;
        let parts = split_top_commas(inner);
        if parts.len() != 2 {
            return Err(StepError::UnsupportedCoord);
        }
        return Ok((kind, [parse_point(parts[0])?, parse_point(parts[1])?]));
    }
    // The phrase forms join the two points with a top-level `and`.
    let bytes = rest.as_bytes();
    let mut depth = 0i32;
    let mut split_at = None;
    let mut at = 0usize;
    while at < bytes.len() {
        match bytes[at] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ if depth == 0 && rest[at..].starts_with(" and ") => {
                split_at = Some(at);
                break;
            }
            _ => {}
        }
        at += rest[at..].chars().next().map_or(1, char::len_utf8);
    }
    let split_at = split_at.ok_or(StepError::UnsupportedCoord)?;
    Ok((
        kind,
        [
            parse_point(rest[..split_at].trim())?,
            parse_point(rest[split_at + 5..].trim())?,
        ],
    ))
}

/// Builds the exact expression a keyword side names, from its two points.
fn keyword_expr(kind: CoordKind, points: &[[CExpr; 2]; 2]) -> CExpr {
    let [px, py] = &points[0];
    let [qx, qy] = &points[1];
    let boxed = |expr: CExpr| Box::new(expr);
    match kind {
        CoordKind::Distance => {
            let dx = CExpr::Sub(boxed(qx.clone()), boxed(px.clone()));
            let dy = CExpr::Sub(boxed(qy.clone()), boxed(py.clone()));
            CExpr::Sqrt(Box::new(CExpr::Add(
                boxed(CExpr::Pow(boxed(dx), 2)),
                boxed(CExpr::Pow(boxed(dy), 2)),
            )))
        }
        CoordKind::Slope => CExpr::Div(
            boxed(CExpr::Sub(boxed(qy.clone()), boxed(py.clone()))),
            boxed(CExpr::Sub(boxed(qx.clone()), boxed(px.clone()))),
        ),
        CoordKind::Midpoint => CExpr::Div(
            boxed(CExpr::Add(boxed(px.clone()), boxed(qx.clone()))),
            boxed(CExpr::Number(Rational::from_int(2))),
        ),
    }
}

/// One side of a coordinate claim: its exact shape, the expressions it was
/// read from, and its trimmed written text for renders.
#[derive(Clone, Debug)]
enum CoordSide {
    /// A rational function of the named (or plain) variables.
    Rat(RatFunc),
    /// A whole square root of a rational function.
    Root(RatFunc),
    /// A constant exact value `a + b*sqrt(d)`.
    Surd(Surd),
    /// A point: two rational-function components.
    Point(RatFunc, RatFunc),
}

#[derive(Clone, Debug)]
struct SideExpr {
    side: CoordSide,
}

/// The two written three-dimensional points of one keyword side.
type SpacePoints = [[CExpr; 3]; 2];

/// Whether a side text is a parenthesised triple `(a, b, c)`.
fn space_point_parts(text: &str) -> Option<Vec<&str>> {
    let inner = text
        .trim()
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))?;
    let parts = split_top_commas(inner);
    if parts.len() == 3 && parts.iter().all(|part| !part.is_empty()) {
        Some(parts)
    } else {
        None
    }
}

/// The two written three-dimensional points of a keyword side, when both
/// points have exactly three components. `None` leaves the side to the
/// ordinary pair reader (which refuses or judges it).
fn keyword_points_3(text: &str) -> Option<Result<(CoordKind, SpacePoints), StepError>> {
    let trimmed = text.trim();
    let (kind, prefix_len) = keyword_at_start(trimmed)?;
    let rest = trimmed[prefix_len..].trim();
    let (first, second): (&str, &str);
    if trimmed[..prefix_len].ends_with('(') {
        let inner = rest.strip_suffix(')')?;
        let parts = split_top_commas(inner);
        if parts.len() != 2 {
            return None;
        }
        (first, second) = (parts[0], parts[1]);
    } else {
        let bytes = rest.as_bytes();
        let mut depth = 0i32;
        let mut split_at = None;
        let mut at = 0usize;
        while at < bytes.len() {
            match bytes[at] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                _ if depth == 0 && rest[at..].starts_with(" and ") => {
                    split_at = Some(at);
                    break;
                }
                _ => {}
            }
            at += rest[at..].chars().next().map_or(1, char::len_utf8);
        }
        let split_at = split_at?;
        (first, second) = (rest[..split_at].trim(), rest[split_at + 5..].trim());
    }
    let parse = |part: &str| -> Result<[CExpr; 3], StepError> {
        let parts = space_point_parts(part).ok_or(StepError::UnsupportedCoord)?;
        Ok([
            parse_coord_expr(parts[0])?,
            parse_coord_expr(parts[1])?,
            parse_coord_expr(parts[2])?,
        ])
    };
    let a = space_point_parts(first);
    let b = space_point_parts(second);
    match (a, b) {
        (Some(_), Some(_)) => Some((|| {
            Ok((kind, [parse(first)?, parse(second)?]))
        })()),
        // One point has three components and the other does not: still a
        // three-dimensional claim, refused by name.
        (Some(_), None) | (None, Some(_)) => Some(Err(StepError::UnsupportedCoord)),
        (None, None) => None,
    }
}

/// The exact side a three-dimensional keyword names. Only a distance with
/// constant rational coordinates is supported; the rest stays grey.
fn space_distance_side(
    kind: CoordKind,
    points: &SpacePoints,
) -> Result<SideExpr, StepError> {
    if kind != CoordKind::Distance {
        return Err(StepError::UnsupportedCoord);
    }
    let mut values = [[Rational::ZERO; 3]; 2];
    for (p, point) in points.iter().enumerate() {
        for (k, expr) in point.iter().enumerate() {
            if expr.has_var() {
                return Err(StepError::UnsupportedCoord);
            }
            values[p][k] = rational_of(expr).ok_or(StepError::UnsupportedCoord)?;
        }
    }
    let mut sum = Rational::ZERO;
    for k in 0..3 {
        let diff = values[1][k].minus(values[0][k]).ok_or(StepError::Overflow)?;
        sum = sum
            .plus(diff.times(diff).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
    }
    Ok(SideExpr {
        side: CoordSide::Root(RatFunc::constant(sum)?),
    })
}

/// Reads one side of a claim: a point pair, a keyword quantity, or one
/// expression (a whole square root, a constant surd, or a rational
/// function). A square root anywhere inside a larger expression is
/// refused rather than guessed at.
fn parse_side(text: &str) -> Result<SideExpr, StepError> {
    let trimmed = text.trim();
    if let Some(parts) = point_pair_parts(trimmed) {
        let first = parse_coord_expr(parts[0])?;
        let second = parse_coord_expr(parts[1])?;
        let side = CoordSide::Point(ratfunc_of(&first)?, ratfunc_of(&second)?);
        return Ok(SideExpr { side });
    }
    if keyword_at_start(trimmed).is_some() {
        if let Some(three) = keyword_points_3(trimmed) {
            let (kind, points) = three?;
            return space_distance_side(kind, &points);
        }
        let (kind, points) = keyword_points(trimmed)?;
        if kind == CoordKind::Midpoint {
            let half = |a: &CExpr, b: &CExpr| {
                CExpr::Div(
                    Box::new(CExpr::Add(Box::new(a.clone()), Box::new(b.clone()))),
                    Box::new(CExpr::Number(Rational::from_int(2))),
                )
            };
            let first = half(&points[0][0], &points[1][0]);
            let second = half(&points[0][1], &points[1][1]);
            let side = CoordSide::Point(ratfunc_of(&first)?, ratfunc_of(&second)?);
            return Ok(SideExpr { side });
        }
        let expr = keyword_expr(kind, &points);
        let side = side_of_expr(&expr)?;
        return Ok(SideExpr { side });
    }
    let expr = parse_coord_expr(trimmed)?;
    let side = side_of_expr(&expr)?;
    Ok(SideExpr { side })
}

fn side_of_expr(expr: &CExpr) -> Result<CoordSide, StepError> {
    if let CExpr::Sqrt(inner) = expr {
        return Ok(CoordSide::Root(ratfunc_of(inner)?));
    }
    if !expr.has_var() {
        if let Some(surd) = surd_of(expr) {
            return Ok(CoordSide::Surd(surd));
        }
        return Err(StepError::UnsupportedCoord);
    }
    Ok(CoordSide::Rat(ratfunc_of(expr)?))
}

fn wrong_coord(evidence: CoordEvidence) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::Coord(evidence),
    }
}

fn union_vars(lists: &[Vec<usize>]) -> Vec<usize> {
    let mut vars: Vec<usize> = Vec::new();
    for list in lists {
        for var in list {
            if !vars.contains(var) {
                vars.push(*var);
            }
        }
    }
    vars.sort_unstable();
    vars
}

/// The full assignment behind a rendered witness.
fn assignment_of(at: &[(String, Rational)]) -> [Rational; 6] {
    let mut full = [Rational::ZERO; 6];
    for (name, value) in at {
        if let Some(var) = VAR_NAMES.iter().position(|candidate| candidate == name) {
            full[var] = *value;
        }
    }
    full
}

/// Compares two rational functions as an identity: green only when the
/// cross-multiplied numerators agree and the denominators vanish at the
/// same points. A difference is red only at an exact assignment.
fn compare_ratfuncs(left: &RatFunc, right: &RatFunc) -> Result<MethodCheck, StepError> {
    let cross = left.num.mul(&right.den)?.sub(&right.num.mul(&left.den)?)?;
    let vars = union_vars(&[left.variables(), right.variables()]);
    if cross.is_zero() {
        let same_den = polys_proportional(&left.den, &right.den)
            || (2..=4u32).any(|k| {
                left.den
                    .pow(k)
                    .is_ok_and(|p| polys_proportional(&p, &right.den))
                    || right
                        .den
                        .pow(k)
                        .is_ok_and(|p| polys_proportional(&left.den, &p))
            });
        if same_den {
            return Ok(MethodCheck::Right);
        }
        if let Some(at) = find_witness(&vars, |v| {
            left.evaluate(v).is_some() != right.evaluate(v).is_some()
        }) {
            return Ok(wrong_coord(CoordEvidence::Domain { at }));
        }
        return Err(StepError::UnsupportedCoord);
    }
    if let Some(at) = find_witness(
        &vars,
        |v| matches!((left.evaluate(v), right.evaluate(v)), (Some(a), Some(b)) if a != b),
    ) {
        let full = assignment_of(&at);
        let actual = left.evaluate(&full).map_or_else(String::new, rational_text);
        let claimed = right
            .evaluate(&full)
            .map_or_else(String::new, rational_text);
        return Ok(wrong_coord(CoordEvidence::Formula {
            at,
            actual,
            claimed,
        }));
    }
    if let Some(at) = find_witness(&vars, |v| {
        left.evaluate(v).is_some() != right.evaluate(v).is_some()
    }) {
        return Ok(wrong_coord(CoordEvidence::Domain { at }));
    }
    Err(StepError::UnsupportedCoord)
}

/// Whether a radicand is defined (denominator nonzero, value nonnegative)
/// at one assignment, returning its exact value when it is.
fn root_value(radicand: &RatFunc, at: &[Rational; 6]) -> Option<Rational> {
    radicand.evaluate(at).filter(|value| value.numer() >= 0)
}

/// Compares two whole-square-root sides as an identity.
fn compare_roots(left: &RatFunc, right: &RatFunc) -> Result<MethodCheck, StepError> {
    if ratfuncs_equivalent(left, right)? {
        return Ok(MethodCheck::Right);
    }
    let vars = union_vars(&[left.variables(), right.variables()]);
    if let Some(at) = find_witness(
        &vars,
        |v| matches!((root_value(left, v), root_value(right, v)), (Some(a), Some(b)) if a != b),
    ) {
        let full = assignment_of(&at);
        let actual = root_value(left, &full).map_or_else(String::new, render_root);
        let claimed = root_value(right, &full).map_or_else(String::new, render_root);
        return Ok(wrong_coord(CoordEvidence::Formula {
            at,
            actual,
            claimed,
        }));
    }
    if let Some(at) = find_witness(&vars, |v| {
        root_value(left, v).is_some() != root_value(right, v).is_some()
    }) {
        return Ok(wrong_coord(CoordEvidence::Domain { at }));
    }
    Err(StepError::UnsupportedCoord)
}

/// Compares a whole-square-root side with a rational-function side:
/// `root_is_left` says which side of the claim the root was written on, so
/// the evidence keeps the written order.
fn compare_root_rat(
    root: &RatFunc,
    rat: &RatFunc,
    root_is_left: bool,
) -> Result<MethodCheck, StepError> {
    if let Some(value) = rat.as_constant() {
        if value.numer() >= 0 && ratfuncs_equivalent(&rat.square()?, root)? {
            return Ok(MethodCheck::Right);
        }
    }
    let vars = union_vars(&[root.variables(), rat.variables()]);
    let ordered = |root_text: String, rat_text: String, at: Vec<(String, Rational)>| {
        let (actual, claimed) = if root_is_left {
            (root_text, rat_text)
        } else {
            (rat_text, root_text)
        };
        wrong_coord(CoordEvidence::Formula {
            at,
            actual,
            claimed,
        })
    };
    if let Some(at) = find_witness(&vars, |v| {
        let (Some(r), Some(s)) = (root_value(root, v), rat.evaluate(v)) else {
            return false;
        };
        s.numer() < 0 || s.times(s).is_some_and(|square| square != r)
    }) {
        let full = assignment_of(&at);
        let root_text = root_value(root, &full).map_or_else(String::new, render_root);
        let rat_text = rat.evaluate(&full).map_or_else(String::new, rational_text);
        return Ok(ordered(root_text, rat_text, at));
    }
    if let Some(at) = find_witness(&vars, |v| {
        root_value(root, v).is_some() != rat.evaluate(v).is_some()
    }) {
        return Ok(wrong_coord(CoordEvidence::Domain { at }));
    }
    Err(StepError::UnsupportedCoord)
}

/// Compares a whole-square-root side with one constant exact value.
fn compare_root_surd(
    root: &RatFunc,
    surd: Surd,
    root_is_left: bool,
) -> Result<MethodCheck, StepError> {
    if let Some(value) = surd.rational() {
        return compare_root_rat(root, &RatFunc::constant(value)?, root_is_left);
    }
    let vars = root.variables();
    if let Some(at) = find_witness(&vars, |v| {
        root_value(root, v)
            .and_then(Surd::sqrt)
            .is_some_and(|value| value != surd)
    }) {
        let full = assignment_of(&at);
        let root_text = root_value(root, &full).map_or_else(String::new, render_root);
        let (actual, claimed) = if root_is_left {
            (root_text, surd.written())
        } else {
            (surd.written(), root_text)
        };
        return Ok(wrong_coord(CoordEvidence::Formula {
            at,
            actual,
            claimed,
        }));
    }
    if let Some(at) = find_witness(&vars, |v| root_value(root, v).is_none()) {
        return Ok(wrong_coord(CoordEvidence::Domain { at }));
    }
    Err(StepError::UnsupportedCoord)
}

/// Compares a rational-function side with one constant exact value.
fn compare_rat_surd(
    rat: &RatFunc,
    surd: Surd,
    rat_is_left: bool,
) -> Result<MethodCheck, StepError> {
    if let Some(value) = surd.rational() {
        let constant = RatFunc::constant(value)?;
        return if rat_is_left {
            compare_ratfuncs(rat, &constant)
        } else {
            compare_ratfuncs(&constant, rat)
        };
    }
    let vars = rat.variables();
    if let Some(at) = find_witness(&vars, |v| rat.evaluate(v).is_some()) {
        let full = assignment_of(&at);
        let rat_text = rat.evaluate(&full).map_or_else(String::new, rational_text);
        let (actual, claimed) = if rat_is_left {
            (rat_text, surd.written())
        } else {
            (surd.written(), rat_text)
        };
        return Ok(wrong_coord(CoordEvidence::Formula {
            at,
            actual,
            claimed,
        }));
    }
    Err(StepError::UnsupportedCoord)
}

/// Renders one exact point from two rational components.
fn render_point(x: Rational, y: Rational) -> String {
    format!("({}, {})", rational_text(x), rational_text(y))
}

/// The exact point a side names, when both components are constant.
fn point_constant(side: &CoordSide) -> Option<(Rational, Rational)> {
    match side {
        CoordSide::Point(x, y) => Some((x.as_constant()?, y.as_constant()?)),
        _ => None,
    }
}

/// The exact scalar text a side names, when it is one constant value.
fn scalar_constant_text(side: &SideExpr) -> Option<String> {
    match &side.side {
        CoordSide::Surd(surd) => Some(surd.written()),
        CoordSide::Rat(rat) => rat.as_constant().map(rational_text),
        CoordSide::Root(radicand) => {
            let value = radicand.as_constant()?;
            if value.numer() < 0 {
                None
            } else {
                Some(render_root(value))
            }
        }
        CoordSide::Point(_, _) => None,
    }
}

/// Judges two read sides against each other: a claim `left = right`, or
/// two consecutive bare formula lines.
fn judge_sides(left: &SideExpr, right: &SideExpr) -> Result<MethodCheck, StepError> {
    let either_point =
        matches!(left.side, CoordSide::Point(..)) || matches!(right.side, CoordSide::Point(..));
    if !either_point {
        if let (Some(actual), Some(claimed)) =
            (constant_value(&left.side), constant_value(&right.side))
        {
            return Ok(if actual == claimed {
                MethodCheck::Right
            } else {
                wrong_coord(CoordEvidence::Value {
                    actual: actual.written(),
                    claimed: claimed.written(),
                })
            });
        }
    }
    match (&left.side, &right.side) {
        (CoordSide::Point(a1, a2), CoordSide::Point(b1, b2)) => {
            if let (Some(a), Some(b)) = (point_constant(&left.side), point_constant(&right.side)) {
                return Ok(if a == b {
                    MethodCheck::Right
                } else {
                    wrong_coord(CoordEvidence::Point {
                        actual: render_point(a.0, a.1),
                        claimed: render_point(b.0, b.1),
                    })
                });
            }
            for (a, b) in [(a1, b1), (a2, b2)] {
                match compare_ratfuncs(a, b)? {
                    MethodCheck::Right => {}
                    wrong => return Ok(wrong),
                }
            }
            Ok(MethodCheck::Right)
        }
        (CoordSide::Point(..), _) | (_, CoordSide::Point(..)) => {
            let left_point = point_constant(&left.side);
            let right_point = point_constant(&right.side);
            let left_text = match left_point {
                Some(point) => Some(render_point(point.0, point.1)),
                None => scalar_constant_text(left),
            };
            let right_text = match right_point {
                Some(point) => Some(render_point(point.0, point.1)),
                None => scalar_constant_text(right),
            };
            match (left_text, right_text) {
                (Some(actual), Some(claimed)) => {
                    Ok(wrong_coord(CoordEvidence::Point { actual, claimed }))
                }
                _ => Err(StepError::UnsupportedCoord),
            }
        }
        (CoordSide::Surd(a), CoordSide::Surd(b)) => Ok(if a == b {
            MethodCheck::Right
        } else {
            wrong_coord(CoordEvidence::Value {
                actual: a.written(),
                claimed: b.written(),
            })
        }),
        (CoordSide::Rat(a), CoordSide::Rat(b)) => compare_ratfuncs(a, b),
        (CoordSide::Root(a), CoordSide::Root(b)) => compare_roots(a, b),
        (CoordSide::Root(a), CoordSide::Rat(b)) => compare_root_rat(a, b, true),
        (CoordSide::Rat(a), CoordSide::Root(b)) => compare_root_rat(b, a, false),
        (CoordSide::Root(a), CoordSide::Surd(b)) => compare_root_surd(a, *b, true),
        (CoordSide::Surd(a), CoordSide::Root(b)) => compare_root_surd(b, *a, false),
        (CoordSide::Rat(a), CoordSide::Surd(b)) => compare_rat_surd(a, *b, true),
        (CoordSide::Surd(a), CoordSide::Rat(b)) => compare_rat_surd(b, *a, false),
    }
}

/// Whether an expression is one squared difference `(a - b)^2`.
fn is_squared_difference(expr: &CExpr) -> bool {
    matches!(
        expr,
        CExpr::Pow(inner, 2) if matches!(inner.as_ref(), CExpr::Sub(_, _))
    )
}

/// Whether an expression is the distance radicand shape: a sum of two
/// squared differences, in either order.
fn is_distance_radicand(expr: &CExpr) -> bool {
    matches!(
        expr,
        CExpr::Add(a, b) if is_squared_difference(a) && is_squared_difference(b)
    )
}

/// Whether an expression is written as a distance: a square root over
/// that radicand shape.
fn is_distance_shaped(expr: &CExpr) -> bool {
    matches!(expr, CExpr::Sqrt(inner) if is_distance_radicand(inner))
}

/// Whether an expression is written as a slope: a quotient of two
/// differences `(a - b) / (c - d)`.
fn is_slope_shaped(expr: &CExpr) -> bool {
    matches!(
        expr,
        CExpr::Div(num, den)
            if matches!(num.as_ref(), CExpr::Sub(_, _))
                && matches!(den.as_ref(), CExpr::Sub(_, _))
    )
}

/// Whether an expression computes one midpoint component `(a + b) / 2`.
fn is_midpoint_component(expr: &CExpr) -> bool {
    matches!(
        expr,
        CExpr::Div(sum, two)
            if matches!(sum.as_ref(), CExpr::Add(_, _))
                && **two == CExpr::Number(Rational::from_int(2))
    )
}

/// Whether a written point computes a midpoint in both components.
fn is_midpoint_point(exprs: &[CExpr]) -> bool {
    exprs.len() == 2 && exprs.iter().all(is_midpoint_component)
}

/// Whether the text names a named coordinate (`x1`, `x_2`, `x₁`, and
/// friends) as a whole token, never inside a longer name.
fn has_named_coord(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    for (at, c) in chars.iter().enumerate() {
        if *c != 'x' && *c != 'y' {
            continue;
        }
        if at > 0 && chars[at - 1].is_ascii_alphabetic() {
            continue;
        }
        let named = match chars.get(at + 1) {
            Some('1') | Some('2') => match chars.get(at + 2) {
                None => true,
                Some(next) => !next.is_ascii_alphanumeric() && *next != '_',
            },
            Some('₁') | Some('₂') => match chars.get(at + 2) {
                None => true,
                Some(next) => !next.is_ascii_alphanumeric() && *next != '_',
            },
            Some('_') => {
                let digit = matches!(chars.get(at + 2), Some('1') | Some('2'));
                let braced = chars.get(at + 2) == Some(&'{')
                    && matches!(chars.get(at + 3), Some('1') | Some('2'))
                    && chars.get(at + 4) == Some(&'}');
                digit || braced
            }
            _ => false,
        };
        if named {
            return true;
        }
    }
    false
}

/// Splits one claim at its top-level `=` or its top-level word `is`,
/// for the keyword forms written as sentences.
fn split_claim_separator(text: &str) -> Option<(&str, &str)> {
    if let Some(pair) = split_exact_equality(text) {
        return Some(pair);
    }
    let mut depth = 0i32;
    let mut at = 0usize;
    let bytes = text.as_bytes();
    while at < bytes.len() {
        let c = bytes[at] as char;
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ if depth == 0 && text[at..].starts_with(" is ") => {
                let left = text[..at].trim();
                let right = text[at + 4..].trim();
                if left.is_empty() || right.is_empty() {
                    return None;
                }
                return Some((left, right));
            }
            _ => {}
        }
        at += text[at..].chars().next().map_or(1, char::len_utf8);
    }
    None
}

/// A read value claim: two judged sides, or a slope claimed undefined.
enum CoordValueClaim {
    Sides(SideExpr, SideExpr),
    SlopeUndefined([[CExpr; 2]; 2]),
    SlopeVertical { claimed: String },
}

fn parse_both_sides(left: &str, right: &str) -> Result<CoordValueClaim, StepError> {
    Ok(CoordValueClaim::Sides(
        parse_side(left)?,
        parse_side(right)?,
    ))
}

/// Whether one side text is written as a formula this lane names: a
/// distance root, a slope quotient, or a midpoint point. Keyword sides
/// count by their keyword alone.
fn side_is_formula(text: &str) -> bool {
    let trimmed = text.trim();
    if keyword_at_start(trimmed).is_some() {
        return true;
    }
    if let Some(parts) = point_pair_parts(trimmed) {
        let Ok(first) = parse_coord_expr(parts[0]) else {
            return false;
        };
        let Ok(second) = parse_coord_expr(parts[1]) else {
            return false;
        };
        return is_midpoint_point(&[first, second]);
    }
    let Ok(expr) = parse_coord_expr(trimmed) else {
        return false;
    };
    is_distance_shaped(&expr) || is_slope_shaped(&expr)
}

/// Reads a self-contained coordinate claim, when the line is written in
/// one of this lane's shapes. `Some(Err(..))` means the lane claims the
/// line and stays grey on it by name; `None` means it is not this lane's.
fn parse_value_claim(text: &str) -> Option<Result<CoordValueClaim, StepError>> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    // Keyword forms: `distance(P, Q) = 5`, `midpoint of P and Q is (3, 4)`,
    // or reversed `(3, 4) = midpoint((1, 2), (5, 6))`.
    let keyword_split = if let Some((kind, _)) = keyword_at_start(trimmed) {
        split_claim_separator(trimmed).map(|(left, right)| (kind, left, right))
    } else if let Some((left, right)) = split_exact_equality(trimmed) {
        keyword_at_start(right.trim()).map(|(kind, _)| (kind, left, right))
    } else {
        None
    };
    if let Some((kind, left, right)) = keyword_split {
        if kind == CoordKind::Slope {
            for (side, other) in [(left, right), (right, left)] {
                if other.trim().eq_ignore_ascii_case("undefined") {
                    return Some(
                        keyword_points(side)
                            .map(|(_, points)| CoordValueClaim::SlopeUndefined(points)),
                    );
                }
            }
            // A finite slope claimed for two concrete points sharing an
            // `x` is wrong by the word `undefined`, with no slope to name.
            // Every coordinate of both points must be defined, and the
            // claimed side must actually parse as a finite concrete value:
            // reflexive or undefined expressions such as `slope((1,2),(1,5))`
            // or `(5-2)/(1-1)` stay grey, never red.
            for (side, other) in [(left, right), (right, left)] {
                let Ok((CoordKind::Slope, points)) = keyword_points(side) else {
                    continue;
                };
                let (x1, y1) = (rational_of(&points[0][0]), rational_of(&points[0][1]));
                let (x2, y2) = (rational_of(&points[1][0]), rational_of(&points[1][1]));
                if let (Some(x1), Some(_), Some(x2), Some(_)) = (x1, y1, x2, y2) {
                    if x1 == x2 {
                        let claimed = parse_coord_expr(other).ok().and_then(|expr| {
                            rational_of(&expr)
                                .map(rational_text)
                                .or_else(|| surd_of(&expr).map(|s| s.written()))
                        });
                        return Some(match claimed {
                            Some(claimed) => Ok(CoordValueClaim::SlopeVertical { claimed }),
                            None => Err(StepError::UnsupportedCoord),
                        });
                    }
                }
            }
        }
        return Some(parse_both_sides(left, right));
    }
    let (left, right) = split_exact_equality(trimmed)?;
    // Point against point: a midpoint computation, or two concrete points.
    if point_pair_parts(left).is_some() && point_pair_parts(right).is_some() {
        let shaped = side_is_formula(left) || side_is_formula(right);
        let concrete =
            !left.contains(['x', 'y', 'X', 'Y']) && !right.contains(['x', 'y', 'X', 'Y']);
        if shaped || concrete {
            return Some(parse_both_sides(left, right));
        }
        return None;
    }
    // Named-coordinate formulas: one side must be written as a distance,
    // a slope, a midpoint or a keyword quantity. A general equation in
    // the named coordinates belongs to no lane here and stays unclaimed.
    if has_named_coord(trimmed) && (side_is_formula(left) || side_is_formula(right)) {
        return Some(parse_both_sides(left, right));
    }
    // A distance root written against anything else, with named
    // coordinates, is still claimed, so a malformed claimed side stays
    // grey in this lane. Concrete numeric roots keep their existing lanes.
    if !has_named_coord(trimmed) {
        return None;
    }
    let root_side = |side: &str| {
        let side = side.trim();
        side.starts_with("sqrt(") || side.starts_with('√')
    };
    match (root_side(left), root_side(right)) {
        (true, _) | (_, true) => Some(parse_both_sides(left, right)),
        (false, false) => None,
    }
}

/// Judges a vertical-slope claim: `slope(P, Q) = undefined` is right only
/// when the two points really share an `x`, and a finite claimed slope
/// there is red with the word the claim needed. With named points the
/// claim is right when the `x` difference is identically zero; otherwise
/// it stays grey rather than naming a slope for letters.
fn judge_slope_undefined(points: &[[CExpr; 2]; 2]) -> Result<MethodCheck, StepError> {
    let all_concrete = points.iter().flatten().all(|expr| !expr.has_var());
    let values: Vec<Option<Rational>> = points
        .iter()
        .flatten()
        .map(|expr| {
            if all_concrete {
                rational_of(expr)
            } else {
                None
            }
        })
        .collect();
    if all_concrete {
        let [Some(x1), Some(_), Some(x2), Some(y2)] = values[..] else {
            return Err(StepError::UnsupportedCoord);
        };
        let [_, Some(y1), _, _] = values[..] else {
            return Err(StepError::UnsupportedCoord);
        };
        if x1 == x2 {
            return Ok(MethodCheck::Right);
        }
        let slope = y2
            .minus(y1)
            .and_then(|num| num.over(x2.minus(x1)?))
            .ok_or(StepError::Overflow)?;
        return Ok(wrong_coord(CoordEvidence::UndefinedSlope {
            actual: rational_text(slope),
            claimed: "undefined".to_string(),
        }));
    }
    // Every coordinate must be a valid rational expression (e.g. `1/0` or
    // `sqrt(-1)` in a `y`-coordinate invalidates the point).
    for point in points {
        ratfunc_of(&point[0])?;
        ratfunc_of(&point[1])?;
    }
    let dx = ratfunc_of(&CExpr::Sub(
        Box::new(points[1][0].clone()),
        Box::new(points[0][0].clone()),
    ))?;
    if dx.num.is_zero() {
        Ok(MethodCheck::Right)
    } else {
        Err(StepError::UnsupportedCoord)
    }
}

/// Judges one self-contained coordinate claim on its own line.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    match parse_value_claim(input).ok_or(StepError::UnsupportedCoord)? {
        Ok(CoordValueClaim::Sides(left, right)) => judge_sides(&left, &right),
        Ok(CoordValueClaim::SlopeUndefined(points)) => judge_slope_undefined(&points),
        Ok(CoordValueClaim::SlopeVertical { claimed }) => {
            Ok(wrong_coord(CoordEvidence::UndefinedSlope {
                actual: "undefined".to_string(),
                claimed,
            }))
        }
        Err(error) => Err(error),
    }
}

/// Whether this lane claims the line as a self-contained value claim:
/// a distance, midpoint or slope claim, with concrete or named points.
pub fn is_value_claim(input: &str) -> bool {
    parse_value_claim(input).is_some()
}

/// Whether a whole side is one constant exact value (a rational, or a
/// square root of a nonnegative rational), and what it is.
fn constant_value(side: &CoordSide) -> Option<Surd> {
    match side {
        CoordSide::Surd(surd) => Some(*surd),
        CoordSide::Rat(rat) => rat.as_constant().map(Surd::of_rational),
        CoordSide::Root(radicand) => {
            let value = radicand.as_constant()?;
            if value.numer() < 0 {
                None
            } else {
                Surd::sqrt(value)
            }
        }
        CoordSide::Point(_, _) => None,
    }
}

/// Exponent vector of one monomial, for circle coefficients. Exponents
/// add, so `monomial(VAR_X, 2, VAR_X, 0)` is the `x^2` term.
fn monomial(var_a: usize, a: u32, var_b: usize, b: u32) -> [u32; 6] {
    let mut exps = [0; 6];
    exps[var_a] += a;
    exps[var_b] += b;
    exps
}

/// A read circle equation `left = right` as the polynomial `left - right`
/// in `x` and `y`, when it is one: a circle when the `x^2` and `y^2`
/// coefficients agree and are nonzero with no `xy` term, and a conic of
/// another kind when a genuine two-variable quadratic term is present.
/// Anything else is not this lane's line at all.
fn circle_parse(text: &str) -> Option<Result<CoordPoly, StepError>> {
    let (left, right) = split_exact_equality(text)?;
    let left_expr = parse_coord_expr(left).ok()?;
    let right_expr = parse_coord_expr(right).ok()?;
    if left_expr.has_named() || right_expr.has_named() {
        return None;
    }
    let diff = match (poly_of(&left_expr), poly_of(&right_expr)) {
        (Ok(left), Ok(right)) => match left.sub(&right) {
            Ok(diff) => diff,
            Err(error) => return Some(Err(error)),
        },
        _ => return None,
    };
    let xx = diff.coeff(monomial(VAR_X, 2, VAR_X, 0));
    let yy = diff.coeff(monomial(VAR_Y, 2, VAR_Y, 0));
    let xy = diff.coeff(monomial(VAR_X, 1, VAR_Y, 1));
    if xx == yy && !xx.is_zero() && xy.is_zero() {
        Some(Ok(diff))
    } else if (!xx.is_zero() && !yy.is_zero()) || !xy.is_zero() {
        Some(Err(StepError::UnsupportedCoord))
    } else {
        None
    }
}

/// Whether a polynomial is a circle equation, with its centre and the
/// numerator of its squared radius read back exactly.
fn circle_parts(poly: &CoordPoly) -> Option<(Rational, Rational, Rational)> {
    let a = poly.coeff(monomial(VAR_X, 2, VAR_X, 0));
    let yy = poly.coeff(monomial(VAR_Y, 2, VAR_Y, 0));
    let xy = poly.coeff(monomial(VAR_X, 1, VAR_Y, 1));
    if a.is_zero() || a != yy || !xy.is_zero() {
        return None;
    }
    let d = poly.coeff(monomial(VAR_X, 1, VAR_X, 0));
    let e = poly.coeff(monomial(VAR_Y, 1, VAR_Y, 0));
    let f = poly.coeff([0; 6]);
    let centre_x = d.negated()?.over(a.times(Rational::from_int(2))?)?;
    let centre_y = e.negated()?.over(a.times(Rational::from_int(2))?)?;
    // (x + d/2a)^2 + (y + e/2a)^2 = (d^2 + e^2 - 4af) / 4a^2.
    let radius_sq_num = d
        .times(d)?
        .plus(e.times(e)?)?
        .minus(a.times(f)?.times(Rational::from_int(4))?)?;
    Some((centre_x, centre_y, radius_sq_num))
}

/// Evaluates one circle polynomial at an exact surd point.
fn evaluate_surd(poly: &CoordPoly, x: &Surd, y: &Surd) -> Option<Surd> {
    let mut total = Surd::of_rational(Rational::ZERO);
    for (exps, value) in &poly.terms {
        let mut surd_term = Surd::of_rational(*value);
        surd_term = surd_term.mul(x.pow(i32::try_from(exps[VAR_X]).ok()?)?)?;
        surd_term = surd_term.mul(y.pow(i32::try_from(exps[VAR_Y]).ok()?)?)?;
        total = total.add(surd_term)?;
    }
    Some(total)
}

/// Compares two circle equations as conics: the same conic, up to a
/// nonzero rational multiple of the whole equation, is right. A wrong
/// centre or radius is red at an exact point on one circle and not the
/// other. An equation with no real points at all stays grey unless it is
/// a multiple of the other, because no such point exists to show.
fn compare_circles(premise: &CoordPoly, claimed: &CoordPoly) -> Result<MethodCheck, StepError> {
    if polys_proportional(premise, claimed) {
        return Ok(MethodCheck::Right);
    }
    let Some((px, py, p_radius)) = circle_parts(premise) else {
        return Err(StepError::UnsupportedCoord);
    };
    let Some((qx, qy, q_radius)) = circle_parts(claimed) else {
        return Err(StepError::UnsupportedCoord);
    };
    if p_radius.numer() < 0 || q_radius.numer() < 0 {
        return Err(StepError::UnsupportedCoord);
    }
    let a_double = |poly: &CoordPoly| poly.coeff(monomial(VAR_X, 2, VAR_X, 0));
    let radius_sq = |poly: &CoordPoly, num: Rational| -> Option<Rational> {
        let a = a_double(poly);
        num.over(a.times(a)?.times(Rational::from_int(4))?)
    };
    let mut candidates: Vec<(Surd, Surd)> = Vec::new();
    for (centre_x, centre_y, radius_num, poly) in
        [(px, py, p_radius, premise), (qx, qy, q_radius, claimed)]
    {
        let Some(radius_sq) = radius_sq(poly, radius_num) else {
            continue;
        };
        let Some(radius) = Surd::sqrt(radius_sq) else {
            continue;
        };
        let cx = Surd::of_rational(centre_x);
        let cy = Surd::of_rational(centre_y);
        let points = [
            cx.add(radius).zip(Some(cy)),
            cx.sub(radius).zip(Some(cy)),
            Some(cx).zip(cy.add(radius)),
            Some(cx).zip(cy.sub(radius)),
        ];
        for point in points.into_iter().flatten() {
            candidates.push(point);
        }
    }
    for (x, y) in &candidates {
        let (Some(premise_value), Some(claimed_value)) =
            (evaluate_surd(premise, x, y), evaluate_surd(claimed, x, y))
        else {
            continue;
        };
        if premise_value.is_zero() != claimed_value.is_zero() {
            return Ok(wrong_coord(CoordEvidence::Circle {
                at: format!("({}, {})", x.written(), y.written()),
                premise: premise_value.written(),
                claimed: claimed_value.written(),
            }));
        }
    }
    // A small exact rational grid as a second witness source.
    for xi in -6i128..=6 {
        for yi in -6i128..=6 {
            let mut at = [Rational::ZERO; 6];
            at[VAR_X] = Rational::from_int(xi);
            at[VAR_Y] = Rational::from_int(yi);
            let (Ok(premise_value), Ok(claimed_value)) =
                (premise.evaluate(&at), claimed.evaluate(&at))
            else {
                continue;
            };
            if premise_value.is_zero() != claimed_value.is_zero() {
                return Ok(wrong_coord(CoordEvidence::Circle {
                    at: render_point(at[VAR_X], at[VAR_Y]),
                    premise: rational_text(premise_value),
                    claimed: rational_text(claimed_value),
                }));
            }
        }
    }
    Err(StepError::UnsupportedCoord)
}

/// Whether a line with no relation is a bare coordinate formula this lane
/// compares with the line above it: the named distance root, the named
/// slope quotient, a named midpoint point, or a keyword quantity.
pub fn is_bare_formula(input: &str) -> bool {
    let trimmed = input.trim();
    if trimmed.is_empty() || split_claim_separator(trimmed).is_some() {
        return false;
    }
    if keyword_at_start(trimmed).is_some() {
        return parse_side(trimmed).is_ok();
    }
    if let Some(parts) = point_pair_parts(trimmed) {
        let (Ok(first), Ok(second)) = (parse_coord_expr(parts[0]), parse_coord_expr(parts[1]))
        else {
            return false;
        };
        return has_named_coord(trimmed) && is_midpoint_point(&[first, second]);
    }
    let Ok(expr) = parse_coord_expr(trimmed) else {
        return false;
    };
    // A bare root over the named coordinates is a distance formula line,
    // written rightly or wrongly; the pair comparison decides which.
    expr.has_named() && (matches!(expr, CExpr::Sqrt(_)) || is_slope_shaped(&expr))
}

/// Whether this lane claims the line at all: a value claim, a circle
/// equation, or a non-circle conic (which then stays grey by name).
pub fn is_claim(input: &str) -> bool {
    parse_value_claim(input).is_some() || circle_parse(input).is_some()
}

/// How one line reads to this lane, for derivation steps.
enum LineForm {
    /// A self-contained value claim, judged on its own line.
    Value,
    /// A circle equation, as its left-minus-right polynomial.
    Circle(CoordPoly),
    /// A conic that is not a circle: claimed, and grey.
    Conic,
    /// A bare formula, judged against the bare formula above it.
    Bare(SideExpr),
    /// A line in one of this lane's shapes that would not read exactly.
    ClaimedBad,
    /// Not this lane's line.
    NotCoord,
}

fn classify_line(text: &str) -> LineForm {
    if let Some(result) = parse_value_claim(text) {
        return if result.is_ok() {
            LineForm::Value
        } else {
            LineForm::ClaimedBad
        };
    }
    if let Some(result) = circle_parse(text) {
        return match result {
            Ok(poly) => LineForm::Circle(poly),
            Err(_) => LineForm::Conic,
        };
    }
    if is_bare_formula(text) {
        return match parse_side(text) {
            Ok(side) => LineForm::Bare(side),
            Err(_) => LineForm::ClaimedBad,
        };
    }
    LineForm::NotCoord
}

/// Judges one derivation step between two lines when either line is this
/// lane's. A value claim states its whole result and is judged alone; a
/// circle equation is compared as a conic with the circle above it; a
/// bare formula is compared as an identity with the formula above it.
/// Anything else mixed with this lane's forms stays grey.
pub fn step_pair(previous: &str, current: &str) -> Result<MethodCheck, StepError> {
    let previous_form = classify_line(previous);
    let current_form = classify_line(current);
    match current_form {
        LineForm::Value => claim(current),
        LineForm::Circle(poly) => match previous_form {
            LineForm::Circle(previous_poly) => compare_circles(&previous_poly, &poly),
            _ => Err(StepError::MixedForms),
        },
        LineForm::Bare(side) => match previous_form {
            LineForm::Bare(previous_side) => judge_sides(&previous_side, &side),
            _ => Err(StepError::MixedForms),
        },
        LineForm::Conic | LineForm::ClaimedBad => Err(StepError::UnsupportedCoord),
        LineForm::NotCoord => Err(StepError::MixedForms),
    }
}
