//! A bounded two-variable slice: exact polynomials in `x` and `y`.
//!
//! The shared parser in `parser` accepts one variable only, so this lane
//! carries its own small reader for expressions in `x` and `y` and never
//! changes the shared parser or the meaning of any existing lane. Every value
//! is exact: a coefficient is a rational, an exponent a small nonnegative
//! integer, and no point is sampled for a proof.
//!
//! Four claim forms are read, each self-contained and documented in
//! `docs/checking.md`:
//!
//! - `partial dx of f = g` and `partial dy of f = g`
//! - `gradient of f at (a, b) = (p, q)`
//! - `directional derivative of f at (a, b) along (u, v) = value`, the exact
//!   dot product with the written direction, so a direction vector is never
//!   silently treated as a unit vector
//! - `double integral of f over x from a to b and y from c to d = value` on an
//!   explicit rectangle
//!
//! Anything else, including a change of variables, an inferred region, a
//! negative or large power, a division by a variable and any overflow, stays
//! grey.

use super::*;

/// A polynomial in `x` and `y`: one coefficient per `(x power, y power)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct MultiPoly {
    terms: Vec<(u32, u32, Rational)>,
}

/// The largest power of either variable this lane reads.
pub(super) const MAX_TWO_VAR_DEGREE: u32 = 8;
const MAX_TWO_VAR_TERMS: usize = 64;

impl MultiPoly {
    pub(super) fn zero() -> Self {
        MultiPoly { terms: Vec::new() }
    }

    fn constant(value: Rational) -> Self {
        if value.is_zero() {
            return Self::zero();
        }
        MultiPoly {
            terms: vec![(0, 0, value)],
        }
    }

    fn variable(name: char) -> Self {
        MultiPoly {
            terms: vec![(
                u32::from(name == 'x'),
                u32::from(name == 'y'),
                Rational::ONE,
            )],
        }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn is_constant(&self) -> Option<Rational> {
        match self.terms.as_slice() {
            [] => Some(Rational::ZERO),
            [(0, 0, value)] => Some(*value),
            _ => None,
        }
    }

    /// Adds one term to the written coefficient. An overflowing sum is
    /// refused, so no coefficient can ever silently become zero.
    fn add_term(&mut self, ex: u32, ey: u32, value: Rational) -> Result<(), StepError> {
        if value.is_zero() {
            return Ok(());
        }
        if let Some(slot) = self.terms.iter_mut().find(|(x, y, _)| *x == ex && *y == ey) {
            slot.2 = slot.2.plus(value).ok_or(StepError::Overflow)?;
            if slot.2.is_zero() {
                self.terms.retain(|(x, y, _)| !(*x == ex && *y == ey));
            }
            return Ok(());
        }
        self.terms.push((ex, ey, value));
        self.terms.sort_by_key(|(x, y, _)| (*x, *y));
        Ok(())
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (ex, ey, value) in &other.terms {
            out.add_term(*ex, *ey, *value)?;
        }
        Ok(out)
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for term in &mut out.terms {
            term.2 = term.2.negated().ok_or(StepError::Overflow)?;
        }
        Ok(out)
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        self.add(&other.neg()?)
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (ex, ey, value) in &self.terms {
            out.add_term(*ex, *ey, value.times(by).ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (ax, ay, a) in &self.terms {
            for (bx, by, b) in &other.terms {
                let (ex, ey) = (ax + bx, ay + by);
                if ex > MAX_TWO_VAR_DEGREE || ey > MAX_TWO_VAR_DEGREE {
                    return Err(StepError::UnsupportedMultivar);
                }
                let value = a.times(*b).ok_or(StepError::Overflow)?;
                out.add_term(ex, ey, value)?;
            }
        }
        if out.terms.len() > MAX_TWO_VAR_TERMS {
            return Err(StepError::UnsupportedMultivar);
        }
        Ok(out)
    }

    fn pow(&self, by: u32) -> Result<Self, StepError> {
        if by > MAX_TWO_VAR_DEGREE {
            return Err(StepError::UnsupportedMultivar);
        }
        let mut out = Self::constant(Rational::ONE);
        for _ in 0..by {
            out = out.mul(self)?;
        }
        Ok(out)
    }

    fn partial_x(&self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (ex, ey, value) in &self.terms {
            if *ex == 0 {
                continue;
            }
            let scaled = value
                .times(Rational::from_int(i128::from(*ex)))
                .ok_or(StepError::Overflow)?;
            out.add_term(ex - 1, *ey, scaled)?;
        }
        Ok(out)
    }

    fn partial_y(&self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (ex, ey, value) in &self.terms {
            if *ey == 0 {
                continue;
            }
            let scaled = value
                .times(Rational::from_int(i128::from(*ey)))
                .ok_or(StepError::Overflow)?;
            out.add_term(*ex, ey - 1, scaled)?;
        }
        Ok(out)
    }

    fn evaluate(&self, x: Rational, y: Rational) -> Result<Rational, StepError> {
        let mut total = Rational::ZERO;
        for (ex, ey, value) in &self.terms {
            let px = x.pow(i32::try_from(*ex).map_err(|_| StepError::Overflow)?);
            let py = y.pow(i32::try_from(*ey).map_err(|_| StepError::Overflow)?);
            let at = value
                .times(px.ok_or(StepError::Overflow)?)
                .and_then(|value| value.times(py.ok_or(StepError::Overflow).ok()?))
                .ok_or(StepError::Overflow)?;
            total = total.plus(at).ok_or(StepError::Overflow)?;
        }
        Ok(total)
    }

    /// The exact integral over `x` from `lo` to `hi`, with `y` still written.
    fn integrate_x(&self, lo: Rational, hi: Rational) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (ex, ey, value) in &self.terms {
            let raised = ex + 1;
            let scaled = value
                .over(Rational::from_int(i128::from(raised)))
                .ok_or(StepError::Overflow)?;
            let top = hi.pow(i32::try_from(raised).map_err(|_| StepError::Overflow)?);
            let bottom = lo.pow(i32::try_from(raised).map_err(|_| StepError::Overflow)?);
            let difference = scaled
                .times(top.ok_or(StepError::Overflow)?)
                .and_then(|first| {
                    scaled
                        .times(bottom.ok_or(StepError::Overflow).ok()?)
                        .and_then(|second| first.minus(second))
                })
                .ok_or(StepError::Overflow)?;
            out.add_term(0, *ey, difference)?;
        }
        Ok(out)
    }

    /// The exact value of the definite double integral over a rectangle.
    fn integrate_rectangle(
        &self,
        x0: Rational,
        x1: Rational,
        y0: Rational,
        y1: Rational,
    ) -> Result<Rational, StepError> {
        let over_x = self.integrate_x(x0, x1)?;
        let mut total = Rational::ZERO;
        for (_, ey, value) in &over_x.terms {
            let raised = ey + 1;
            let scaled = value
                .over(Rational::from_int(i128::from(raised)))
                .ok_or(StepError::Overflow)?;
            let top = y1.pow(i32::try_from(raised).map_err(|_| StepError::Overflow)?);
            let bottom = y0.pow(i32::try_from(raised).map_err(|_| StepError::Overflow)?);
            let difference = scaled
                .times(top.ok_or(StepError::Overflow)?)
                .and_then(|first| {
                    scaled
                        .times(bottom.ok_or(StepError::Overflow).ok()?)
                        .and_then(|second| first.minus(second))
                })
                .ok_or(StepError::Overflow)?;
            total = total.plus(difference).ok_or(StepError::Overflow)?;
        }
        Ok(total)
    }

    fn render(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut out = String::new();
        for (index, (ex, ey, value)) in self.terms.iter().enumerate() {
            let negative = value.numer() < 0;
            let size = if value.denom() == 1
                && value.numer().unsigned_abs() == 1
                && (*ex > 0 || *ey > 0)
            {
                String::new()
            } else {
                rational_text(*value)
            };
            let mut body = String::new();
            if *ex > 0 {
                body.push('x');
                if *ex > 1 {
                    body.push_str(&format!("^{ex}"));
                }
            }
            if *ey > 0 {
                if *ex > 0 {
                    body.push('*');
                }
                body.push('y');
                if *ey > 1 {
                    body.push_str(&format!("^{ey}"));
                }
            }
            let term = match (size.is_empty(), body.is_empty()) {
                (true, true) => "0".to_string(),
                (true, false) => body.clone(),
                (false, true) => size.clone(),
                (false, false) => format!("{size}{body}"),
            };
            if index > 0 {
                out.push_str(if negative { " - " } else { " + " });
            } else if negative {
                out.push('-');
            }
            out.push_str(term.trim_start_matches('-'));
        }
        out
    }
}

/// Why a two-variable expression could not be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReadError {
    /// The text is not a polynomial in `x` and `y`.
    Unsupported,
    /// A number in the expression overflowed.
    Overflow,
}

const MAX_READ_DEPTH: u8 = 64;

struct Reader {
    s: Vec<char>,
    at: usize,
    deep: u8,
}

impl Reader {
    fn new(text: &str) -> Self {
        Reader {
            s: text.chars().collect(),
            at: 0,
            deep: 0,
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

    fn eat(&mut self, ch: char) -> bool {
        self.space();
        if self.peek() == Some(ch) {
            self.at += 1;
            return true;
        }
        false
    }

    fn expression(&mut self) -> Result<MultiPoly, ReadError> {
        let mut out = self.term()?;
        loop {
            if self.eat('+') {
                out = out.add(&self.term()?).map_err(|_| ReadError::Overflow)?;
            } else if self.eat('-') {
                out = out.sub(&self.term()?).map_err(|_| ReadError::Overflow)?;
            } else {
                return Ok(out);
            }
        }
    }

    fn term(&mut self) -> Result<MultiPoly, ReadError> {
        let mut out = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some('*') => {
                    self.at += 1;
                    out = out.mul(&self.unary()?).map_err(|_| ReadError::Overflow)?;
                }
                Some('/') => {
                    self.at += 1;
                    // A division is exact only by a written constant.
                    let divisor = self.unary()?;
                    let value = divisor.is_constant().ok_or(ReadError::Unsupported)?;
                    let inverse = Rational::ONE.over(value).ok_or(ReadError::Unsupported)?;
                    out = out.scale(inverse).map_err(|_| ReadError::Overflow)?;
                }
                Some(c) if c == 'x' || c == 'y' || c == '(' => {
                    // Implicit multiplication, as in `2x` or `x y`. A digit
                    // directly after a term is refused, so `x2` is never read
                    // as `2x`.
                    out = out.mul(&self.unary()?).map_err(|_| ReadError::Overflow)?;
                }
                _ => return Ok(out),
            }
        }
    }

    fn unary(&mut self) -> Result<MultiPoly, ReadError> {
        if self.eat('-') {
            if self.deep >= MAX_READ_DEPTH {
                return Err(ReadError::Unsupported);
            }
            self.deep += 1;
            let res = self.unary();
            self.deep -= 1;
            return res?.neg().map_err(|_| ReadError::Overflow);
        }
        if self.eat('+') {
            if self.deep >= MAX_READ_DEPTH {
                return Err(ReadError::Unsupported);
            }
            self.deep += 1;
            let res = self.unary();
            self.deep -= 1;
            return res;
        }
        self.power()
    }

    fn power(&mut self) -> Result<MultiPoly, ReadError> {
        let base = self.primary()?;
        if !self.eat('^') {
            return Ok(base);
        }
        let mut digits = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                digits.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        if digits.is_empty() {
            return Err(ReadError::Unsupported);
        }
        let by: u32 = digits.parse().map_err(|_| ReadError::Unsupported)?;
        if by == 0 && base.is_zero() {
            return Err(ReadError::Unsupported);
        }
        base.pow(by).map_err(|_| ReadError::Unsupported)
    }

    fn primary(&mut self) -> Result<MultiPoly, ReadError> {
        self.space();
        if self.eat('(') {
            if self.deep >= MAX_READ_DEPTH {
                return Err(ReadError::Unsupported);
            }
            self.deep += 1;
            let out = self.expression();
            self.deep -= 1;
            let out = out?;
            if !self.eat(')') {
                return Err(ReadError::Unsupported);
            }
            return Ok(out);
        }
        let Some(c) = self.peek() else {
            return Err(ReadError::Unsupported);
        };
        if c == 'x' || c == 'y' {
            self.at += 1;
            return Ok(MultiPoly::variable(c));
        }
        if c.is_ascii_digit() {
            let mut digits = String::new();
            while let Some(c) = self.peek() {
                if c.is_ascii_digit() {
                    digits.push(c);
                    self.at += 1;
                } else {
                    break;
                }
            }
            let value: i128 = digits.parse().map_err(|_| ReadError::Overflow)?;
            return Ok(MultiPoly::constant(Rational::from_int(value)));
        }
        Err(ReadError::Unsupported)
    }
}

/// Reads one expression in `x` and `y`, or refuses it.
fn read(text: &str) -> Result<MultiPoly, StepError> {
    let mut reader = Reader::new(text);
    let out = reader.expression().map_err(|error| match error {
        ReadError::Overflow => StepError::Overflow,
        ReadError::Unsupported => StepError::UnsupportedMultivar,
    })?;
    reader.space();
    if reader.peek().is_some() {
        return Err(StepError::UnsupportedMultivar);
    }
    if out.terms.len() > MAX_TWO_VAR_TERMS {
        return Err(StepError::UnsupportedMultivar);
    }
    Ok(out)
}

/// One exact rational, or a refusal.
fn number(text: &str) -> Result<Rational, StepError> {
    read(text)?
        .is_constant()
        .ok_or(StepError::UnsupportedMultivar)
}

/// Whether a line belongs to the two-variable lane.
pub fn is_claim(input: &str) -> bool {
    let text = input.trim_start();
    text.starts_with("partial dx of ")
        || text.starts_with("partial dy of ")
        || text.starts_with("gradient of ")
        || text.starts_with("directional derivative of ")
        || text.starts_with("double integral of ")
}

fn wrong(expected: String, claimed: String) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::TwoVariable { expected, claimed },
    }
}

fn same(expected: &MultiPoly, claimed: &MultiPoly) -> bool {
    expected == claimed
}

fn check_partial(input: &str, about: char) -> Result<MethodCheck, StepError> {
    let prefix = if about == 'x' {
        "partial dx of "
    } else {
        "partial dy of "
    };
    let body = input
        .strip_prefix(prefix)
        .ok_or(StepError::UnsupportedMultivar)?;
    let (left, right) = body
        .split_once('=')
        .ok_or(StepError::UnsupportedMultivar)?;
    let function = read(left)?;
    let claimed = read(right)?;
    let expected = if about == 'x' {
        function.partial_x()?
    } else {
        function.partial_y()?
    };
    if same(&expected, &claimed) {
        return Ok(MethodCheck::Right);
    }
    Ok(wrong(expected.render(), claimed.render()))
}

fn point_of(pair: (Rational, Rational)) -> String {
    format!("({}, {})", rational_text(pair.0), rational_text(pair.1))
}

/// `(a, b)` written as a point.
fn point(text: &str) -> Result<(Rational, Rational), StepError> {
    let inner = text
        .trim()
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .ok_or(StepError::UnsupportedMultivar)?;
    let (a, b) = inner
        .split_once(',')
        .ok_or(StepError::UnsupportedMultivar)?;
    Ok((number(a)?, number(b)?))
}

fn check_gradient(input: &str) -> Result<MethodCheck, StepError> {
    let body = input
        .strip_prefix("gradient of ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (head, rest) = body
        .split_once(" at ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (at, written) = rest
        .split_once('=')
        .ok_or(StepError::UnsupportedMultivar)?;
    let function = read(head)?;
    let at = point(at)?;
    let claimed = point(written)?;
    let expected = (
        function.partial_x()?.evaluate(at.0, at.1)?,
        function.partial_y()?.evaluate(at.0, at.1)?,
    );
    if expected == claimed {
        return Ok(MethodCheck::Right);
    }
    Ok(wrong(
        format!("{} at {}", point_of(expected), point_of(at)),
        point_of(claimed),
    ))
}

fn check_directional(input: &str) -> Result<MethodCheck, StepError> {
    let body = input
        .strip_prefix("directional derivative of ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (head, rest) = body
        .split_once(" at ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (at, rest) = rest
        .split_once(" along ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (direction, written) = rest
        .split_once('=')
        .ok_or(StepError::UnsupportedMultivar)?;
    let function = read(head)?;
    let at = point(at)?;
    let direction = point(direction)?;
    let claimed = number(written)?;
    // A directional derivative is defined along a unit vector, so a written
    // direction that is not a unit vector is refused rather than read as if
    // it were normalised. The reader never picks a convention for the writer.
    let size = direction
        .0
        .times(direction.0)
        .and_then(|first| {
            direction
                .1
                .times(direction.1)
                .and_then(|second| first.plus(second))
        })
        .ok_or(StepError::Overflow)?;
    if size != Rational::ONE {
        return Err(StepError::UnsupportedMultivar);
    }
    let dx = function.partial_x()?.evaluate(at.0, at.1)?;
    let dy = function.partial_y()?.evaluate(at.0, at.1)?;
    let expected = dx
        .times(direction.0)
        .and_then(|first| {
            dy.times(direction.1)
                .and_then(|second| first.plus(second))
        })
        .ok_or(StepError::Overflow)?;
    if expected == claimed {
        return Ok(MethodCheck::Right);
    }
    Ok(wrong(
        format!("{} at {}", rational_text(expected), point_of(at)),
        rational_text(claimed),
    ))
}

fn check_double_integral(input: &str) -> Result<MethodCheck, StepError> {
    let body = input
        .strip_prefix("double integral of ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (head, rest) = body
        .split_once(" over ")
        .ok_or(StepError::UnsupportedMultivar)?;
    let (bounds, written) = rest
        .split_once('=')
        .ok_or(StepError::UnsupportedMultivar)?;
    let (first, second) = bounds
        .split_once(" and ")
        .ok_or(StepError::UnsupportedMultivar)?;
    // Either pair may be written first, but each variable exactly once: the
    // value of a rectangle integral does not depend on the order.
    let (x0, x1) = match (bound_pair(first, 'x'), bound_pair(second, 'x')) {
        (Ok(pair), Err(_)) => pair,
        (Err(_), Ok(pair)) => pair,
        _ => return Err(StepError::UnsupportedMultivar),
    };
    let (y0, y1) = match (bound_pair(first, 'y'), bound_pair(second, 'y')) {
        (Ok(pair), Err(_)) => pair,
        (Err(_), Ok(pair)) => pair,
        _ => return Err(StepError::UnsupportedMultivar),
    };
    let function = read(head)?;
    let claimed = number(written)?;
    let expected = function.integrate_rectangle(x0, x1, y0, y1)?;
    if expected == claimed {
        return Ok(MethodCheck::Right);
    }
    Ok(wrong(rational_text(expected), rational_text(claimed)))
}

/// `x from a to b` as one exact bound pair.
fn bound_pair(text: &str, name: char) -> Result<(Rational, Rational), StepError> {
    let rest = text
        .trim()
        .strip_prefix(name)
        .and_then(|rest| rest.trim_start().strip_prefix("from "))
        .ok_or(StepError::UnsupportedMultivar)?;
    let (lo, hi) = rest
        .split_once(" to ")
        .ok_or(StepError::UnsupportedMultivar)?;
    Ok((number(lo)?, number(hi)?))
}

/// Checks one two-variable claim exactly, or refuses it.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    let text = input.trim();
    if text.starts_with("partial dx of ") {
        return check_partial(text, 'x');
    }
    if text.starts_with("partial dy of ") {
        return check_partial(text, 'y');
    }
    if text.starts_with("gradient of ") {
        return check_gradient(text);
    }
    if text.starts_with("directional derivative of ") {
        return check_directional(text);
    }
    if text.starts_with("double integral of ") {
        return check_double_integral(text);
    }
    Err(StepError::MixedForms)
}

// ---------------------------------------------------------------------------
// Two-variable identities and boxed two-argument definitions (#146).
//
// These read rational functions in `x` and `y`, so an identity rewrite can
// cross-multiply and a boxed `given f(x, y) = ...` can be evaluated at an
// exact point. Nothing here touches the one-variable lanes: every entry point
// is only reachable from a line the existing readers already refuse.
// ---------------------------------------------------------------------------

/// A rational function in `x` and `y`, as one exact numerator and one exact
/// nonzero denominator.
pub(super) struct Rational2 {
    num: MultiPoly,
    den: MultiPoly,
}

impl Rational2 {
    fn constant(value: Rational) -> Self {
        Rational2 {
            num: MultiPoly::constant(value),
            den: MultiPoly::constant(Rational::ONE),
        }
    }

    fn variable(name: char) -> Self {
        Rational2 {
            num: MultiPoly::variable(name),
            den: MultiPoly::constant(Rational::ONE),
        }
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        if self.den == other.den {
            return Ok(Rational2 {
                num: self.num.add(&other.num).map_err(|_| StepError::Overflow)?,
                den: self.den.clone(),
            });
        }
        let left = self
            .num
            .mul(&other.den)
            .map_err(|_| StepError::Overflow)?;
        let right = other
            .num
            .mul(&self.den)
            .map_err(|_| StepError::Overflow)?;
        Ok(Rational2 {
            num: left.add(&right).map_err(|_| StepError::Overflow)?,
            den: self.den.mul(&other.den).map_err(|_| StepError::Overflow)?,
        })
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        let negated = Rational2 {
            num: other.num.neg().map_err(|_| StepError::Overflow)?,
            den: other.den.clone(),
        };
        self.add(&negated)
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        Ok(Rational2 {
            num: self.num.mul(&other.num).map_err(|_| StepError::Overflow)?,
            den: self.den.mul(&other.den).map_err(|_| StepError::Overflow)?,
        })
    }

    fn div(&self, other: &Self) -> Result<Self, StepError> {
        if other.num.is_zero() {
            return Err(StepError::Undefined);
        }
        Ok(Rational2 {
            num: self.num.mul(&other.den).map_err(|_| StepError::Overflow)?,
            den: self.den.mul(&other.num).map_err(|_| StepError::Overflow)?,
        })
    }

    fn pow(&self, by: u32) -> Result<Self, StepError> {
        if by == 0 {
            if self.num.is_zero() {
                return Err(StepError::Undefined);
            }
            if self.num.is_constant().is_some() && self.den.is_constant().is_some() {
                return Ok(Rational2::constant(Rational::ONE));
            }
            let keep = self.num.mul(&self.den).map_err(|_| StepError::Overflow)?;
            return Ok(Rational2 {
                num: keep.clone(),
                den: keep,
            });
        }
        Ok(Rational2 {
            num: self.num.pow(by)?,
            den: self.den.pow(by)?,
        })
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(Rational2 {
            num: self.num.neg().map_err(|_| StepError::Overflow)?,
            den: self.den.clone(),
        })
    }

    /// The exact value at a point, or None where a written denominator
    /// vanishes.
    fn at(&self, x: Rational, y: Rational) -> Result<Option<Rational>, StepError> {
        let den = self.den.evaluate(x, y)?;
        if den.is_zero() {
            return Ok(None);
        }
        let num = self.num.evaluate(x, y)?;
        Ok(num.over(den))
    }

    /// Whether the two written denominators vanish at the same points (either
    /// directly proportional or one is proportional to a small power of the other).
    fn same_domain(&self, other: &Self) -> bool {
        fn prop(a: &MultiPoly, b: &MultiPoly) -> bool {
            let (a, b) = (&a.terms, &b.terms);
            if a.len() != b.len() || a.is_empty() || b.is_empty() {
                return false;
            }
            let Some((ax, ay, first)) = a.first().map(|(ex, ey, v)| (*ex, *ey, *v)) else {
                return false;
            };
            let Some((bx, by, second)) = b.first().map(|(ex, ey, v)| (*ex, *ey, *v)) else {
                return false;
            };
            if (ax, ay) != (bx, by) {
                return false;
            }
            a.iter().zip(b.iter()).all(|((x1, y1, v1), (x2, y2, v2))| {
                if (x1, y1) != (x2, y2) {
                    return false;
                }
                match v1.times(second) {
                    Some(left) => v2.times(first) == Some(left),
                    None => false,
                }
            })
        }
        if prop(&self.den, &other.den) {
            return true;
        }
        for k in 2..=4u32 {
            if self.den.pow(k).is_ok_and(|p| prop(&p, &other.den))
                || other.den.pow(k).is_ok_and(|p| prop(&self.den, &p))
            {
                return true;
            }
        }
        false
    }
}

struct Reader2 {
    s: Vec<char>,
    at: usize,
    deep: u8,
}

impl Reader2 {
    fn new(text: &str) -> Self {
        Reader2 {
            s: text.chars().collect(),
            at: 0,
            deep: 0,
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

    fn eat(&mut self, ch: char) -> bool {
        self.space();
        if self.peek() == Some(ch) {
            self.at += 1;
            return true;
        }
        false
    }

    fn expression(&mut self) -> Result<Rational2, ReadError> {
        let mut out = self.term()?;
        loop {
            if self.eat('+') {
                out = out.add(&self.term()?).map_err(|_| ReadError::Overflow)?;
            } else if self.eat('-') {
                out = out.sub(&self.term()?).map_err(|_| ReadError::Overflow)?;
            } else {
                return Ok(out);
            }
        }
    }

    fn term(&mut self) -> Result<Rational2, ReadError> {
        let mut out = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some('*') => {
                    self.at += 1;
                    out = out.mul(&self.unary()?).map_err(|_| ReadError::Overflow)?;
                }
                Some('/') => {
                    self.at += 1;
                    out = out.div(&self.unary()?).map_err(|_| ReadError::Overflow)?;
                }
                Some(c) if c == 'x' || c == 'y' || c == '(' => {
                    out = out.mul(&self.unary()?).map_err(|_| ReadError::Overflow)?;
                }
                _ => return Ok(out),
            }
        }
    }

    fn unary(&mut self) -> Result<Rational2, ReadError> {
        if self.eat('-') {
            if self.deep >= MAX_READ_DEPTH {
                return Err(ReadError::Unsupported);
            }
            self.deep += 1;
            let res = self.unary();
            self.deep -= 1;
            return res?.neg().map_err(|_| ReadError::Overflow);
        }
        if self.eat('+') {
            if self.deep >= MAX_READ_DEPTH {
                return Err(ReadError::Unsupported);
            }
            self.deep += 1;
            let res = self.unary();
            self.deep -= 1;
            return res;
        }
        self.power()
    }

    fn power(&mut self) -> Result<Rational2, ReadError> {
        let base = self.primary()?;
        if !self.eat('^') {
            return Ok(base);
        }
        let mut digits = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() {
                digits.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        if digits.is_empty() {
            return Err(ReadError::Unsupported);
        }
        let by: u32 = digits.parse().map_err(|_| ReadError::Unsupported)?;
        base.pow(by).map_err(|_| ReadError::Unsupported)
    }

    fn primary(&mut self) -> Result<Rational2, ReadError> {
        self.space();
        if self.eat('(') {
            if self.deep >= MAX_READ_DEPTH {
                return Err(ReadError::Unsupported);
            }
            self.deep += 1;
            let out = self.expression();
            self.deep -= 1;
            let out = out?;
            if !self.eat(')') {
                return Err(ReadError::Unsupported);
            }
            return Ok(out);
        }
        let Some(c) = self.peek() else {
            return Err(ReadError::Unsupported);
        };
        if c == 'x' || c == 'y' {
            self.at += 1;
            return Ok(Rational2::variable(c));
        }
        if c.is_ascii_digit() {
            let mut digits = String::new();
            while let Some(c) = self.peek() {
                if c.is_ascii_digit() {
                    digits.push(c);
                    self.at += 1;
                } else {
                    break;
                }
            }
            let value: i128 = digits.parse().map_err(|_| ReadError::Overflow)?;
            return Ok(Rational2::constant(Rational::from_int(value)));
        }
        Err(ReadError::Unsupported)
    }
}

/// Reads one rational function in `x` and `y`, or refuses it.
fn read_function(text: &str) -> Result<Rational2, StepError> {
    let mut reader = Reader2::new(text);
    let out = reader.expression().map_err(|error| match error {
        ReadError::Overflow => StepError::Overflow,
        ReadError::Unsupported => StepError::UnsupportedMultivar,
    })?;
    reader.space();
    if reader.peek().is_some() {
        return Err(StepError::UnsupportedMultivar);
    }
    Ok(out)
}

/// Whether a paragraph is one expression in `x` and `y`, with no relation,
/// that can be compared as an identity rewrite. It must name `y`, so the
/// one-variable identity lane keeps every line it has today.
pub fn is_identity(input: &str) -> bool {
    let text = input.trim();
    if text.is_empty()
        || !text.contains('y')
        || text.chars()
            .any(|c| matches!(c, '=' | '≈' | '<' | '>' | '≤' | '≥' | '≠'))
    {
        return false;
    }
    read_function(text).is_ok()
}

/// The first exact point of a fixed grid where the two sides differ, or where
/// only one of them is defined. The grid is deterministic, so the same two
/// lines always give the same witness.
const WITNESS_GRID: [i128; 7] = [-3, -2, -1, 0, 1, 2, 3];

fn grid_points() -> Vec<(Rational, Rational)> {
    let mut points = Vec::new();
    for x in WITNESS_GRID {
        for y in WITNESS_GRID {
            points.push((Rational::from_int(x), Rational::from_int(y)));
        }
    }
    points
}

/// Checks two expressions in `x` and `y` as an identity rewrite. The two
/// sides are cross-multiplied exactly; a difference is red at an exact point
/// where both are defined, and a change of written domain is red at an exact
/// point where only one side is.
pub fn check_identity(previous: &str, current: &str) -> Result<Step, StepError> {
    let left = read_function(previous)?;
    let right = read_function(current)?;
    let cross = left
        .num
        .mul(&right.den)
        .and_then(|a| right.num.mul(&left.den).and_then(|b| a.sub(&b)))
        .map_err(|_| StepError::Overflow)?;
    if cross.is_zero() {
        if left.same_domain(&right) {
            return Ok(Step::Right);
        }
        for (x, y) in grid_points() {
            let (a, b) = (left.at(x, y)?, right.at(x, y)?);
            if a.is_some() != b.is_some() {
                return Ok(Step::Wrong {
                    counterexample: Counterexample::integral(
                        IntegralEvidence::TwoVariableDomain { at_x: x, at_y: y },
                    ),
                });
            }
        }
        // The written domains differ, but no exact point of the grid shows
        // it, so no mark may be shown.
        return Err(StepError::NoCounterexample);
    }
    for (x, y) in grid_points() {
        let (Some(a), Some(b)) = (left.at(x, y)?, right.at(x, y)?) else {
            continue;
        };
        if a != b {
            return Ok(Step::Wrong {
                counterexample: Counterexample::integral(
                    IntegralEvidence::TwoVariableDifference {
                        at_x: x,
                        at_y: y,
                        actual: a,
                        claimed: b,
                    },
                ),
            });
        }
    }
    Err(StepError::NoCounterexample)
}

/// One boxed two-argument definition, `given f(x, y) = body`, when the line
/// has that shape. A malformed shape is refused, never ignored.
pub(super) fn definition(line: &str) -> Option<Result<(char, String), StepError>> {
    let text = line.trim_start().strip_prefix("given")?.trim();
    let (left, right) = text.split_once('=')?;
    let left: String = left.chars().filter(|c| !c.is_whitespace()).collect();
    let mut chars = left.chars();
    let name = chars.next()?;
    if !name.is_ascii_alphabetic() || name == 'x' || name == 'y' {
        return None;
    }
    if chars.next() != Some('(') {
        return None;
    }
    let arguments: String = chars.collect();
    if arguments != "x,y)" {
        return None;
    }
    let body = right.trim();
    if body.is_empty() {
        return Some(Err(StepError::GivenForm));
    }
    if body.contains(',') {
        return Some(Err(StepError::GivenForm));
    }
    Some(Ok((name, body.to_string())))
}

/// Whether a two-variable body can be judged exactly: one rational function in
/// `x` and `y`, with no call and no function this lane cannot read.
pub(super) fn body_is_supported(body: &str) -> bool {
    read_function(body).is_ok()
}

/// One evaluation claim, `f(a, b) = value`, when the line has that shape.
pub(super) fn call(line: &str) -> Option<(char, Rational, Rational, String)> {
    let (left, right) = line.split_once('=')?;
    let left = left.trim();
    let open = left.find('(')?;
    let name = left[..open].trim();
    let mut chars = name.chars();
    let letter = chars.next()?;
    if !letter.is_ascii_alphabetic() || letter == 'x' || chars.next().is_some() {
        return None;
    }
    let inner = left[open..].strip_prefix('(')?.strip_suffix(')')?;
    let (a, b) = inner.split_once(',')?;
    let x = number(a).ok()?;
    let y = number(b).ok()?;
    Some((letter, x, y, right.trim().to_string()))
}

/// The exact value of a two-variable body at one point, or None where it is
/// undefined.
pub(super) fn evaluate(body: &str, x: Rational, y: Rational) -> Result<Option<Rational>, StepError> {
    read_function(body)?.at(x, y)
}

/// One exact rational written as an integer or fraction, or a refusal.
pub(super) fn value(text: &str) -> Result<Rational, StepError> {
    let parsed = read_function(text)?;
    if let (Some(num), Some(den)) = (parsed.num.is_constant(), parsed.den.is_constant()) {
        return num.over(den).ok_or(StepError::Undefined);
    }
    Err(StepError::UnsupportedMultivar)
}
