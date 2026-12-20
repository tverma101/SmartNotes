//! Exact two-angle trigonometric identities: rational expressions in the
//! sine and cosine of `x`, of `y`, and of `x + y` or `x - y`.
//!
//! The shared parser accepts one variable only, so this lane carries its own
//! small reader for expressions in `x` and `y` and never changes the shared
//! parser or the meaning of any existing lane, exactly as `multivar` does
//! for polynomials. A sum or difference atom is expanded with the exact sum
//! rules into the four symbols `sin x`, `cos x`, `sin y`, `cos y`; every
//! polynomial is reduced with `sin² + cos² = 1` for each angle separately, so
//! equivalent forms have one canonical shape, and the two sides are compared
//! by cross-multiplication. No angle is sampled for the proof itself.
//!
//! The domain rule mirrors the same-angle lane in `trig`: the written
//! denominators stay in the rational forms, an identity is green only when
//! the cross-multiplied difference is zero and the denominators are
//! proportional, and a rewrite that only changes the written domain is yellow
//! with an exact special-angle pair where exactly one side is defined. A
//! false identity is red only with an exact special-angle pair where both
//! sides are defined and differ; with no such pair it stays grey.
//!
//! Arguments are bounded to the ones this expansion proves: a single angle
//! keeps the same-angle bounds (a small integer multiple, at most 3 in
//! magnitude, plus a special offset) applied to `x` or to `y`, and a two-angle
//! argument is `x + y` or `x - y` with unit coefficients and no offset, in
//! either order and with either sign. Three or more angles, any other
//! argument, and a bare `x` or `y` polynomial term outside a trigonometric
//! argument stay grey.

use super::*;
use std::collections::BTreeMap;

/// The largest number of monomials one two-angle polynomial may hold.
pub(super) const MAX_TWO_TRIG_TERMS: usize = 128;
/// The largest sine exponent one monomial may hold after reduction.
const MAX_TWO_TRIG_EXPONENT: u32 = 64;
/// Deepest expression tree this lane walks, as in the same-angle form walker.
const MAX_TWO_DEPTH: usize = 48;

/// One parsed expression in `x` and `y`, in the bounded grammar this lane
/// reads. It mirrors the shared parser's shapes for the forms a two-angle
/// identity needs; anything else is a refusal, never a guess.
#[derive(Clone, Debug, PartialEq, Eq)]
enum TwoExpr {
    Number(Rational),
    X,
    Y,
    Pi,
    Neg(Box<TwoExpr>),
    Add(Box<TwoExpr>, Box<TwoExpr>),
    Sub(Box<TwoExpr>, Box<TwoExpr>),
    Mul(Box<TwoExpr>, Box<TwoExpr>),
    Div(Box<TwoExpr>, Box<TwoExpr>),
    Pow(Box<TwoExpr>, i32),
    Sqrt(Box<TwoExpr>),
    Sin(Box<TwoExpr>),
    Cos(Box<TwoExpr>),
    Tan(Box<TwoExpr>),
    Sec(Box<TwoExpr>),
    Csc(Box<TwoExpr>),
    Cot(Box<TwoExpr>),
}

impl TwoExpr {
    fn contains_trig(&self) -> bool {
        match self {
            TwoExpr::Sin(_)
            | TwoExpr::Cos(_)
            | TwoExpr::Tan(_)
            | TwoExpr::Sec(_)
            | TwoExpr::Csc(_)
            | TwoExpr::Cot(_) => true,
            TwoExpr::Number(_) | TwoExpr::X | TwoExpr::Y | TwoExpr::Pi => false,
            TwoExpr::Neg(a) | TwoExpr::Pow(a, _) | TwoExpr::Sqrt(a) => a.contains_trig(),
            TwoExpr::Add(a, b) | TwoExpr::Sub(a, b) | TwoExpr::Mul(a, b) | TwoExpr::Div(a, b) => {
                a.contains_trig() || b.contains_trig()
            }
        }
    }

    fn names_angle_var(&self) -> bool {
        match self {
            TwoExpr::X | TwoExpr::Y => true,
            TwoExpr::Number(_) | TwoExpr::Pi => false,
            TwoExpr::Neg(a) | TwoExpr::Pow(a, _) | TwoExpr::Sqrt(a) => a.names_angle_var(),
            TwoExpr::Sin(a)
            | TwoExpr::Cos(a)
            | TwoExpr::Tan(a)
            | TwoExpr::Sec(a)
            | TwoExpr::Csc(a)
            | TwoExpr::Cot(a) => a.names_angle_var(),
            TwoExpr::Add(a, b) | TwoExpr::Sub(a, b) | TwoExpr::Mul(a, b) | TwoExpr::Div(a, b) => {
                a.names_angle_var() || b.names_angle_var()
            }
        }
    }
}

/// Counts top-level variable terms that contain trig, as `trig_top_terms`
/// does for one angle. This keeps an equation such as `sin(x + y) = 0` in
/// the grey equation lane instead of calling it a false identity.
fn two_top_terms(expr: &TwoExpr) -> usize {
    match expr {
        TwoExpr::Add(a, b) | TwoExpr::Sub(a, b) => two_top_terms(a) + two_top_terms(b),
        TwoExpr::Neg(inner) => two_top_terms(inner),
        _ if expr.names_angle_var() && expr.contains_trig() => 1,
        _ => 0,
    }
}

/// Whether the text names a standalone `y`. The shared parser refuses `y`,
/// so a trig claim naming it belongs to this lane; a `y` inside a longer
/// word does not claim the line.
pub(super) fn has_standalone_y(text: &str) -> bool {
    let chars: Vec<char> = text.chars().collect();
    chars.iter().enumerate().any(|(at, c)| {
        *c == 'y'
            && !chars[..at].last().is_some_and(|c| c.is_alphabetic())
            && !chars.get(at + 1).is_some_and(|c| c.is_alphabetic())
    })
}

/// Why a two-angle expression could not be read, mapped onto the same
/// refusals the same-angle lane reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TwoReadError {
    /// The text is malformed: empty, unbalanced or cut short.
    Form,
    /// The text is readable but outside the bounded two-angle grammar.
    Unsupported,
    /// A number in the expression overflowed.
    Overflow,
}

struct TwoReader {
    s: Vec<char>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl TwoReader {
    fn new(text: &str) -> Self {
        TwoReader {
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

    fn bump(&mut self) -> Result<(), TwoReadError> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Err(TwoReadError::Unsupported);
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

    fn at_trig_name(&self) -> bool {
        ["sin", "cos", "tan", "sec", "csc", "cot"]
            .iter()
            .any(|name| self.word_at(name))
    }

    fn at_implicit_factor(&self) -> bool {
        self.peek().is_some_and(|c| matches!(c, 'x' | 'y' | '('))
            || self.at_pi()
            || self.at_trig_name()
            || self.word_at("sqrt")
    }

    fn expr(&mut self) -> Result<TwoExpr, TwoReadError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = TwoExpr::Add(Box::new(left), Box::new(right));
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = TwoExpr::Sub(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<TwoExpr, TwoReadError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = TwoExpr::Mul(Box::new(left), Box::new(right));
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = TwoExpr::Div(Box::new(left), Box::new(right));
                }
                _ if self.at_implicit_factor() => {
                    let right = self.unary()?;
                    self.bump()?;
                    left = TwoExpr::Mul(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<TwoExpr, TwoReadError> {
        self.deep += 1;
        if self.deep > MAX_TWO_DEPTH {
            self.deep -= 1;
            return Err(TwoReadError::Unsupported);
        }
        let out = self.unary_inner();
        self.deep -= 1;
        out
    }

    fn unary_inner(&mut self) -> Result<TwoExpr, TwoReadError> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.bump()?;
                Ok(TwoExpr::Neg(Box::new(self.unary()?)))
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Result<TwoExpr, TwoReadError> {
        let base = self.primary()?;
        self.space();
        if self.eat("^").is_some() {
            let by = self.exponent()?;
            self.bump()?;
            return Ok(TwoExpr::Pow(Box::new(base), by));
        }
        if self.peek().is_some_and(is_superscript) {
            let by = self.superscript()?;
            self.bump()?;
            return Ok(TwoExpr::Pow(Box::new(base), by));
        }
        Ok(base)
    }

    fn exponent(&mut self) -> Result<i32, TwoReadError> {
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
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(v as i64))
                .ok_or(TwoReadError::Unsupported)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(TwoReadError::Unsupported);
        }
        let next = self.peek();
        self.space();
        if paren {
            if self.eat(")").is_none() {
                return Err(TwoReadError::Unsupported);
            }
        } else if next.is_some_and(|c| c == '.' || c == '(' || c == '^' || c.is_alphabetic()) {
            return Err(TwoReadError::Unsupported);
        }
        i32::try_from(sign * n).map_err(|_| TwoReadError::Unsupported)
    }

    fn superscript(&mut self) -> Result<i32, TwoReadError> {
        let mut n = 0i64;
        let mut any = false;
        while let Some(v) = self.peek().and_then(superscript_digit) {
            n = n
                .checked_mul(10)
                .and_then(|n| n.checked_add(v as i64))
                .ok_or(TwoReadError::Unsupported)?;
            any = true;
            self.at += 1;
        }
        if !any {
            return Err(TwoReadError::Unsupported);
        }
        i32::try_from(n).map_err(|_| TwoReadError::Unsupported)
    }

    fn primary(&mut self) -> Result<TwoExpr, TwoReadError> {
        self.bump()?;
        self.space();
        if self.eat("(").is_some() {
            let out = self.expr()?;
            self.space();
            if self.eat(")").is_none() {
                return Err(match self.peek() {
                    Some(_) => TwoReadError::Form,
                    None => TwoReadError::Form,
                });
            }
            return Ok(out);
        }
        if self.keyword("sqrt") {
            return Ok(TwoExpr::Sqrt(Box::new(self.call_arg()?)));
        }
        if self.keyword("sin") {
            if self.inverse_marker() {
                return Err(TwoReadError::Unsupported);
            }
            return Ok(TwoExpr::Sin(Box::new(self.trig_arg()?)));
        }
        if self.keyword("cos") {
            if self.inverse_marker() {
                return Err(TwoReadError::Unsupported);
            }
            return Ok(TwoExpr::Cos(Box::new(self.trig_arg()?)));
        }
        if self.keyword("tan") {
            if self.inverse_marker() {
                return Err(TwoReadError::Unsupported);
            }
            return Ok(TwoExpr::Tan(Box::new(self.trig_arg()?)));
        }
        if self.keyword("sec") {
            return Ok(TwoExpr::Sec(Box::new(self.trig_arg()?)));
        }
        if self.keyword("csc") {
            return Ok(TwoExpr::Csc(Box::new(self.trig_arg()?)));
        }
        if self.keyword("cot") {
            return Ok(TwoExpr::Cot(Box::new(self.trig_arg()?)));
        }
        if self.keyword("pi") {
            return Ok(TwoExpr::Pi);
        }
        if self.eat("π").is_some() {
            return Ok(TwoExpr::Pi);
        }
        if self.eat("\\").is_some() {
            if self.keyword("pi") {
                return Ok(TwoExpr::Pi);
            }
            return Err(TwoReadError::Unsupported);
        }
        if self.eat("x").is_some() {
            return Ok(TwoExpr::X);
        }
        if self.eat("y").is_some() {
            return Ok(TwoExpr::Y);
        }
        if self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.') {
            return self.number();
        }
        Err(match self.peek() {
            Some(c) if c.is_alphabetic() => TwoReadError::Unsupported,
            Some(_) => TwoReadError::Form,
            None => TwoReadError::Form,
        })
    }

    /// The inverse-function marker after a trigonometric name, as in
    /// `sin^-1(`. Inverse values are the same-angle lane's bounded forms;
    /// this lane refuses them rather than guessing an argument.
    fn inverse_marker(&mut self) -> bool {
        self.space();
        let rest = &self.s[self.at..];
        let width = if rest.starts_with(&['⁻', '¹']) {
            2
        } else if rest.starts_with(&['^', '-', '1']) || rest.starts_with(&['^', '−', '1']) {
            3
        } else if rest.starts_with(&['^', '(', '-', '1', ')'])
            || rest.starts_with(&['^', '(', '−', '1', ')'])
        {
            5
        } else {
            return false;
        };
        self.at += width;
        true
    }

    fn trig_arg(&mut self) -> Result<TwoExpr, TwoReadError> {
        self.space();
        if self.eat("(").is_none() {
            return Err(TwoReadError::Form);
        }
        let value = self.expr()?;
        self.space();
        // A written angle unit is the same-angle lane's form; a degree or
        // radian suffix on a variable argument stays grey here.
        if self.peek() == Some('°') || self.word_at("deg") || self.word_at("rad") {
            return Err(TwoReadError::Unsupported);
        }
        if self.eat(")").is_none() {
            return Err(TwoReadError::Form);
        }
        Ok(value)
    }

    fn call_arg(&mut self) -> Result<TwoExpr, TwoReadError> {
        self.space();
        if self.eat("(").is_none() {
            return Err(TwoReadError::Form);
        }
        let out = self.expr()?;
        self.space();
        if self.eat(")").is_none() {
            return Err(TwoReadError::Form);
        }
        Ok(out)
    }

    fn number(&mut self) -> Result<TwoExpr, TwoReadError> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n
                        .checked_mul(10)
                        .and_then(|v| v.checked_add(c as i128 - '0' as i128))
                        .ok_or(TwoReadError::Overflow)?;
                    if dot {
                        d = d.checked_mul(10).ok_or(TwoReadError::Overflow)?;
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
            return Err(TwoReadError::Form);
        }
        Rational::new(n, d)
            .map(TwoExpr::Number)
            .ok_or(TwoReadError::Overflow)
    }
}

/// Whether `root` sits deeper than `limit`. Iterative, so measuring a deep
/// tree never recurses over it.
fn two_depth_over(root: &TwoExpr, limit: usize) -> bool {
    let mut stack = vec![(root, 1usize)];
    while let Some((node, depth)) = stack.pop() {
        if depth > limit {
            return true;
        }
        match node {
            TwoExpr::Neg(a)
            | TwoExpr::Pow(a, _)
            | TwoExpr::Sqrt(a)
            | TwoExpr::Sin(a)
            | TwoExpr::Cos(a)
            | TwoExpr::Tan(a)
            | TwoExpr::Sec(a)
            | TwoExpr::Csc(a)
            | TwoExpr::Cot(a) => stack.push((a, depth + 1)),
            TwoExpr::Add(a, b) | TwoExpr::Sub(a, b) | TwoExpr::Mul(a, b) | TwoExpr::Div(a, b) => {
                stack.push((a, depth + 1));
                stack.push((b, depth + 1));
            }
            TwoExpr::Number(_) | TwoExpr::X | TwoExpr::Y | TwoExpr::Pi => {}
        }
    }
    false
}

/// Reads one expression in `x` and `y`, or refuses it. A tree past the
/// depth bound stays grey, as in the same-angle trig walkers.
fn parse_two(text: &str) -> Result<TwoExpr, StepError> {
    let mut reader = TwoReader::new(text);
    reader.space();
    if reader.peek().is_none() {
        return Err(StepError::TrigForm);
    }
    let out = reader.expr().map_err(|error| match error {
        TwoReadError::Form => StepError::TrigForm,
        TwoReadError::Unsupported => StepError::UnsupportedTrig,
        TwoReadError::Overflow => StepError::Overflow,
    })?;
    reader.space();
    if reader.peek().is_some() {
        return Err(StepError::UnsupportedTrig);
    }
    if two_depth_over(&out, MAX_TWO_DEPTH) {
        return Err(StepError::UnsupportedTrig);
    }
    Ok(out)
}

/// The exact rational value of a constant two-angle expression, when it has
/// one. A square root, a variable and a trigonometric form have none here.
fn two_const_rational(expr: &TwoExpr) -> Option<Rational> {
    match expr {
        TwoExpr::Number(value) => Some(*value),
        TwoExpr::Neg(inner) => two_const_rational(inner)?.negated(),
        TwoExpr::Add(a, b) => two_const_rational(a)?.plus(two_const_rational(b)?),
        TwoExpr::Sub(a, b) => two_const_rational(a)?.minus(two_const_rational(b)?),
        TwoExpr::Mul(a, b) => two_const_rational(a)?.times(two_const_rational(b)?),
        TwoExpr::Div(a, b) => two_const_rational(a)?.over(two_const_rational(b)?),
        TwoExpr::Pow(base, by) => {
            let value = two_const_rational(base)?;
            if *by == 0 && value.is_zero() {
                return None;
            }
            value.pow(*by)
        }
        _ => None,
    }
}

/// Reads `ax*x + ay*y + ap*pi + ac` with exact rational coefficients. Every
/// other shape is refused; that is what keeps this lane bounded.
fn two_linear(expr: &TwoExpr) -> Option<(Rational, Rational, Rational, Rational)> {
    match expr {
        TwoExpr::Number(value) => Some((Rational::ZERO, Rational::ZERO, Rational::ZERO, *value)),
        TwoExpr::X => Some((
            Rational::ONE,
            Rational::ZERO,
            Rational::ZERO,
            Rational::ZERO,
        )),
        TwoExpr::Y => Some((
            Rational::ZERO,
            Rational::ONE,
            Rational::ZERO,
            Rational::ZERO,
        )),
        TwoExpr::Pi => Some((
            Rational::ZERO,
            Rational::ZERO,
            Rational::ONE,
            Rational::ZERO,
        )),
        TwoExpr::Neg(inner) => {
            let (ax, ay, ap, ac) = two_linear(inner)?;
            Some((ax.negated()?, ay.negated()?, ap.negated()?, ac.negated()?))
        }
        TwoExpr::Add(a, b) => {
            let (ax, ay, ap, ac) = two_linear(a)?;
            let (bx, by, bp, bc) = two_linear(b)?;
            Some((ax.plus(bx)?, ay.plus(by)?, ap.plus(bp)?, ac.plus(bc)?))
        }
        TwoExpr::Sub(a, b) => {
            let (ax, ay, ap, ac) = two_linear(a)?;
            let (bx, by, bp, bc) = two_linear(b)?;
            Some((ax.minus(bx)?, ay.minus(by)?, ap.minus(bp)?, ac.minus(bc)?))
        }
        TwoExpr::Mul(a, b) => {
            if let Some(k) = two_const_rational(a) {
                return scale_two_linear(two_linear(b)?, k);
            }
            if let Some(k) = two_const_rational(b) {
                return scale_two_linear(two_linear(a)?, k);
            }
            None
        }
        TwoExpr::Div(a, b) => {
            let k = two_const_rational(b)?;
            if k.is_zero() {
                return None;
            }
            scale_two_linear(two_linear(a)?, Rational::ONE.over(k)?)
        }
        TwoExpr::Pow(base, by) => match by {
            0 => {
                let (ax, ay, ap, ac) = two_linear(base)?;
                if !ax.is_zero() || !ay.is_zero() || (ap.is_zero() && ac.is_zero()) {
                    return None;
                }
                Some((
                    Rational::ZERO,
                    Rational::ZERO,
                    Rational::ZERO,
                    Rational::ONE,
                ))
            }
            1 => two_linear(base),
            _ => None,
        },
        _ => None,
    }
}

fn scale_two_linear(
    (ax, ay, ap, ac): (Rational, Rational, Rational, Rational),
    k: Rational,
) -> Option<(Rational, Rational, Rational, Rational)> {
    Some((ax.times(k)?, ay.times(k)?, ap.times(k)?, ac.times(k)?))
}

/// One supported trigonometric argument, classified for expansion.
enum TwoArg {
    /// A small multiple of `x` plus a special offset, as in the same-angle
    /// lane: `(multiple, offset in turns of pi)`.
    SingleX(i32, Rational),
    /// The same single-angle form read in `y`.
    SingleY(i32, Rational),
    /// `x + y` or `x - y` with unit coefficients, in either order and with
    /// either sign: whether each of `x` and `y` enters positively.
    Sum { pos_x: bool, pos_y: bool },
}

fn unit_multiple(value: Rational) -> Option<i32> {
    if value.denom() != 1 {
        return None;
    }
    let multiple = i32::try_from(value.numer()).ok()?;
    if multiple.unsigned_abs() > 3 {
        return None;
    }
    Some(multiple)
}

fn two_argument(arg: &TwoExpr) -> Result<TwoArg, StepError> {
    let (ax, ay, ap, ac) = two_linear(arg).ok_or(StepError::UnsupportedTrig)?;
    if !ac.is_zero() {
        return Err(StepError::UnsupportedTrig);
    }
    if ay.is_zero() {
        let multiple = unit_multiple(ax).ok_or(StepError::UnsupportedTrig)?;
        return Ok(TwoArg::SingleX(multiple, ap));
    }
    if ax.is_zero() {
        let multiple = unit_multiple(ay).ok_or(StepError::UnsupportedTrig)?;
        return Ok(TwoArg::SingleY(multiple, ap));
    }
    // Both angles are named: only a unit sum or difference, with no offset,
    // is expanded here. A multiple, a third angle and any other argument
    // stay grey.
    let unit = |value: Rational| value.denom() == 1 && (value.numer() == 1 || value.numer() == -1);
    if !ap.is_zero() || !unit(ax) || !unit(ay) {
        return Err(StepError::UnsupportedTrig);
    }
    Ok(TwoArg::Sum {
        pos_x: ax.numer() > 0,
        pos_y: ay.numer() > 0,
    })
}

/// A polynomial in `sin x`, `cos x`, `sin y` and `cos y`, reduced with
/// `cos² = 1 - sin²` for each angle separately, so every equivalent
/// polynomial has one canonical form: cosine exponents are only 0 or 1 and
/// the key is `(sin x power, sin y power, cos x power, cos y power)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TwoPoly {
    terms: BTreeMap<(u32, u32, u8, u8), Algebraic>,
}

impl TwoPoly {
    pub(super) fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    pub(super) fn one() -> Self {
        Self::constant(Algebraic::ONE)
    }

    pub(super) fn constant(value: Algebraic) -> Self {
        let mut out = Self::zero();
        if !value.is_zero() {
            out.terms.insert((0, 0, 0, 0), value);
        }
        out
    }

    fn atom(key: (u32, u32, u8, u8)) -> Self {
        let mut out = Self::zero();
        out.terms.insert(key, Algebraic::ONE);
        out
    }

    pub(super) fn sin_x() -> Self {
        Self::atom((1, 0, 0, 0))
    }

    pub(super) fn cos_x() -> Self {
        Self::atom((0, 0, 1, 0))
    }

    pub(super) fn sin_y() -> Self {
        Self::atom((0, 1, 0, 0))
    }

    pub(super) fn cos_y() -> Self {
        Self::atom((0, 0, 0, 1))
    }

    pub(super) fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub(super) fn is_constant(&self) -> bool {
        self.terms.keys().all(|key| *key == (0, 0, 0, 0))
    }

    fn add_term(&mut self, key: (u32, u32, u8, u8), value: Algebraic) -> Result<(), StepError> {
        if value.is_zero() {
            return Ok(());
        }
        if key.0 > MAX_TWO_TRIG_EXPONENT || key.1 > MAX_TWO_TRIG_EXPONENT {
            return Err(StepError::UnsupportedTrig);
        }
        let slot = self.terms.entry(key).or_insert(Algebraic::ZERO);
        *slot = slot.add(value).ok_or(StepError::Overflow)?;
        if slot.is_zero() {
            self.terms.remove(&key);
        } else if self.terms.len() > MAX_TWO_TRIG_TERMS {
            return Err(StepError::UnsupportedTrig);
        }
        Ok(())
    }

    /// Adds one monomial, reducing `cos²` to `1 - sin²` for each angle
    /// until both cosine exponents are 0 or 1.
    fn push_reduced(
        &mut self,
        sx: u32,
        sy: u32,
        cx: u32,
        cy: u32,
        value: Algebraic,
    ) -> Result<(), StepError> {
        if value.is_zero() {
            return Ok(());
        }
        if cx >= 2 {
            self.push_reduced(sx, sy, cx - 2, cy, value)?;
            let neg = value.neg().ok_or(StepError::Overflow)?;
            return self.push_reduced(sx + 2, sy, cx - 2, cy, neg);
        }
        if cy >= 2 {
            self.push_reduced(sx, sy, cx, cy - 2, value)?;
            let neg = value.neg().ok_or(StepError::Overflow)?;
            return self.push_reduced(sx, sy + 2, cx, cy - 2, neg);
        }
        self.add_term((sx, sy, cx as u8, cy as u8), value)
    }

    pub(super) fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (key, value) in &other.terms {
            out.add_term(*key, *value)?;
        }
        Ok(out)
    }

    pub(super) fn neg(&self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (key, value) in &self.terms {
            out.terms
                .insert(*key, value.neg().ok_or(StepError::Overflow)?);
        }
        Ok(out)
    }

    pub(super) fn sub(&self, other: &Self) -> Result<Self, StepError> {
        self.add(&other.neg()?)
    }

    pub(super) fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for ((ax, ay, acx, acy), av) in &self.terms {
            for ((bx, by, bcx, bcy), bv) in &other.terms {
                let value = av.mul(*bv).ok_or(StepError::Overflow)?;
                out.push_reduced(
                    ax + bx,
                    ay + by,
                    u32::from(*acx) + u32::from(*bcx),
                    u32::from(*acy) + u32::from(*bcy),
                    value,
                )?;
            }
        }
        Ok(out)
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

    /// Whether the two polynomials differ only by a nonzero constant
    /// factor, as `TrigPoly::proportional` decides for one angle.
    pub(super) fn proportional(&self, other: &Self) -> Result<bool, StepError> {
        let Some((key, mine)) = self.terms.iter().next() else {
            return Ok(other.is_zero());
        };
        let theirs = other.terms.get(key).copied().unwrap_or(Algebraic::ZERO);
        if theirs.is_zero() {
            return Ok(false);
        }
        let scale = theirs.div(*mine).ok_or(StepError::Overflow)?;
        for (key, value) in &self.terms {
            let want = scale.mul(*value).ok_or(StepError::Overflow)?;
            let got = other.terms.get(key).copied().unwrap_or(Algebraic::ZERO);
            if got != want {
                return Ok(false);
            }
        }
        for key in other.terms.keys() {
            if !self.terms.contains_key(key) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn evaluate(
        &self,
        at_x: TrigAngle,
        at_y: TrigAngle,
    ) -> Result<Algebraic, StepError> {
        let sin_x = sin_value(at_x.turns)?;
        let cos_x = cos_value(at_x.turns)?;
        let sin_y = sin_value(at_y.turns)?;
        let cos_y = cos_value(at_y.turns)?;
        let mut out = Algebraic::ZERO;
        for ((sx, sy, cx, cy), value) in &self.terms {
            let pow = |base: Algebraic, by: u32| -> Result<Algebraic, StepError> {
                base.pow(i32::try_from(by).map_err(|_| StepError::Overflow)?)
                    .ok_or(StepError::Overflow)
            };
            let term = value
                .mul(pow(sin_x, *sx)?)
                .ok_or(StepError::Overflow)?
                .mul(pow(sin_y, *sy)?)
                .ok_or(StepError::Overflow)?
                .mul(pow(cos_x, u32::from(*cx))?)
                .ok_or(StepError::Overflow)?
                .mul(pow(cos_y, u32::from(*cy))?)
                .ok_or(StepError::Overflow)?;
            out = out.add(term).ok_or(StepError::Overflow)?;
        }
        Ok(out)
    }
}

/// A rational function of `sin x`, `cos x`, `sin y` and `cos y`. Its
/// denominator carries the written domain, so cancelling a factor never
/// silently widens it, exactly as `RationalTrig` does for one angle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RationalTwo {
    numerator: TwoPoly,
    denominator: TwoPoly,
}

impl RationalTwo {
    fn one() -> Self {
        Self {
            numerator: TwoPoly::one(),
            denominator: TwoPoly::one(),
        }
    }

    fn constant(value: Algebraic) -> Self {
        Self {
            numerator: TwoPoly::constant(value),
            denominator: TwoPoly::one(),
        }
    }

    fn from_poly(poly: TwoPoly) -> Self {
        Self {
            numerator: poly,
            denominator: TwoPoly::one(),
        }
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        if self.denominator == other.denominator {
            return Ok(Self {
                numerator: self.numerator.add(&other.numerator)?,
                denominator: self.denominator.clone(),
            });
        }
        Ok(Self {
            numerator: self
                .numerator
                .mul(&other.denominator)?
                .add(&other.numerator.mul(&self.denominator)?)?,
            denominator: self.denominator.mul(&other.denominator)?,
        })
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        if self.denominator == other.denominator {
            return Ok(Self {
                numerator: self.numerator.sub(&other.numerator)?,
                denominator: self.denominator.clone(),
            });
        }
        Ok(Self {
            numerator: self
                .numerator
                .mul(&other.denominator)?
                .sub(&other.numerator.mul(&self.denominator)?)?,
            denominator: self.denominator.mul(&other.denominator)?,
        })
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self.numerator.mul(&other.numerator)?,
            denominator: self.denominator.mul(&other.denominator)?,
        })
    }

    fn div(&self, other: &Self) -> Result<Self, StepError> {
        if other.numerator.is_zero() {
            return Err(StepError::Undefined);
        }
        Ok(Self {
            numerator: self.numerator.mul(&other.denominator)?,
            denominator: self.denominator.mul(&other.numerator)?,
        })
    }

    fn neg(&self) -> Result<Self, StepError> {
        Ok(Self {
            numerator: self.numerator.neg()?,
            denominator: self.denominator.clone(),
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
        Ok(Self {
            numerator: self.denominator.pow(n)?.mul(&self.denominator)?,
            denominator: self.numerator.pow(n)?.mul(&self.denominator)?,
        })
    }

    fn value_at(&self, at_x: TrigAngle, at_y: TrigAngle) -> Result<Option<Algebraic>, StepError> {
        let denominator = self.denominator.evaluate(at_x, at_y)?;
        if denominator.is_zero() {
            return Ok(None);
        }
        let numerator = self.numerator.evaluate(at_x, at_y)?;
        Ok(Some(numerator.div(denominator).ok_or(StepError::Overflow)?))
    }

    fn has_exclusions(&self) -> bool {
        !self.denominator.is_constant()
    }
}

/// Embeds a same-angle polynomial `A(sin t) + cos t B(sin t)` into the
/// two-angle form, reading `t` as `x` or as `y`.
fn embed_single(poly: &TrigPoly, base_y: bool) -> TwoPoly {
    // The same-angle coefficients are already trimmed and capped, and the
    // keys cannot collide, so these insertions cannot overflow the caps.
    let mut out = TwoPoly::zero();
    for (power, value) in poly.a.iter().enumerate() {
        if value.is_zero() {
            continue;
        }
        let key = if base_y {
            (0, power as u32, 0, 0)
        } else {
            (power as u32, 0, 0, 0)
        };
        out.terms.insert(key, *value);
    }
    for (power, value) in poly.b.iter().enumerate() {
        if value.is_zero() {
            continue;
        }
        let key = if base_y {
            (0, power as u32, 0, 1)
        } else {
            (power as u32, 0, 1, 0)
        };
        out.terms.insert(key, *value);
    }
    out
}

/// The exact sine and cosine of one supported argument as two-angle
/// polynomials. A sum or difference atom is expanded with the exact sum
/// rules; a single angle reuses the same-angle expansion.
fn sin_cos_two(arg: &TwoExpr) -> Result<(TwoPoly, TwoPoly), StepError> {
    match two_argument(arg)? {
        TwoArg::SingleX(multiple, offset) => {
            let (sin, cos) = sin_cos_m(multiple, offset)?;
            Ok((embed_single(&sin, false), embed_single(&cos, false)))
        }
        TwoArg::SingleY(multiple, offset) => {
            let (sin, cos) = sin_cos_m(multiple, offset)?;
            Ok((embed_single(&sin, true), embed_single(&cos, true)))
        }
        TwoArg::Sum { pos_x, pos_y } => {
            let sin_x = if pos_x {
                TwoPoly::sin_x()
            } else {
                TwoPoly::sin_x().neg()?
            };
            let cos_x = TwoPoly::cos_x();
            let sin_y = if pos_y {
                TwoPoly::sin_y()
            } else {
                TwoPoly::sin_y().neg()?
            };
            let cos_y = TwoPoly::cos_y();
            let sin = sin_x.mul(&cos_y)?.add(&cos_x.mul(&sin_y)?)?;
            let cos = cos_x.mul(&cos_y)?.sub(&sin_x.mul(&sin_y)?)?;
            Ok((sin, cos))
        }
    }
}

/// Rewrites a parsed two-angle expression as an exact rational function of
/// the four symbols. A bare `x`, `y` or `pi` outside a trigonometric
/// argument is refused: mixing a polynomial term into the identity stays
/// grey, as in the same-angle lane.
fn two_rational(expr: &TwoExpr) -> Result<RationalTwo, StepError> {
    match expr {
        TwoExpr::Number(value) => Ok(RationalTwo::constant(Algebraic::from_rat(*value))),
        TwoExpr::X | TwoExpr::Y | TwoExpr::Pi => Err(StepError::UnsupportedTrig),
        TwoExpr::Neg(inner) => two_rational(inner)?.neg(),
        TwoExpr::Add(a, b) => two_rational(a)?.add(&two_rational(b)?),
        TwoExpr::Sub(a, b) => two_rational(a)?.sub(&two_rational(b)?),
        TwoExpr::Mul(a, b) => two_rational(a)?.mul(&two_rational(b)?),
        TwoExpr::Div(a, b) => two_rational(a)?.div(&two_rational(b)?),
        TwoExpr::Pow(base, by) => two_rational(base)?.pow(*by),
        TwoExpr::Sqrt(inner) => {
            let radicand = two_const_rational(inner).ok_or(StepError::UnsupportedTrig)?;
            let value = Algebraic::sqrt_rational(radicand).ok_or(StepError::UnsupportedTrig)?;
            Ok(RationalTwo::constant(value))
        }
        TwoExpr::Sin(arg) => Ok(RationalTwo::from_poly(sin_cos_two(arg)?.0)),
        TwoExpr::Cos(arg) => Ok(RationalTwo::from_poly(sin_cos_two(arg)?.1)),
        TwoExpr::Tan(arg) => {
            let (sin, cos) = sin_cos_two(arg)?;
            RationalTwo::from_poly(sin).div(&RationalTwo::from_poly(cos))
        }
        TwoExpr::Sec(arg) => {
            let cos = RationalTwo::from_poly(sin_cos_two(arg)?.1);
            RationalTwo::one().div(&cos)
        }
        TwoExpr::Csc(arg) => {
            let sin = RationalTwo::from_poly(sin_cos_two(arg)?.0);
            RationalTwo::one().div(&sin)
        }
        TwoExpr::Cot(arg) => {
            let (sin, cos) = sin_cos_two(arg)?;
            RationalTwo::from_poly(cos).div(&RationalTwo::from_poly(sin))
        }
    }
}

/// Checks one two-angle trigonometric identity claim. The gating, proof,
/// domain and witness rules mirror the same-angle lane in `trig_claim`,
/// with an exact pair of special angles as the witness; a false identity
/// with no such pair stays grey (`UnprovenTrig`), never red on appearance.
pub(super) fn two_angle_claim(input: &str) -> Result<TrigCheck, StepError> {
    let (left_text, right_text) = split_exact_equality(input).ok_or(StepError::TrigForm)?;
    let left_expr = parse_two(left_text)?;
    let right_expr = parse_two(right_text)?;
    if !left_expr.contains_trig() && !right_expr.contains_trig() {
        return Err(StepError::UnsupportedTrig);
    }
    let left_terms = two_top_terms(&left_expr);
    let right_terms = two_top_terms(&right_expr);
    let left = two_rational(&left_expr)?;
    let right = two_rational(&right_expr)?;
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
    for at_x in trig_witness_angles() {
        for at_y in trig_witness_angles() {
            let left_value = left.value_at(at_x, at_y)?;
            let right_value = right.value_at(at_x, at_y)?;
            match (left_value, right_value) {
                (Some(a), Some(b)) if a != b => {
                    return Ok(TrigCheck::Wrong {
                        evidence: TrigEvidence::IdentityPair(Box::new(TrigPairEvidence {
                            at_x,
                            at_y,
                            left: a,
                            right: b,
                        })),
                    });
                }
                (Some(a), None) if domain_witness.is_none() => {
                    domain_witness = Some((at_x, at_y, Some(a), None));
                }
                (None, Some(b)) if domain_witness.is_none() => {
                    domain_witness = Some((at_x, at_y, None, Some(b)));
                }
                _ => {}
            }
        }
    }
    if let Some((at_x, at_y, left_value, right_value)) = domain_witness {
        let evidence = TrigEvidence::DomainPair(Box::new(TrigPairDomain {
            at_x,
            at_y,
            left: left_value,
            right: right_value,
        }));
        // Proven equal on the common domain, with an exact pair where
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
