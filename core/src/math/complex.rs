//! Exact complex arithmetic over the rationals: single equality claims in
//! `Q(i)`, each side read as `a + bi` with rational parts and judged on its
//! own exact value, like the constant claims in `constants.rs`. The shared
//! parser keeps refusing `i`, so no existing lane changes meaning: this
//! module carries its own bounded reader and only claims a line when `i`
//! carries a coefficient, a power, a product or a division, as in `2i`,
//! `i^2` and `1/i`. A bare `i`, an index, a function name, a subscript and
//! an `i` beside another variable stay with their own lanes and stay grey
//! here. Modulus and argument spellings are claimed only to refuse them by
//! name. Nothing is ever approximated and no float is evidence.

use super::*;

/// The largest written power magnitude this slice reads.
const MAX_EXPONENT: i64 = 64;

/// Deepest nesting one side may build, as in the shared parser's guard.
const MAX_DEPTH: usize = 64;

/// One exact complex value with rational parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Complex {
    re: Rational,
    im: Rational,
}

impl Complex {
    const ONE: Complex = Complex {
        re: Rational::ONE,
        im: Rational::ZERO,
    };

    fn is_zero(self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    fn negated(self) -> Option<Self> {
        Some(Complex {
            re: self.re.negated()?,
            im: self.im.negated()?,
        })
    }

    fn add(self, other: Self) -> Option<Self> {
        Some(Complex {
            re: self.re.plus(other.re)?,
            im: self.im.plus(other.im)?,
        })
    }

    fn sub(self, other: Self) -> Option<Self> {
        Some(Complex {
            re: self.re.minus(other.re)?,
            im: self.im.minus(other.im)?,
        })
    }

    fn mul(self, other: Self) -> Option<Self> {
        Some(Complex {
            re: self.re.times(other.re)?.minus(self.im.times(other.im)?)?,
            im: self.re.times(other.im)?.plus(self.im.times(other.re)?)?,
        })
    }

    fn div(self, other: Self) -> Option<Self> {
        let norm = other.re.times(other.re)?.plus(other.im.times(other.im)?)?;
        if norm.is_zero() {
            return None;
        }
        Some(Complex {
            re: self
                .re
                .times(other.re)?
                .plus(self.im.times(other.im)?)?
                .over(norm)?,
            im: self
                .im
                .times(other.re)?
                .minus(self.re.times(other.im)?)?
                .over(norm)?,
        })
    }

    fn pow_int(self, by: i64) -> Option<Self> {
        if by == 0 {
            return if self.is_zero() {
                None
            } else {
                Some(Complex::ONE)
            };
        }
        let mut magnitude = by.unsigned_abs();
        let mut base = self;
        let mut out = Complex::ONE;
        while magnitude > 0 {
            if magnitude & 1 == 1 {
                out = out.mul(base)?;
            }
            magnitude >>= 1;
            if magnitude > 0 {
                base = base.mul(base)?;
            }
        }
        if by < 0 {
            Complex::ONE.div(out)
        } else {
            Some(out)
        }
    }

    /// The canonical exact text, such as `4+6i`, `-i` or `1/2i`.
    fn text(self) -> String {
        if self.im.is_zero() {
            return rational_text(self.re);
        }
        if self.re.is_zero() {
            return imaginary_text(self.im);
        }
        let (sign, magnitude) = if self.im.numer() < 0 {
            (" - ", self.im.negated().unwrap_or(self.im))
        } else {
            (" + ", self.im)
        };
        format!(
            "{}{}{}",
            rational_text(self.re),
            sign,
            imaginary_text(magnitude)
        )
    }
}

/// One imaginary coefficient in canonical text: `i`, `-i`, `2i`.
fn imaginary_text(coefficient: Rational) -> String {
    if coefficient == Rational::ONE {
        "i".to_string()
    } else if coefficient == Rational::from_int(-1) {
        "-i".to_string()
    } else {
        format!("{}i", rational_text(coefficient))
    }
}

/// One read side: its exact value and how its `i` is used. `product_i`
/// marks an `i` carrying a coefficient, a power, a product or a division;
/// only such a side makes the line a complex claim, so a bare `i` keeps
/// every meaning it had before this lane existed.
#[derive(Clone, Copy, Debug)]
struct Val {
    value: Complex,
    uses_i: bool,
    product_i: bool,
}

impl Val {
    fn number(value: Rational) -> Self {
        Val {
            value: Complex {
                re: value,
                im: Rational::ZERO,
            },
            uses_i: false,
            product_i: false,
        }
    }

    fn imaginary_unit() -> Self {
        Val {
            value: Complex {
                re: Rational::ZERO,
                im: Rational::ONE,
            },
            uses_i: true,
            product_i: false,
        }
    }

    fn joined(self, other: Self) -> Self {
        Val {
            value: self.value,
            uses_i: self.uses_i || other.uses_i,
            product_i: self.product_i || other.product_i,
        }
    }
}

/// Whether a paragraph is an exact complex-arithmetic claim, valid or not.
/// A judged claim parses on both sides with an `i` in a product, power or
/// division position; a modulus or argument spelling with an `i` is also
/// claimed, so this lane refuses it by name instead of leaving it to a
/// lane that would read the bars or the name some other way.
pub fn is_claim(input: &str) -> bool {
    if input.trim().len() > MAX_LINE_BYTES {
        return false;
    }
    let Some((left, right)) = split_exact_equality(input) else {
        return false;
    };
    if let (Some(left), Some(right)) = (parse_side(left), parse_side(right)) {
        return left.product_i || right.product_i;
    }
    refused_shape(input)
}

/// A modulus or argument spelling beside an `i`: claimed here only so the
/// lane can refuse it by name. No exact modulus or argument is represented.
fn refused_shape(input: &str) -> bool {
    let chars: Vec<char> = input.chars().collect();
    has_standalone_i(&chars) && refused_tail(&chars)
}

fn refused_tail(chars: &[char]) -> bool {
    if chars.contains(&'|') {
        return true;
    }
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word == "arg" || word == "conj" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    return true;
                }
            }
            continue;
        }
        at += 1;
    }
    false
}

fn has_standalone_i(chars: &[char]) -> bool {
    chars.iter().enumerate().any(|(at, c)| {
        *c == 'i'
            && chars
                .get(at.wrapping_sub(1))
                .is_none_or(|prev| !prev.is_alphabetic())
            && chars
                .get(at + 1)
                .is_none_or(|next| !next.is_ascii_alphanumeric())
    })
}

/// Judges one exact complex claim on its own two exact values. A claim
/// outside the bounded slice is grey by name, never a guess.
pub fn claim(line: &str) -> Step {
    let unsupported = || Step::Unsupported(StepError::UnsupportedComplex);
    let Some((left, right)) = split_exact_equality(line) else {
        return unsupported();
    };
    let (Some(left), Some(right)) = (parse_side(left), parse_side(right)) else {
        return unsupported();
    };
    if !left.product_i && !right.product_i {
        return unsupported();
    }
    if left.value == right.value {
        return Step::Right;
    }
    Step::Wrong {
        counterexample: Counterexample::quadratic(AlgebraicEvidence::ConstantValues {
            left: left.value.text(),
            right: right.value.text(),
        }),
    }
}

/// Reads one whole side, or refuses it. Refusal covers unknown letters,
/// brackets, bars, division by `0 + 0i`, overflow and excess depth alike;
/// the caller turns every refusal into the same named grey.
fn parse_side(text: &str) -> Option<Val> {
    let mut parser = Parser {
        s: text.chars().collect(),
        at: 0,
        depth: 0,
    };
    let out = parser.expr()?;
    parser.space();
    if parser.at != parser.s.len() {
        return None;
    }
    Some(out)
}

struct Parser {
    s: Vec<char>,
    at: usize,
    depth: usize,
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

    fn expr(&mut self) -> Option<Val> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    let right = self.term()?;
                    left = Val {
                        value: left.value.add(right.value)?,
                        ..left.joined(right)
                    };
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    let right = self.term()?;
                    left = Val {
                        value: left.value.sub(right.value)?,
                        ..left.joined(right)
                    };
                }
                _ => return Some(left),
            }
        }
    }

    fn term(&mut self) -> Option<Val> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    left = product(left, right)?;
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    left = quotient(left, right)?;
                }
                _ if self.at_implicit_factor() => {
                    let right = self.unary()?;
                    left = product(left, right)?;
                }
                _ => return Some(left),
            }
        }
    }

    /// Implicit multiplication only where it stays unambiguous: `2i`,
    /// `2(1+i)`, `(1+i)(1-i)`. An `i` directly before a bracket is refused
    /// in `primary`, so `i(2)` keeps its function-call shape elsewhere.
    fn at_implicit_factor(&self) -> bool {
        match self.peek() {
            Some('(') => true,
            Some('i') => self.standalone_i_at(self.at),
            _ => false,
        }
    }

    fn standalone_i_at(&self, at: usize) -> bool {
        self.s.get(at) == Some(&'i')
            && self
                .s
                .get(at + 1)
                .is_none_or(|next| !next.is_ascii_alphanumeric())
    }

    fn unary(&mut self) -> Option<Val> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.depth -= 1;
            return None;
        }
        let out = self.unary_inner();
        self.depth -= 1;
        out
    }

    fn unary_inner(&mut self) -> Option<Val> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                let inner = self.unary()?;
                Some(Val {
                    value: inner.value.negated()?,
                    ..inner
                })
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Option<Val> {
        let base = self.primary()?;
        self.space();
        let by = if self.peek() == Some('^') {
            self.at += 1;
            self.exponent()?
        } else if self.peek().is_some_and(is_superscript) {
            self.superscript_exponent()?
        } else {
            return Some(base);
        };
        if !(-MAX_EXPONENT..=MAX_EXPONENT).contains(&by) {
            return None;
        }
        Some(Val {
            value: base.value.pow_int(by)?,
            uses_i: base.uses_i,
            product_i: base.uses_i || base.product_i,
        })
    }

    /// One integer exponent: `2`, `-1`, `(-1)` or `(2)`. A variable or
    /// fractional exponent is outside this slice.
    fn exponent(&mut self) -> Option<i64> {
        self.space();
        let parenthesized = self.peek() == Some('(');
        if parenthesized {
            self.at += 1;
            self.space();
        }
        let negative = if self.peek() == Some('-') || self.peek() == Some('−') {
            self.at += 1;
            true
        } else if self.peek() == Some('+') {
            self.at += 1;
            false
        } else {
            false
        };
        self.space();
        let mut value: i64 = 0;
        let mut digits = 0;
        while let Some(c) = self.peek().filter(|c| c.is_ascii_digit()) {
            value = value
                .checked_mul(10)?
                .checked_add(i64::from(c.to_digit(10)?))?;
            digits += 1;
            self.at += 1;
        }
        if digits == 0 {
            return None;
        }
        if parenthesized {
            self.space();
            if self.peek() != Some(')') {
                return None;
            }
            self.at += 1;
        }
        Some(if negative { -value } else { value })
    }

    fn superscript_exponent(&mut self) -> Option<i64> {
        let negative = if self.peek() == Some('⁻') {
            self.at += 1;
            true
        } else {
            false
        };
        let mut value: i64 = 0;
        let mut digits = 0;
        while let Some(c) = self.peek().filter(|c| is_superscript_digit(*c)) {
            value = value
                .checked_mul(10)?
                .checked_add(i64::from(superscript_digit(c)?.to_digit(10)?))?;
            digits += 1;
            self.at += 1;
        }
        if digits == 0 {
            return None;
        }
        Some(if negative { -value } else { value })
    }

    fn primary(&mut self) -> Option<Val> {
        self.space();
        if self.peek() == Some('(') {
            self.at += 1;
            let out = self.expr()?;
            self.space();
            if self.peek() != Some(')') {
                return None;
            }
            self.at += 1;
            return Some(out);
        }
        if self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.') {
            return self.number().map(Val::number);
        }
        if self.standalone_i_at(self.at) {
            self.at += 1;
            self.space();
            if self.peek() == Some('(') {
                return None;
            }
            return Some(Val::imaginary_unit());
        }
        None
    }

    /// One exact decimal as a rational: `3`, `0.25`, `.5`. Never a float.
    fn number(&mut self) -> Option<Rational> {
        let mut numerator: i128 = 0;
        let mut digits = 0usize;
        while let Some(c) = self.peek().filter(|c| c.is_ascii_digit()) {
            numerator = numerator
                .checked_mul(10)?
                .checked_add(i128::from(c.to_digit(10)?))?;
            digits += 1;
            self.at += 1;
        }
        let mut denominator: i128 = 1;
        if self.peek() == Some('.') {
            self.at += 1;
            while let Some(c) = self.peek().filter(|c| c.is_ascii_digit()) {
                numerator = numerator
                    .checked_mul(10)?
                    .checked_add(i128::from(c.to_digit(10)?))?;
                denominator = denominator.checked_mul(10)?;
                digits += 1;
                self.at += 1;
            }
        }
        if digits == 0 {
            return None;
        }
        Rational::new(numerator, denominator)
    }
}

fn product(left: Val, right: Val) -> Option<Val> {
    Some(Val {
        value: left.value.mul(right.value)?,
        uses_i: left.uses_i || right.uses_i,
        product_i: left.product_i || right.product_i || left.uses_i || right.uses_i,
    })
}

fn quotient(left: Val, right: Val) -> Option<Val> {
    Some(Val {
        value: left.value.div(right.value)?,
        uses_i: left.uses_i || right.uses_i,
        product_i: left.product_i || right.product_i || left.uses_i || right.uses_i,
    })
}

fn is_superscript(c: char) -> bool {
    is_superscript_digit(c) || c == '⁻'
}

fn is_superscript_digit(c: char) -> bool {
    superscript_digit(c).is_some()
}

fn superscript_digit(c: char) -> Option<char> {
    match c {
        '⁰' => Some('0'),
        '¹' => Some('1'),
        '²' => Some('2'),
        '³' => Some('3'),
        '⁴' => Some('4'),
        '⁵' => Some('5'),
        '⁶' => Some('6'),
        '⁷' => Some('7'),
        '⁸' => Some('8'),
        '⁹' => Some('9'),
        _ => None,
    }
}
