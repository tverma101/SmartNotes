use super::*;

/// Parenthesis nesting past this refuses the claim, as in the shared parser.
const MAX_DEPTH: u8 = 64;

/// Exact quantities. A unit is a rational scale against the base units metre,
/// kilogram and second; no value is ever a float. The allowlist is deliberately
/// small, and every other unit is refused rather than guessed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Dimensions {
    length: i32,
    mass: i32,
    time: i32,
}

impl Dimensions {
    const NONE: Dimensions = Dimensions {
        length: 0,
        mass: 0,
        time: 0,
    };

    fn length(power: i32) -> Self {
        Dimensions {
            length: power,
            mass: 0,
            time: 0,
        }
    }

    fn mass(power: i32) -> Self {
        Dimensions {
            length: 0,
            mass: power,
            time: 0,
        }
    }

    fn time(power: i32) -> Self {
        Dimensions {
            length: 0,
            mass: 0,
            time: power,
        }
    }

    fn add(self, other: Self) -> Option<Self> {
        Some(Dimensions {
            length: self.length.checked_add(other.length)?,
            mass: self.mass.checked_add(other.mass)?,
            time: self.time.checked_add(other.time)?,
        })
    }

    fn sub(self, other: Self) -> Option<Self> {
        Some(Dimensions {
            length: self.length.checked_sub(other.length)?,
            mass: self.mass.checked_sub(other.mass)?,
            time: self.time.checked_sub(other.time)?,
        })
    }

    fn scale(self, by: i32) -> Option<Self> {
        Some(Dimensions {
            length: self.length.checked_mul(by)?,
            mass: self.mass.checked_mul(by)?,
            time: self.time.checked_mul(by)?,
        })
    }

    fn display(self) -> String {
        let mut numerator = Vec::new();
        let mut denominator = Vec::new();
        let parts = [(self.length, "m"), (self.mass, "kg"), (self.time, "s")];
        for (power, name) in parts {
            if power > 0 {
                numerator.push(if power == 1 {
                    name.to_string()
                } else {
                    format!("{name}^{power}")
                });
            } else if power < 0 {
                denominator.push(if power == -1 {
                    name.to_string()
                } else {
                    format!("{name}^{}", -power)
                });
            }
        }
        match (numerator.is_empty(), denominator.is_empty()) {
            (true, true) => String::new(),
            (false, true) => numerator.join("·"),
            (true, false) => format!("1/{}", denominator.join("·")),
            (false, false) => format!("{}/{}", numerator.join("·"), denominator.join("·")),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Quantity {
    value: Rational,
    dimensions: Dimensions,
}

impl Quantity {
    fn scalar(value: Rational) -> Self {
        Quantity {
            value,
            dimensions: Dimensions::NONE,
        }
    }

    fn unit(scale: Rational, dimensions: Dimensions) -> Self {
        Quantity {
            value: scale,
            dimensions,
        }
    }

    fn display(self) -> String {
        let dimensions = self.dimensions.display();
        if dimensions.is_empty() {
            rational_text(self.value)
        } else {
            format!("{} {dimensions}", rational_text(self.value))
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Unit {
    scale: Rational,
    dimensions: Dimensions,
}

/// Exact metric and US-customary units. Prefixes are explicit names, not a
/// general prefix parser, because `ms` and `MPa` would otherwise be ambiguous
/// or unsupported.
///
/// Customary factors are exact rationals from their definitions:
/// 1 in = 2.54 cm, 1 ft = 12 in, 1 yd = 3 ft, 1 mi = 5280 ft,
/// 1 lb = 0.45359237 kg, 1 oz = 1/16 lb, 1 gal = 231 in^3,
/// 1 qt = 1/4 gal, 1 pt = 1/8 gal, 1 cup = 1/16 gal and
/// 1 fl oz = 1/128 gal = 29.5735295625 mL. Sources: NIST Handbook 44
/// Appendix C (US customary tables) and the 1959 yard and pound agreement.
fn unit(name: &str) -> Option<Unit> {
    let one = Rational::ONE;
    let (scale, dimensions) = match name {
        "m" => (one, Dimensions::length(1)),
        "cm" => (Rational::new(1, 100)?, Dimensions::length(1)),
        "mm" => (Rational::new(1, 1_000)?, Dimensions::length(1)),
        "km" => (Rational::from_int(1_000), Dimensions::length(1)),
        "in" | "inch" | "inches" => (Rational::new(127, 5_000)?, Dimensions::length(1)),
        "ft" | "foot" | "feet" => (Rational::new(381, 1_250)?, Dimensions::length(1)),
        "yd" | "yard" | "yards" => (Rational::new(1_143, 1_250)?, Dimensions::length(1)),
        "mi" | "mile" | "miles" => (Rational::new(201_168, 125)?, Dimensions::length(1)),
        "s" => (one, Dimensions::time(1)),
        "min" => (Rational::from_int(60), Dimensions::time(1)),
        "h" => (Rational::from_int(3_600), Dimensions::time(1)),
        "g" => (Rational::new(1, 1_000)?, Dimensions::mass(1)),
        "kg" => (one, Dimensions::mass(1)),
        "lb" | "lbs" | "pound" | "pounds" => {
            (Rational::new(45_359_237, 100_000_000)?, Dimensions::mass(1))
        }
        "oz" | "ounce" | "ounces" => (
            Rational::new(45_359_237, 1_600_000_000)?,
            Dimensions::mass(1),
        ),
        "L" => (Rational::new(1, 1_000)?, Dimensions::length(3)),
        "mL" => (Rational::new(1, 1_000_000)?, Dimensions::length(3)),
        "gal" | "gallon" | "gallons" => (
            Rational::new(473_176_473, 125_000_000_000)?,
            Dimensions::length(3),
        ),
        "qt" | "quart" | "quarts" => (
            Rational::new(473_176_473, 500_000_000_000)?,
            Dimensions::length(3),
        ),
        "pt" | "pint" | "pints" => (
            Rational::new(473_176_473, 1_000_000_000_000)?,
            Dimensions::length(3),
        ),
        "cup" | "cups" => (
            Rational::new(473_176_473, 2_000_000_000_000)?,
            Dimensions::length(3),
        ),
        "fl oz" | "floz" | "fluid ounce" | "fluid ounces" => (
            Rational::new(473_176_473, 16_000_000_000_000)?,
            Dimensions::length(3),
        ),
        _ => return None,
    };
    Some(Unit { scale, dimensions })
}

/// Temperature units are affine, not scale-only, so they are checked by
/// `temperature_claim` instead of the dimensional arithmetic above.
fn is_temperature(name: &str) -> bool {
    matches!(name, "°C" | "°F" | "K")
}

fn known_unit(name: &str) -> bool {
    unit(name).is_some() || is_temperature(name)
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Number(Rational),
    Word(String),
    Plus,
    Minus,
    Times,
    /// A bar, and whether it has a space beside it, as in `10 / 2 s`.
    Divide { spaced: bool },
    Caret,
    Open,
    Close,
}

/// Why a written quantity could not be evaluated. A concrete dimension
/// mismatch is carried as two exact quantities so it can become red evidence;
/// everything else is a grey refusal.
#[derive(Clone, Debug)]
enum Fault {
    Step(StepError),
    Mismatch(Quantity, Quantity),
}

impl From<StepError> for Fault {
    fn from(error: StepError) -> Self {
        Fault::Step(error)
    }
}

fn form() -> Fault {
    Fault::Step(StepError::UnitForm)
}

fn overflow() -> Fault {
    Fault::Step(StepError::Overflow)
}

fn unsupported_unit() -> Fault {
    Fault::Step(StepError::UnsupportedUnit)
}

fn undefined() -> Fault {
    Fault::Step(StepError::Undefined)
}

fn lex(text: &str) -> Result<Vec<Token>, Fault> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        if c.is_whitespace() {
            at += 1;
            continue;
        }
        if c.is_ascii_digit() || c == '.' {
            let start = at;
            let mut dot = false;
            while at < chars.len() {
                let c = chars[at];
                if c.is_ascii_digit() {
                    at += 1;
                } else if c == '.' && !dot {
                    dot = true;
                    at += 1;
                } else {
                    break;
                }
            }
            let number: String = chars[start..at].iter().collect();
            out.push(Token::Number(parse_decimal(&number)?));
            continue;
        }
        if c.is_ascii_alphabetic() || c == '°' {
            let start = at;
            if c == '°' {
                at += 1;
                if at >= chars.len() || !chars[at].is_ascii_alphabetic() {
                    return Err(form());
                }
            }
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            // `fl oz` and `fluid ounce(s)` are one unit, not two factors.
            if let Some(Token::Word(previous)) = out.last_mut() {
                if matches!(
                    (previous.as_str(), word.as_str()),
                    ("fl", "oz") | ("fluid", "ounce" | "ounces")
                ) {
                    *previous = "fl oz".to_string();
                    continue;
                }
            }
            out.push(Token::Word(word));
            continue;
        }
        let token = match c {
            '+' => Token::Plus,
            '-' | '−' | '–' => Token::Minus,
            '*' | '×' | '·' => Token::Times,
            '/' | '÷' => {
                let spaced = [at.checked_sub(1), Some(at + 1)].into_iter().flatten().any(|at| chars.get(at).is_some_and(|c| c.is_whitespace()));
                Token::Divide { spaced: spaced || c == '÷' }
            }
            '^' => Token::Caret,
            '(' => Token::Open,
            ')' => Token::Close,
            _ => return Err(form()),
        };
        out.push(token);
        at += 1;
    }
    if out.is_empty() {
        return Err(form());
    }
    Ok(out)
}

fn parse_decimal(text: &str) -> Result<Rational, Fault> {
    let mut whole = 0i128;
    let mut fraction = 0i128;
    let mut scale = 1i128;
    let mut after_dot = false;
    let mut digits = 0;
    for c in text.chars() {
        if c == '.' {
            if after_dot {
                return Err(form());
            }
            after_dot = true;
            continue;
        }
        let digit = c.to_digit(10).ok_or_else(form)? as i128;
        digits += 1;
        if after_dot {
            fraction = fraction.checked_mul(10).ok_or_else(overflow)?;
            fraction = fraction.checked_add(digit).ok_or_else(overflow)?;
            scale = scale.checked_mul(10).ok_or_else(overflow)?;
        } else {
            whole = whole.checked_mul(10).ok_or_else(overflow)?;
            whole = whole.checked_add(digit).ok_or_else(overflow)?;
        }
    }
    if digits == 0 {
        return Err(form());
    }
    let numerator = whole
        .checked_mul(scale)
        .and_then(|value| value.checked_add(fraction))
        .ok_or_else(overflow)?;
    Rational::new(numerator, scale).ok_or_else(overflow)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    deep: u8,
    /// Which fractions before a unit, one bit each, are read as a number over
    /// a quantity: `10 / 2 s` as ten over two seconds. The rest are read
    /// whole, so that `1/2 h` is half an hour.
    over: usize,
    /// Whether each such fraction so far has a space beside its bar.
    fractions: Vec<bool>,
    /// Whether one with a space stands beside another unit, as in
    /// `10 m * 6 / 2 s`. Its bar may go under all that is before it.
    long: bool,
}

impl Parser {
    fn new(tokens: Vec<Token>, over: usize) -> Self {
        Parser { tokens, at: 0, deep: 0, over, fractions: Vec::new(), long: false }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn take(&mut self) -> Option<Token> {
        let token = self.tokens.get(self.at).cloned()?;
        self.at += 1;
        Some(token)
    }

    fn parse(&mut self) -> Result<Quantity, Fault> {
        let value = self.expr()?;
        if self.peek().is_some() {
            return Err(form());
        }
        Ok(value)
    }

    fn expr(&mut self) -> Result<Quantity, Fault> {
        let mut left = self.term()?;
        loop {
            match self.peek() {
                Some(Token::Plus) => {
                    self.at += 1;
                    left = add(left, self.term()?)?;
                }
                Some(Token::Minus) => {
                    self.at += 1;
                    left = sub(left, self.term()?)?;
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<Quantity, Fault> {
        let words = |tokens: &[Token]| tokens.iter().filter(|token| matches!(token, Token::Word(_))).count();
        let start = self.at;
        let mut last = start;
        let mut left = self.factor()?;
        let mut spaced = Vec::new();
        loop {
            let from = std::mem::replace(&mut last, self.at + 1);
            match self.peek().cloned() {
                Some(Token::Times) => {
                    self.at += 1;
                    left = mul(left, self.factor()?)?;
                }
                Some(Token::Divide { spaced: wide }) => {
                    let fraction = words(&self.tokens[from..self.at]) == 0
                        && matches!(self.tokens[self.at + 1..], [Token::Number(_), Token::Word(_), ..]);
                    self.at += 1;
                    if !fraction {
                        left = div(left, self.factor()?)?;
                        continue;
                    }
                    // `60 km / 1/2 h` can be over one or over a half.
                    if from > start && matches!(self.tokens[from - 1], Token::Divide { .. }) {
                        return Err(form());
                    }
                    let over = (self.over >> self.fractions.len()) & 1 == 1;
                    self.fractions.push(wide);
                    let unit = self.at + 1;
                    left = if over {
                        div(left, self.factor()?)?
                    } else {
                        let Some(Token::Number(below)) = self.take() else { return Err(form()) };
                        mul(div(left, Quantity::scalar(below))?, self.unit_expr()?)?
                    };
                    if wide {
                        spaced.push(words(&self.tokens[unit..self.at]));
                    }
                }
                // A unit after a parenthesized quantity is implicit
                // multiplication: `2(3 m)` and `2^2 m` both stay readable.
                Some(Token::Word(_) | Token::Open) => {
                    last = self.at;
                    left = mul(left, self.factor()?)?;
                }
                _ => {
                    let all = words(&self.tokens[start..self.at]);
                    self.long |= spaced.iter().any(|own| all > *own);
                    return Ok(left);
                }
            }
        }
    }

    fn factor(&mut self) -> Result<Quantity, Fault> {
        let sign = match self.peek() {
            Some(Token::Plus) => {
                self.at += 1;
                1
            }
            Some(Token::Minus) => {
                self.at += 1;
                -1
            }
            _ => 1,
        };
        let mut value = self.primary()?;
        if matches!(self.peek(), Some(Token::Caret)) {
            self.at += 1;
            let exponent = self.exponent()?;
            value = power(value, exponent)?;
        }
        if sign < 0 {
            value.value = value.value.negated().ok_or_else(overflow)?;
        }
        Ok(value)
    }

    fn exponent(&mut self) -> Result<i32, Fault> {
        // A parenthesized exponent, as a transcript spells `m^(2)`.
        let parenthesized = matches!(self.peek(), Some(Token::Open));
        if parenthesized {
            self.at += 1;
        }
        let sign = match self.peek() {
            Some(Token::Plus) => {
                self.at += 1;
                1
            }
            Some(Token::Minus) => {
                self.at += 1;
                -1
            }
            _ => 1,
        };
        let Some(Token::Number(value)) = self.take() else {
            return Err(form());
        };
        if parenthesized && !matches!(self.take(), Some(Token::Close)) {
            return Err(form());
        }
        if value.denom() != 1 {
            return Err(form());
        }
        let value = i32::try_from(value.numer()).map_err(|_| overflow())?;
        if value.unsigned_abs() > 12 {
            return Err(form());
        }
        value.checked_mul(sign).ok_or_else(overflow)
    }

    fn primary(&mut self) -> Result<Quantity, Fault> {
        match self.take() {
            Some(Token::Number(value)) => {
                let mut value = Quantity::scalar(value);
                if matches!(self.peek(), Some(Token::Word(_))) {
                    value = mul(value, self.unit_expr()?)?;
                }
                Ok(value)
            }
            Some(Token::Word(_)) => {
                self.at -= 1;
                self.unit_expr()
            }
            Some(Token::Open) => {
                self.deep += 1;
                if self.deep > MAX_DEPTH {
                    return Err(form());
                }
                let value = self.expr()?;
                self.deep -= 1;
                if !matches!(self.take(), Some(Token::Close)) {
                    return Err(form());
                }
                Ok(value)
            }
            _ => Err(form()),
        }
    }

    fn unit_expr(&mut self) -> Result<Quantity, Fault> {
        let mut value = self.unit_factor()?;
        loop {
            match self.peek() {
                Some(Token::Times) if self.next_starts_unit() => {
                    self.at += 1;
                    value = mul(value, self.unit_factor()?)?;
                }
                Some(Token::Divide { .. }) if self.next_starts_unit() => {
                    self.at += 1;
                    value = div(value, self.unit_factor()?)?;
                }
                Some(Token::Word(_) | Token::Open) => {
                    value = mul(value, self.unit_factor()?)?;
                }
                _ => return Ok(value),
            }
        }
    }

    fn next_starts_unit(&self) -> bool {
        matches!(
            self.tokens.get(self.at + 1),
            Some(Token::Word(_) | Token::Open)
        )
    }

    fn unit_factor(&mut self) -> Result<Quantity, Fault> {
        let mut value = match self.take() {
            Some(Token::Word(name)) => {
                let unit = unit(&name).ok_or_else(unsupported_unit)?;
                Quantity::unit(unit.scale, unit.dimensions)
            }
            Some(Token::Open) => {
                self.deep += 1;
                if self.deep > MAX_DEPTH {
                    return Err(form());
                }
                let value = self.expr()?;
                self.deep -= 1;
                if !matches!(self.take(), Some(Token::Close)) {
                    return Err(form());
                }
                value
            }
            _ => return Err(form()),
        };
        if matches!(self.peek(), Some(Token::Caret)) {
            self.at += 1;
            let exponent = self.exponent()?;
            value = power(value, exponent)?;
        }
        Ok(value)
    }
}

fn add(left: Quantity, right: Quantity) -> Result<Quantity, Fault> {
    if left.dimensions != right.dimensions {
        return Err(Fault::Mismatch(left, right));
    }
    Ok(Quantity {
        value: left.value.plus(right.value).ok_or_else(overflow)?,
        dimensions: left.dimensions,
    })
}

fn sub(left: Quantity, right: Quantity) -> Result<Quantity, Fault> {
    if left.dimensions != right.dimensions {
        return Err(Fault::Mismatch(left, right));
    }
    Ok(Quantity {
        value: left.value.minus(right.value).ok_or_else(overflow)?,
        dimensions: left.dimensions,
    })
}

fn mul(left: Quantity, right: Quantity) -> Result<Quantity, Fault> {
    Ok(Quantity {
        value: left.value.times(right.value).ok_or_else(overflow)?,
        dimensions: left.dimensions.add(right.dimensions).ok_or_else(overflow)?,
    })
}

fn div(left: Quantity, right: Quantity) -> Result<Quantity, Fault> {
    Ok(Quantity {
        value: left.value.over(right.value).ok_or_else(undefined)?,
        dimensions: left.dimensions.sub(right.dimensions).ok_or_else(overflow)?,
    })
}

fn power(value: Quantity, exponent: i32) -> Result<Quantity, Fault> {
    if exponent == 0 && value.value.is_zero() {
        return Err(undefined());
    }
    Ok(Quantity {
        value: value.value.pow(exponent).ok_or_else(overflow)?,
        dimensions: value.dimensions.scale(exponent).ok_or_else(overflow)?,
    })
}

/// Whether every unit in a claim is one letter that may name an unknown, so
/// that `3 m + 6 = 5 m` can be an equation for `m`.
fn one_letter(input: &str) -> bool {
    let words = unit_words(input);
    words.iter().all(|(word, _)| word.len() == 1 && *word == words[0].0)
}

fn eval(text: &str) -> Result<Quantity, Fault> {
    Parser::new(lex(text)?, 0).parse()
}

/// Every reading of one side, whose fractions before a unit can each be read
/// two ways.
struct Readings {
    /// The first reads every fraction whole.
    all: Vec<Result<Quantity, Fault>>,
    /// The one its spaces suggest: `1/2 h` whole, `10 / 2 s` over a quantity.
    spaced: usize,
    long: bool,
}

fn readings(text: &str) -> Result<Readings, StepError> {
    let tokens = match lex(text) {
        Ok(tokens) => tokens,
        Err(Fault::Step(error)) => return Err(error),
        Err(Fault::Mismatch(..)) => return Err(StepError::UnitForm),
    };
    let mut out = Readings { all: Vec::new(), spaced: 0, long: false };
    let mut fractions = 0;
    while out.all.len() < 1 << fractions {
        let mut parser = Parser::new(tokens.clone(), out.all.len());
        out.all.push(parser.parse());
        out.long |= parser.long;
        if parser.fractions.len() > fractions {
            fractions = parser.fractions.len();
            out.spaced = parser.fractions.iter().enumerate().map(|(at, spaced)| usize::from(*spaced) << at).sum();
        }
        if fractions > 6 {
            return Err(StepError::UnitForm);
        }
    }
    Ok(out)
}

/// Whether a typed paragraph belongs to the unit lane. Both sides need a
/// number and a word, and at least one side needs a known unit. A bare `m` is
/// not enough: it may be an unsupported variable. Glued coefficients such as
/// `2m` are also refused, because they are indistinguishable from `2*m`. Both
/// rules keep `m = 2`, `2m = 10` and `1 m = 1` grey instead of inventing a
/// dimensional mismatch.
pub fn is_unit_claim(input: &str) -> bool {
    let Some((left, right)) = split_exact_equality(input) else {
        return false;
    };
    let (left_glued, left_known) = unit_flags(left);
    let (right_glued, right_known) = unit_flags(right);
    !left_glued
        && !right_glued
        && (left_known || right_known)
        && side_has_quantity(left)
        && side_has_quantity(right)
        && unit_follows_number(left)
        && unit_follows_number(right)
}

fn side_has_quantity(side: &str) -> bool {
    has_number(side) && side.chars().any(|c| c.is_ascii_alphabetic())
}

/// Whether a number is followed by a unit with or without a space. An
/// explicit `*` keeps the scalar reading, so `3*m` is not a unit shape.
fn unit_follows_number(side: &str) -> bool {
    let mut digit = false;
    for c in side.chars() {
        if c.is_ascii_digit() {
            digit = true;
        } else if digit && (c.is_ascii_alphabetic() || c == '°') {
            return true;
        } else if !(digit && c.is_whitespace()) {
            digit = false;
        }
    }
    false
}

/// A unit shape with a quantity on only one side, such as `2 m = 10` or
/// `r = 3 m`. #273's unit lane only claims conversions with a quantity on
/// both sides, so the integration keeps these lines out of algebra instead
/// of letting a scalar reading turn them red.
pub(crate) fn is_one_sided_unit_line(input: &str) -> bool {
    let Some((left, right)) = split_exact_equality(input) else {
        return false;
    };
    let (left_glued, left_known) = unit_flags(left);
    let (right_glued, right_known) = unit_flags(right);
    let shaped = left_glued
        || right_glued
        || (left_known && unit_follows_number(left))
        || (right_known && unit_follows_number(right));
    if !shaped {
        return false;
    }
    let left_quantity = side_has_quantity(left);
    let right_quantity = side_has_quantity(right);
    left_quantity != right_quantity
}

fn has_number(side: &str) -> bool {
    side.chars().any(|c| c.is_ascii_digit())
}

/// Each unit-shaped word on one side, with whether it follows a digit.
/// Degree signs stay attached, and slices keep unit detection allocation-free.
fn unit_words(side: &str) -> Vec<(&str, bool)> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < side.len() {
        let c = side[at..].chars().next().unwrap();
        if c == '°' {
            let after = at + c.len_utf8();
            if after < side.len() && side.as_bytes()[after].is_ascii_alphabetic() {
                let start = at;
                at = after;
                while at < side.len() && side.as_bytes()[at].is_ascii_alphabetic() {
                    at += 1;
                }
                out.push((&side[start..at], false));
            } else {
                at = after;
            }
            continue;
        }
        if c.is_ascii_alphabetic() {
            let start = at;
            while at < side.len() && side.as_bytes()[at].is_ascii_alphabetic() {
                at += 1;
            }
            let glued = start > 0 && side.as_bytes()[start - 1].is_ascii_digit();
            out.push((&side[start..at], glued));
            continue;
        }
        at += c.len_utf8();
    }
    out
}

/// Whether one side has a known unit, and whether one is glued to a digit.
/// A glued unit is ambiguous with a variable named after it, so `2m` and
/// `100cm` stay grey; a degree sign cannot start a variable, so `100°C` is
/// read as one quantity. The two-word fluid-ounce names take their glue from
/// their first word.
fn unit_flags(side: &str) -> (bool, bool) {
    let mut glued = false;
    let mut known = false;
    let mut previous: Option<(&str, bool)> = None;
    for (word, after_digit) in unit_words(side) {
        let mut is_glued = after_digit;
        if matches!(word, "oz" | "ounce" | "ounces") {
            if let Some((word, before)) = previous {
                if matches!(word, "fl" | "fluid") {
                    is_glued |= before;
                }
            }
        }
        if known_unit(word) {
            known = true;
            glued |= is_glued;
        }
        previous = Some((word, is_glued));
    }
    (glued, known)
}

/// Whether one side names a known unit, for other exact lanes.
pub(crate) fn has_known_unit(side: &str) -> bool {
    unit_flags(side).1
}

/// Whether a known unit is glued to a digit, as in `2m`.
pub(crate) fn has_glued_unit(side: &str) -> bool {
    unit_flags(side).0
}

/// Whether one side names a temperature unit.
fn has_temperature(side: &str) -> bool {
    unit_words(side)
        .iter()
        .any(|(word, _)| is_temperature(word))
}

/// One side of an affine temperature claim: a signed number and one
/// temperature unit, with nothing else. `None` when the side has no
/// temperature unit; a temperature form that is not that simple is grey.
fn temperature_side(text: &str) -> Result<Option<Rational>, StepError> {
    let Ok(tokens) = lex(text) else {
        return if has_temperature(text) {
            Err(StepError::UnitForm)
        } else {
            Ok(None)
        };
    };
    if !tokens
        .iter()
        .any(|token| matches!(token, Token::Word(name) if is_temperature(name)))
    {
        return Ok(None);
    }
    let mut at = 0;
    let sign = match tokens.get(at) {
        Some(Token::Plus) => {
            at += 1;
            1
        }
        Some(Token::Minus) => {
            at += 1;
            -1
        }
        _ => 1,
    };
    let Some(Token::Number(value)) = tokens.get(at) else {
        return Err(StepError::UnitForm);
    };
    at += 1;
    let Some(Token::Word(name)) = tokens.get(at) else {
        return Err(StepError::UnitForm);
    };
    at += 1;
    if at != tokens.len() || !is_temperature(name) {
        return Err(StepError::UnitForm);
    }
    let value = if sign < 0 {
        value.negated().ok_or(StepError::Overflow)?
    } else {
        *value
    };
    to_kelvin(value, name).map(Some).ok_or(StepError::Overflow)
}

/// Kelvin for one value. The offset is separate from the scale: K has no
/// offset, °C adds 273.15, and °F is (F + 459.67) * 5/9. All exact.
fn to_kelvin(value: Rational, name: &str) -> Option<Rational> {
    let zero_celsius = Rational::new(5_463, 20)?;
    match name {
        "K" => Some(value),
        "°C" => value.plus(zero_celsius),
        "°F" => value
            .plus(Rational::new(45_967, 100)?)?
            .times(Rational::new(5, 9)?),
        _ => None,
    }
}

fn kelvin_text(value: Rational) -> String {
    format!("{} K", rational_text(value))
}

fn temperature_claim(left_text: &str, right_text: &str) -> Result<UnitCheck, StepError> {
    let left = temperature_side(left_text)?;
    let right = temperature_side(right_text)?;
    match (left, right) {
        (Some(left), Some(right)) if left == right => Ok(UnitCheck::Right),
        (Some(left), Some(right)) => Ok(UnitCheck::Wrong {
            evidence: UnitEvidence::Values {
                actual: kelvin_text(left),
                claimed: kelvin_text(right),
            },
        }),
        (Some(actual), None) => {
            let claimed = eval(right_text).map_err(temperature_fault)?;
            Ok(UnitCheck::Wrong {
                evidence: UnitEvidence::Dimensions {
                    actual: kelvin_text(actual),
                    claimed: claimed.display(),
                },
            })
        }
        (None, Some(claimed)) => {
            let actual = eval(left_text).map_err(temperature_fault)?;
            Ok(UnitCheck::Wrong {
                evidence: UnitEvidence::Dimensions {
                    actual: actual.display(),
                    claimed: kelvin_text(claimed),
                },
            })
        }
        (None, None) => Err(StepError::UnitForm),
    }
}

fn temperature_fault(fault: Fault) -> StepError {
    match fault {
        Fault::Step(error) => error,
        Fault::Mismatch(_, _) => StepError::UnitForm,
    }
}

/// Checks one exact unit claim, including dimensional arithmetic. Both sides
/// are evaluated to base units with rational coefficients. Temperatures use a
/// separate affine path. Unknown units, non-integer unit powers and a
/// mass-to-volume conversion are refused; a mismatch between understood
/// quantities is red with both exact sides.
pub fn unit_claim(input: &str) -> Result<UnitCheck, StepError> {
    if !is_unit_claim(input) {
        return Err(StepError::UnitForm);
    }
    let (left_text, right_text) = split_exact_equality(input).ok_or(StepError::UnitForm)?;
    if has_temperature(left_text) || has_temperature(right_text) {
        return temperature_claim(left_text, right_text);
    }
    let (left, right) = (readings(left_text)?, readings(right_text)?);
    let read = |a: usize, b: usize| compare(&left.all[a], &right.all[b], input);
    let spaced = read(left.spaced, right.spaced);
    if !left.long && !right.long && matches!(read(0, 0), Ok(UnitCheck::Right)) {
        return Ok(UnitCheck::Right);
    }
    // Wrong one way is wrong only when it is so every way.
    let wrong = (0..left.all.len()).all(|a| (0..right.all.len()).all(|b| matches!(read(a, b), Ok(UnitCheck::Wrong { .. }))));
    match spaced {
        Ok(UnitCheck::Wrong { .. }) if !wrong => Err(StepError::UnitForm),
        spaced => spaced,
    }
}

/// Compares one reading of each side of the claim `input`.
fn compare(left: &Result<Quantity, Fault>, right: &Result<Quantity, Fault>, input: &str) -> Result<UnitCheck, StepError> {
    // An unknown may be added to a number. A unit may not.
    let unknown = |fault: &Fault| {
        matches!(fault, Fault::Mismatch(a, b) if a.dimensions == Dimensions::NONE || b.dimensions == Dimensions::NONE) && one_letter(input)
    };
    let left = match left {
        Ok(value) => value,
        Err(fault) if unknown(fault) => return Err(StepError::UnsupportedQuantity),
        Err(Fault::Mismatch(left, right)) => {
            return Ok(UnitCheck::Wrong {
                evidence: UnitEvidence::Expression {
                    left: left.display(),
                    right: right.display(),
                },
            })
        }
        Err(Fault::Step(error)) => return Err(*error),
    };
    let right = match right {
        Ok(value) => value,
        Err(fault) if unknown(fault) => return Err(StepError::UnsupportedQuantity),
        Err(Fault::Mismatch(left, right)) => {
            return Ok(UnitCheck::Wrong {
                evidence: UnitEvidence::Expression {
                    left: left.display(),
                    right: right.display(),
                },
            })
        }
        Err(Fault::Step(error)) => return Err(*error),
    };
    if left.dimensions != right.dimensions {
        // Mass and volume differ by a density, which this claim does not
        // state: refuse the conversion rather than guess or call it false.
        let mass_volume = (left.dimensions == Dimensions::mass(1)
            && right.dimensions == Dimensions::length(3))
            || (left.dimensions == Dimensions::length(3)
                && right.dimensions == Dimensions::mass(1));
        if mass_volume {
            return Err(StepError::UnsupportedUnit);
        }
        return Ok(UnitCheck::Wrong {
            evidence: UnitEvidence::Dimensions {
                actual: left.display(),
                claimed: right.display(),
            },
        });
    }
    if left.value != right.value {
        return Ok(UnitCheck::Wrong {
            evidence: UnitEvidence::Values {
                actual: left.display(),
                claimed: right.display(),
            },
        });
    }
    Ok(UnitCheck::Right)
}
