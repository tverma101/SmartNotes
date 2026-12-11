use super::*;

/// Parenthesis nesting past this refuses the claim, as in the shared parser.
const MAX_DEPTH: u8 = 64;

/// Exact metric quantities. A unit is a rational scale against the base units
/// metre, kilogram and second; no value is ever a float. The allowlist is
/// deliberately small, and every other unit is refused rather than guessed.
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

/// Exact metric units only. Prefixes are explicit names, not a general prefix
/// parser, because `ms` and `MPa` would otherwise be ambiguous or unsupported.
fn unit(name: &str) -> Option<Unit> {
    let one = Rational::ONE;
    let (scale, dimensions) = match name {
        "m" => (one, Dimensions::length(1)),
        "cm" => (Rational::new(1, 100)?, Dimensions::length(1)),
        "mm" => (Rational::new(1, 1_000)?, Dimensions::length(1)),
        "km" => (Rational::from_int(1_000), Dimensions::length(1)),
        "s" => (one, Dimensions::time(1)),
        "min" => (Rational::from_int(60), Dimensions::time(1)),
        "h" => (Rational::from_int(3_600), Dimensions::time(1)),
        "g" => (Rational::new(1, 1_000)?, Dimensions::mass(1)),
        "kg" => (one, Dimensions::mass(1)),
        "L" => (Rational::new(1, 1_000)?, Dimensions::length(3)),
        "mL" => (Rational::new(1, 1_000_000)?, Dimensions::length(3)),
        _ => return None,
    };
    Some(Unit { scale, dimensions })
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Number(Rational),
    Word(String),
    Plus,
    Minus,
    Times,
    Divide,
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
        if c.is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            out.push(Token::Word(chars[start..at].iter().collect()));
            continue;
        }
        let token = match c {
            '+' => Token::Plus,
            '-' | '−' | '–' => Token::Minus,
            '*' | '×' | '·' => Token::Times,
            '/' | '÷' => Token::Divide,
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
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Parser { tokens, at: 0, deep: 0 }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn take(&mut self) -> Option<Token> {
        let token = self.tokens.get(self.at).cloned()?;
        self.at += 1;
        Some(token)
    }

    fn parse(mut self) -> Result<Quantity, Fault> {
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
        let mut left = self.factor()?;
        loop {
            match self.peek() {
                Some(Token::Times) => {
                    self.at += 1;
                    left = mul(left, self.factor()?)?;
                }
                Some(Token::Divide) => {
                    self.at += 1;
                    left = div(left, self.factor()?)?;
                }
                // A unit after a parenthesized quantity is implicit
                // multiplication: `2(3 m)` and `2^2 m` both stay readable.
                Some(Token::Word(_) | Token::Open) => {
                    left = mul(left, self.factor()?)?;
                }
                _ => return Ok(left),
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
        if sign < 0 {
            value.value = value.value.negated().ok_or_else(overflow)?;
        }
        if matches!(self.peek(), Some(Token::Caret)) {
            self.at += 1;
            let exponent = self.exponent()?;
            value = power(value, exponent)?;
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
                Some(Token::Divide) if self.next_starts_unit() => {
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
                let value = self.unit_expr()?;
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
    Ok(Quantity {
        value: value.value.pow(exponent).ok_or_else(overflow)?,
        dimensions: value.dimensions.scale(exponent).ok_or_else(overflow)?,
    })
}

fn eval(text: &str) -> Result<Quantity, Fault> {
    Parser::new(lex(text)?).parse()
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
    !has_glued_unit(left)
        && !has_glued_unit(right)
        && (has_known_unit(left) || has_known_unit(right))
        && side_has_quantity(left)
        && side_has_quantity(right)
}

fn side_has_quantity(side: &str) -> bool {
    has_number(side) && side.chars().any(|c| c.is_ascii_alphabetic())
}

fn has_number(side: &str) -> bool {
    side.chars().any(|c| c.is_ascii_digit())
}

/// Whether a known unit follows a digit with no space, as in `2m` or `100cm`.
/// That form is ambiguous with a variable named after the unit.
fn has_glued_unit(side: &str) -> bool {
    let chars: Vec<char> = side.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if unit(&word).is_some() && start > 0 && chars[start - 1].is_ascii_digit() {
                return true;
            }
        } else {
            at += 1;
        }
    }
    false
}

fn has_known_unit(side: &str) -> bool {
    let chars: Vec<char> = side.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if unit(&word).is_some() {
                return true;
            }
        } else {
            at += 1;
        }
    }
    false
}

/// Checks one exact unit claim, including dimensional arithmetic. Both sides
/// are evaluated to base units with rational coefficients. Unknown units,
/// non-integer unit powers and non-affine conversions are refused; a mismatch
/// between understood quantities is red with both exact sides.
pub fn unit_claim(input: &str) -> Result<UnitCheck, StepError> {
    if !is_unit_claim(input) {
        return Err(StepError::UnitForm);
    }
    let (left_text, right_text) = split_exact_equality(input).ok_or(StepError::UnitForm)?;
    let left = match eval(left_text) {
        Ok(value) => value,
        Err(Fault::Mismatch(left, right)) => {
            return Ok(UnitCheck::Wrong {
                evidence: UnitEvidence::Expression {
                    left: left.display(),
                    right: right.display(),
                },
            })
        }
        Err(Fault::Step(error)) => return Err(error),
    };
    let right = match eval(right_text) {
        Ok(value) => value,
        Err(Fault::Mismatch(left, right)) => {
            return Ok(UnitCheck::Wrong {
                evidence: UnitEvidence::Expression {
                    left: left.display(),
                    right: right.display(),
                },
            })
        }
        Err(Fault::Step(error)) => return Err(error),
    };
    if left.dimensions != right.dimensions {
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
