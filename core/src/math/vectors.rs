//! Exact bracket-vector arithmetic, dot and cross products (#147).
//!
//! The lane is self-contained: one line states a whole vector claim, so it is
//! judged on its own and never compared with another line. Every component is
//! an exact rational, so a wrong component is red with its 1-based index and
//! both exact values, and a rounded decimal is never evidence.
//!
//! Forms, each documented in `docs/checking.md`:
//!
//! - `[1, 2] = [1, 2]` and `[1, 2] + [3, 4] = [4, 6]`
//! - `(1, 2) = (1, 2)` and `(3, 4) - (1, 1) = (2, 3)`
//! - `3*[1, 2] = [3, 6]`, `(1, 2)*3 = (3, 6)` and `[1, 2]*2 = [2, 4]`
//! - `[1, 2] . [3, 4] = 11`
//! - `[1, 2, 3] x [4, 5, 6] = [-3, 6, -3]`
//! - `|[3, 4]| = 5` and `|[3, 4]|^2 = 25`
//!
//! Parenthesised vectors are the coordinate spelling a student writes. A
//! subtraction is read only when both vectors use that spelling; bracket
//! subtraction stays outside this slice. Both sides of a line must use the
//! same spelling. Named vectors such as `AB` need a definition scope this
//! self-contained lane does not have, so they stay grey.
//!
//! Everything outside that slice stays grey: a variable component, more than
//! five components, a dot or cross product across mismatched dimensions, a
//! cross product that is not in three dimensions, a magnitude whose exact
//! square is not rational, a decimal and any overflow.

use super::evidence::VectorEvidence;
use super::*;

/// The largest number of components this lane reads.
pub(super) const MAX_COMPONENTS: usize = 5;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Vector {
    parts: Vec<Rational>,
    /// Written with parentheses rather than square brackets.
    paren: bool,
}

impl Vector {
    pub(super) fn render(&self) -> String {
        let parts: Vec<String> = self.parts.iter().map(|value| rational_text(*value)).collect();
        let (open, close) = if self.paren { ('(', ')') } else { ('[', ']') };
        format!("{open}{}{close}", parts.join(", "))
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let parts = self
            .parts
            .iter()
            .zip(other.parts.iter())
            .map(|(a, b)| a.plus(*b).ok_or(StepError::Overflow))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Vector { parts, paren: self.paren })
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        let parts = self
            .parts
            .iter()
            .zip(other.parts.iter())
            .map(|(a, b)| a.minus(*b).ok_or(StepError::Overflow))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Vector { parts, paren: self.paren })
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let parts = self
            .parts
            .iter()
            .map(|value| value.times(by).ok_or(StepError::Overflow))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Vector { parts, paren: self.paren })
    }

    fn dot(&self, other: &Self) -> Result<Rational, StepError> {
        let mut total = Rational::ZERO;
        for (a, b) in self.parts.iter().zip(other.parts.iter()) {
            let product = a.times(*b).ok_or(StepError::Overflow)?;
            total = total.plus(product).ok_or(StepError::Overflow)?;
        }
        Ok(total)
    }

    fn cross(&self, other: &Self) -> Result<Self, StepError> {
        let a = &self.parts;
        let b = &other.parts;
        let term = |i: usize, j: usize| -> Result<Rational, StepError> {
            a[i].times(b[j]).ok_or(StepError::Overflow)
        };
        let minus = |x: Rational, y: Rational| -> Result<Rational, StepError> {
            x.minus(y).ok_or(StepError::Overflow)
        };
        let first = minus(term(1, 2)?, term(2, 1)?)?;
        let second = minus(term(2, 0)?, term(0, 2)?)?;
        let third = minus(term(0, 1)?, term(1, 0)?)?;
        Ok(Vector {
            parts: vec![first, second, third],
            paren: self.paren,
        })
    }

    fn squared_norm(&self) -> Result<Rational, StepError> {
        self.dot(self)
    }
}

/// One exact rational component: a whole number or `a/b`, with a sign.
pub(super) fn component(text: &str) -> Result<Rational, StepError> {
    let folded: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let (negative, rest) = match folded.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, folded.strip_prefix('+').unwrap_or(&folded)),
    };
    let (num, den) = match rest.split_once('/') {
        Some((num, den)) => (num, Some(den)),
        None => (rest, None),
    };
    let parse = |text: &str| -> Result<Rational, StepError> {
        if text.is_empty() || !text.chars().all(|c| c.is_ascii_digit()) {
            return Err(StepError::UnsupportedVector);
        }
        let value: i128 = text.parse().map_err(|_| StepError::Overflow)?;
        Ok(Rational::from_int(value))
    };
    let num = parse(num)?;
    let value = match den {
        Some(den) => {
            let den = parse(den)?;
            num.over(den).ok_or(StepError::UnsupportedVector)?
        }
        None => num,
    };
    if negative {
        value.negated().ok_or(StepError::Overflow)
    } else {
        Ok(value)
    }
}

/// One written vector, or a refusal. Square brackets and parentheses are
/// both read; parentheses are the coordinate spelling a student writes.
pub(super) fn vector(text: &str) -> Result<Vector, StepError> {
    let text = text.trim();
    let (inner, paren) = if let Some(rest) = text.strip_prefix('[') {
        (rest.strip_suffix(']').ok_or(StepError::UnsupportedVector)?, false)
    } else if let Some(rest) = text.strip_prefix('(') {
        (rest.strip_suffix(')').ok_or(StepError::UnsupportedVector)?, true)
    } else {
        return Err(StepError::UnsupportedVector);
    };
    if inner.trim().is_empty() {
        return Err(StepError::UnsupportedVector);
    }
    let parts = inner
        .split(',')
        .map(component)
        .collect::<Result<Vec<_>, _>>()?;
    if parts.len() > MAX_COMPONENTS {
        return Err(StepError::UnsupportedVector);
    }
    Ok(Vector { parts, paren })
}

/// Whether the line starts with one exact scalar factor, such as `3`, `-3`
/// or `1/2`, followed by `*`. It stops at the first other byte, so an
/// algebra line does not pay a full scan just because it starts with a digit.
fn scalar_prefix(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut at = 0;
    if matches!(bytes.first(), Some(b'+' | b'-')) {
        at = 1;
    }
    let mut digits = 0;
    while let Some(&byte) = bytes.get(at) {
        match byte {
            b'0'..=b'9' => {
                digits += 1;
                at += 1;
            }
            b'/' | b' ' | b'\t' => at += 1,
            b'*' => return digits > 0,
            _ => return false,
        }
    }
    false
}

/// Whether a paragraph is a bracket-vector claim, valid or not. A malformed
/// one is still claimed here, so it cannot fall through and be guessed at.
/// The line must begin with the vector itself, a magnitude bar or one exact
/// scalar, so a sentence that mentions a list, such as a statistics claim,
/// keeps its own lane.
pub fn is_claim(input: &str) -> bool {
    let text = input.trim();
    if !text.contains(']') {
        // A parenthesised vector starts with `(`, a magnitude bar, or one
        // scalar factor. Most lines start with a letter and leave after the
        // branch; a digit may pay the extra scans only when it also has `(`
        // and `=`.
        let first = text.as_bytes().first().copied();
        let may = matches!(first, Some(b'(' | b'|')) || scalar_prefix(text);
        if !may || !text.contains('(') || !text.contains('=') {
            return false;
        }
        return parenthesised_claim(text);
    }
    if !text.contains('=') {
        return false;
    }
    let Some(open) = text.find('[') else {
        return false;
    };
    let prefix = text[..open].trim_end();
    if prefix.is_empty() {
        return true;
    }
    if prefix == "|" {
        return true;
    }
    match prefix.strip_suffix('*') {
        Some(factor) => component(factor).is_ok(),
        None => false,
    }
}

/// A parenthesised vector claim. The first parenthesised group must read as
/// an exact vector and be followed by an operator or `=`. This strict check
/// keeps coordinate formulas such as `((1+5)/2, (2+6)/2) = (3,4)` in their
/// own lane.
fn parenthesised_claim(text: &str) -> bool {
    let Some(open) = text.find('(') else {
        return false;
    };
    let prefix = text[..open].trim_end();
    let prefixed = prefix.is_empty()
        || prefix == "|"
        || prefix
            .strip_suffix('*')
            .is_some_and(|factor| component(factor).is_ok());
    if !prefixed {
        return false;
    }
    let Some(close) = text[open..].find(')').map(|at| open + at) else {
        return false;
    };
    if !matches!(
        text[close + 1..].trim_start().chars().next(),
        Some('=' | '+' | '-' | '*' | '.' | 'x' | '×' | '−' | '–' | '^' | '|')
    ) {
        return false;
    }
    let inner = &text[open..=close];
    inner.contains(',') && vector(inner).is_ok()
}

fn wrong_component(index: usize, actual: Rational, claimed: Rational) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::Vector(VectorEvidence::Component {
            index,
            actual,
            claimed,
        }),
    }
}

/// Compares two vectors: a different dimension, then the first different
/// component.
fn check_vectors(actual: &Vector, claimed: &Vector) -> MethodCheck {
    if actual.parts.len() != claimed.parts.len() {
        return MethodCheck::Wrong {
            evidence: IntegralEvidence::Vector(VectorEvidence::Dimension {
                actual: actual.parts.len(),
                claimed: claimed.parts.len(),
            }),
        };
    }
    for (index, (a, b)) in actual.parts.iter().zip(claimed.parts.iter()).enumerate() {
        if a != b {
            return wrong_component(index + 1, *a, *b);
        }
    }
    MethodCheck::Right
}

fn wrong_value(actual: Rational, claimed: Rational) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::Vector(VectorEvidence::Value { actual, claimed }),
    }
}

/// The right side of a claim, as a vector or one exact value.
enum Result_ {
    Vector(Vector),
    Value(Rational),
}

fn right_side(text: &str) -> Result<Result_, StepError> {
    let text = text.trim();
    if text.starts_with('[') || text.starts_with('(') {
        return Ok(Result_::Vector(vector(text)?));
    }
    Ok(Result_::Value(component(text)?))
}

/// Checks one bracket-vector claim exactly, or refuses it.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    let text = input.trim();
    let (left, right) = text.split_once('=').ok_or(StepError::UnsupportedVector)?;
    let left = left.trim();
    let right = right_side(right)?;
    // A magnitude, `|[3, 4]|` or `|[3, 4]|^2`.
    if let Some(rest) = left.strip_prefix('|') {
        let (inner, squared) = match rest.strip_suffix("|^2") {
            Some(inner) => (inner, true),
            None => (rest.strip_suffix('|').ok_or(StepError::UnsupportedVector)?, false),
        };
        let written = match right {
            Result_::Value(value) => value,
            Result_::Vector(_) => return Err(StepError::UnsupportedVector),
        };
        let norm = vector(inner)?.squared_norm()?;
        if squared {
            return Ok(if norm == written {
                MethodCheck::Right
            } else {
                wrong_value(norm, written)
            });
        }
        // The magnitude is exact only when the squared norm is a rational
        // square; an irrational or rounded value is never evidence.
        let Some(root) = norm.exact_sqrt() else {
            return Err(StepError::UnsupportedVector);
        };
        return Ok(if root == written {
            MethodCheck::Right
        } else {
            wrong_value(root, written)
        });
    }
    // A leading scalar is read only when the left side does not start with
    // a vector. A trailing scalar, as in `(1, 2)*3`, is the operator arm.
    let (first, operator, second) = match first_vector(left) {
        Ok(parsed) => parsed,
        Err(_) => {
            let (factor, rest) = left
                .split_once('*')
                .ok_or(StepError::UnsupportedVector)?;
            let (base, op, tail) = first_vector(rest)?;
            if op.is_some() || tail.is_some_and(|rest| !rest.is_empty()) {
                return Err(StepError::UnsupportedVector);
            }
            (base.scale(component(factor)?)?, None, None)
        }
    };
    match operator {
        None => {
            let written = match right {
                Result_::Vector(written) => written,
                Result_::Value(_) => return Err(StepError::UnsupportedVector),
            };
            same_shape(&first, &written)?;
            Ok(check_vectors(&first, &written))
        }
        Some('+') => {
            let rest = second.ok_or(StepError::UnsupportedVector)?;
            let (other, _op, tail) = first_vector(&rest)?;
            if tail.is_some_and(|rest| !rest.is_empty()) {
                return Err(StepError::UnsupportedVector);
            }
            if first.parts.len() != other.parts.len() {
                // The sum itself is undefined, so no mark is shown.
                return Err(StepError::UnsupportedVector);
            }
            same_shape(&first, &other)?;
            let Result_::Vector(written) = right else {
                return Err(StepError::UnsupportedVector);
            };
            let sum = first.add(&other)?;
            same_shape(&sum, &written)?;
            Ok(check_vectors(&sum, &written))
        }
        Some('-' | '−' | '–') => {
            // The student's coordinate spelling. A bracket subtraction stays
            // outside this slice, as the existing reader documents and tests.
            if !first.paren {
                return Err(StepError::UnsupportedVector);
            }
            let rest = second.ok_or(StepError::UnsupportedVector)?;
            let (other, _op, tail) = first_vector(&rest)?;
            if tail.is_some_and(|rest| !rest.is_empty()) || !other.paren {
                return Err(StepError::UnsupportedVector);
            }
            if first.parts.len() != other.parts.len() {
                return Err(StepError::UnsupportedVector);
            }
            let Result_::Vector(written) = right else {
                return Err(StepError::UnsupportedVector);
            };
            let difference = first.sub(&other)?;
            same_shape(&difference, &written)?;
            Ok(check_vectors(&difference, &written))
        }
        Some('*') => {
            let rest = second.ok_or(StepError::UnsupportedVector)?;
            if rest.starts_with('[') || rest.starts_with('(') {
                return Err(StepError::UnsupportedVector);
            }
            let factor = component(&rest)?;
            let Result_::Vector(written) = right else {
                return Err(StepError::UnsupportedVector);
            };
            let scaled = first.scale(factor)?;
            same_shape(&scaled, &written)?;
            Ok(check_vectors(&scaled, &written))
        }
        Some('.') => {
            let rest = second.ok_or(StepError::UnsupportedVector)?;
            let (other, _op, tail) = first_vector(&rest)?;
            if tail.is_some_and(|rest| !rest.is_empty()) || first.parts.len() != other.parts.len() {
                return Err(StepError::UnsupportedVector);
            }
            same_shape(&first, &other)?;
            let actual = first.dot(&other)?;
            // A dot product is one value. A written vector here is a
            // componentwise product, and it is red with both exact forms.
            let written = match right {
                Result_::Value(written) => written,
                Result_::Vector(written) => {
                    same_shape(&first, &written)?;
                    return Ok(MethodCheck::Wrong {
                        evidence: IntegralEvidence::Vector(VectorEvidence::Vector {
                            actual: rational_text(actual),
                            claimed: written.render(),
                        }),
                    });
                }
            };
            Ok(if actual == written {
                MethodCheck::Right
            } else {
                wrong_value(actual, written)
            })
        }
        Some('x') | Some('\u{d7}') => {
            let rest = second.ok_or(StepError::UnsupportedVector)?;
            let (other, _op, tail) = first_vector(&rest)?;
            if tail.is_some_and(|rest| !rest.is_empty()) || first.parts.len() != 3 || other.parts.len() != 3 {
                return Err(StepError::UnsupportedVector);
            }
            same_shape(&first, &other)?;
            let Result_::Vector(written) = right else {
                return Err(StepError::UnsupportedVector);
            };
            let crossed = first.cross(&other)?;
            same_shape(&crossed, &written)?;
            Ok(check_vectors(&crossed, &written))
        }
        // Any other operator is outside this slice.
        Some(_) => Err(StepError::UnsupportedVector),
    }
}

fn same_shape(a: &Vector, b: &Vector) -> Result<(), StepError> {
    if a.paren == b.paren {
        Ok(())
    } else {
        Err(StepError::UnsupportedVector)
    }
}

/// Reads one vector at the start of `text`, with the trimmed rest after it:
/// its first character is the operator, or the rest is empty.
fn first_vector(text: &str) -> Result<(Vector, Option<char>, Option<String>), StepError> {
    let text = text.trim();
    let close = match text.chars().next() {
        Some('[') => text.find(']'),
        Some('(') => text.find(')'),
        _ => None,
    }
    .ok_or(StepError::UnsupportedVector)?;
    let parsed = vector(&text[..=close])?;
    let rest = text[close + 1..].trim();
    let Some(operator) = rest.chars().next() else {
        return Ok((parsed, None, None));
    };
    let tail: String = rest.chars().skip(1).collect();
    Ok((parsed, Some(operator), Some(tail.trim().to_string())))
}
