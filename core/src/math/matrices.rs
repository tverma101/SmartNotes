//! Exact bracket-matrix arithmetic (#206).
//!
//! The lane is self-contained: one line states a whole matrix claim, so it
//! is judged on its own and never compared with another line. Every entry
//! is an exact rational, so a wrong entry is red with the first differing
//! entry and the exact expected matrix, and a rounded decimal is never
//! evidence. This lane extends the vector lane's slice additively and
//! never changes a vector verdict: nested brackets are claimed here
//! before the vector lane sees the line.
//!
//! Forms, each documented in `docs/checking.md`:
//!
//! - `[[1, 2], [3, 4]] = [[1, 2], [3, 4]]`
//! - `[[1, 2], [3, 4]] + [[1, 1], [1, 1]] = [[2, 3], [4, 5]]`
//! - `[[1, 2], [3, 4]] - [[1, 1], [1, 1]] = [[0, 1], [2, 3]]`
//! - `2*[[1, 2], [3, 4]] = [[2, 4], [6, 8]]` and `[[1, 2], [3, 4]]*2`
//! - `[[1, 2], [3, 4]] * [[1, 0], [0, 1]] = [[1, 2], [3, 4]]`
//!
//! Everything outside that slice stays grey: an operation whose sizes do
//! not fit (adding unlike shapes, a product with unlike inner
//! dimensions), a ragged or malformed matrix, a variable or decimal
//! entry, more than five rows or entries in a row, determinants,
//! inverses, transposes, chains of operations and any overflow.

use super::evidence::MatrixEvidence;
use super::vectors::{component, vector};
use super::*;

/// The largest number of rows this lane reads.
pub(super) const MAX_ROWS: usize = 5;
/// The largest number of entries in one row this lane reads.
pub(super) const MAX_COLS: usize = 5;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Matrix {
    rows: Vec<Vec<Rational>>,
}

impl Matrix {
    fn nrows(&self) -> usize {
        self.rows.len()
    }

    fn ncols(&self) -> usize {
        self.rows.first().map_or(0, Vec::len)
    }

    fn render(&self) -> String {
        let rows: Vec<String> = self
            .rows
            .iter()
            .map(|row| {
                let parts: Vec<String> = row.iter().map(|value| rational_text(*value)).collect();
                format!("[{}]", parts.join(", "))
            })
            .collect();
        format!("[{}]", rows.join(", "))
    }

    fn add(&self, other: &Self, subtract: bool) -> Result<Self, StepError> {
        let mut out = Vec::with_capacity(self.nrows());
        for (a, b) in self.rows.iter().zip(other.rows.iter()) {
            let mut row = Vec::with_capacity(a.len());
            for (x, y) in a.iter().zip(b.iter()) {
                let value = if subtract {
                    x.minus(*y)
                } else {
                    x.plus(*y)
                }
                .ok_or(StepError::Overflow)?;
                row.push(value);
            }
            out.push(row);
        }
        Ok(Matrix { rows: out })
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let mut out = Vec::with_capacity(self.nrows());
        for row in &self.rows {
            let mut scaled = Vec::with_capacity(row.len());
            for value in row {
                scaled.push(value.times(by).ok_or(StepError::Overflow)?);
            }
            out.push(scaled);
        }
        Ok(Matrix { rows: out })
    }

    fn product(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Vec::with_capacity(self.nrows());
        for row in &self.rows {
            let mut product = vec![Rational::ZERO; other.ncols()];
            for (k, value) in row.iter().enumerate() {
                for (slot, entry) in product.iter_mut().zip(other.rows[k].iter()) {
                    let term = value.times(*entry).ok_or(StepError::Overflow)?;
                    *slot = slot.plus(term).ok_or(StepError::Overflow)?;
                }
            }
            out.push(product);
        }
        Ok(Matrix { rows: out })
    }
}

/// One exact rational entry or scalar factor, named for this lane.
fn entry(text: &str) -> Result<Rational, StepError> {
    component(text).map_err(|error| match error {
        StepError::Overflow => StepError::Overflow,
        _ => StepError::UnsupportedMatrix,
    })
}

/// The byte index of the `]` matching the `[` at `start`, if it closes the
/// text exactly as one bracketed piece.
fn matching_close(text: &str, start: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (index, c) in text.char_indices().skip_while(|(index, _)| *index < start) {
        match c {
            '[' => depth += 1,
            ']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(index);
                }
            }
            _ => {}
        }
    }
    None
}

/// Splits `text` at every `sep` outside any bracket.
fn split_top(text: &str, sep: char) -> Vec<String> {
    let mut pieces = Vec::new();
    let mut depth = 0usize;
    let mut current = String::new();
    for c in text.chars() {
        match c {
            '[' => {
                depth += 1;
                current.push(c);
            }
            ']' => {
                depth = depth.saturating_sub(1);
                current.push(c);
            }
            c if c == sep && depth == 0 => {
                pieces.push(std::mem::take(&mut current));
            }
            _ => current.push(c),
        }
    }
    pieces.push(current);
    pieces
}

/// One written matrix, or a refusal. Rows must all have the same length.
fn matrix(text: &str) -> Result<Matrix, StepError> {
    let text = text.trim();
    if !text.starts_with('[') || matching_close(text, 0) != Some(text.len() - 1) {
        return Err(StepError::UnsupportedMatrix);
    }
    let inner = text[1..text.len() - 1].trim();
    if inner.is_empty() {
        return Err(StepError::UnsupportedMatrix);
    }
    let row_texts = split_top(inner, ',');
    if row_texts.len() > MAX_ROWS {
        return Err(StepError::UnsupportedMatrix);
    }
    let mut rows = Vec::with_capacity(row_texts.len());
    let mut width: Option<usize> = None;
    for row_text in &row_texts {
        let row_text = row_text.trim();
        if !row_text.starts_with('[') || matching_close(row_text, 0) != Some(row_text.len() - 1) {
            return Err(StepError::UnsupportedMatrix);
        }
        let body = row_text[1..row_text.len() - 1].trim();
        if body.is_empty() {
            return Err(StepError::UnsupportedMatrix);
        }
        let mut row = Vec::new();
        for part in body.split(',') {
            row.push(entry(part)?);
        }
        if row.len() > MAX_COLS {
            return Err(StepError::UnsupportedMatrix);
        }
        match width {
            None => width = Some(row.len()),
            Some(w) if w != row.len() => return Err(StepError::UnsupportedMatrix),
            _ => {}
        }
        rows.push(row);
    }
    Ok(Matrix { rows })
}

/// One operand of the left side: a matrix (possibly negated, as written
/// `-[[...]]`) or one exact scalar factor.
enum Operand {
    Matrix(Matrix),
    Scalar(Rational),
}

fn operand(text: &str) -> Result<Operand, StepError> {
    let text = text.trim();
    if text.is_empty() {
        return Err(StepError::UnsupportedMatrix);
    }
    if let Some(rest) = text.strip_prefix('-') {
        if rest.trim_start().starts_with('[') {
            let base = matrix(rest)?;
            let negated = base.scale(Rational::from_int(-1))?;
            return Ok(Operand::Matrix(negated));
        }
    }
    if text.starts_with('[') {
        return Ok(Operand::Matrix(matrix(text)?));
    }
    Ok(Operand::Scalar(entry(text)?))
}

/// Splits the left side into operands and the operators between them at
/// bracket depth zero. A sign at the start of an operand belongs to that
/// operand, so `-2*[[...]]` and `[[...]]*-2` read their scalars exactly.
fn split_left(text: &str) -> (Vec<String>, Vec<char>) {
    let mut operands = Vec::new();
    let mut operators = Vec::new();
    let mut current = String::new();
    let mut depth = 0usize;
    let mut have_text = false;
    for c in text.chars() {
        let operator = match c {
            '[' => {
                depth += 1;
                None
            }
            ']' => {
                depth = depth.saturating_sub(1);
                None
            }
            '*' | '\u{d7}' if depth == 0 && have_text => Some('*'),
            '+' if depth == 0 && have_text => Some('+'),
            '-' | '\u{2212}' if depth == 0 && have_text => Some('-'),
            _ => None,
        };
        match operator {
            Some(op) => {
                operands.push(std::mem::take(&mut current));
                operators.push(op);
                have_text = false;
            }
            None => {
                if !c.is_whitespace() {
                    have_text = true;
                }
                current.push(c);
            }
        }
    }
    operands.push(current);
    (operands, operators)
}

/// The exact value of the left side, or a refusal. An operation whose
/// sizes do not fit is refused: it has no result to compare with.
fn left_value(text: &str) -> Result<Matrix, StepError> {
    let (texts, operators) = split_left(text.trim());
    let operands = texts
        .iter()
        .map(|text| operand(text))
        .collect::<Result<Vec<_>, _>>()?;
    match (operands.as_slice(), operators.as_slice()) {
        ([Operand::Matrix(only)], []) => Ok(only.clone()),
        ([Operand::Scalar(factor), Operand::Matrix(base)], ['*'])
        | ([Operand::Matrix(base), Operand::Scalar(factor)], ['*']) => base.scale(*factor),
        ([Operand::Matrix(left), Operand::Matrix(right)], ['+']) => {
            if left.nrows() != right.nrows() || left.ncols() != right.ncols() {
                return Err(StepError::UnsupportedMatrix);
            }
            left.add(right, false)
        }
        ([Operand::Matrix(left), Operand::Matrix(right)], ['-']) => {
            if left.nrows() != right.nrows() || left.ncols() != right.ncols() {
                return Err(StepError::UnsupportedMatrix);
            }
            left.add(right, true)
        }
        ([Operand::Matrix(left), Operand::Matrix(right)], ['*']) => {
            if left.ncols() != right.nrows() {
                return Err(StepError::UnsupportedMatrix);
            }
            left.product(right)
        }
        _ => Err(StepError::UnsupportedMatrix),
    }
}

/// The written side of a claim: a matrix, or one exact rendering of a
/// vector or scalar written where a matrix is required.
enum Claimed {
    Matrix(Matrix),
    Rendered(String),
}

fn claimed_side(text: &str) -> Result<Claimed, StepError> {
    let text = text.trim();
    if text.starts_with('[') {
        if let Ok(written) = matrix(text) {
            return Ok(Claimed::Matrix(written));
        }
        if let Ok(written) = vector(text) {
            return Ok(Claimed::Rendered(written.render()));
        }
        return Err(StepError::UnsupportedMatrix);
    }
    Ok(Claimed::Rendered(rational_text(entry(text)?)))
}

fn wrong_entry(
    row: usize,
    col: usize,
    actual: Rational,
    claimed: Rational,
    expected: &Matrix,
) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::Matrix(MatrixEvidence::Entry {
            row,
            col,
            actual,
            claimed,
            expected: expected.render(),
        }),
    }
}

/// Compares the computed matrix with the written side: a different shape
/// or kind first, then the first differing entry in row order.
fn check_matrices(actual: &Matrix, claimed: &Claimed) -> MethodCheck {
    let wrong_shape = |claimed: String| MethodCheck::Wrong {
        evidence: IntegralEvidence::Matrix(MatrixEvidence::Shape {
            actual: actual.render(),
            claimed,
        }),
    };
    match claimed {
        Claimed::Rendered(rendered) => wrong_shape(rendered.clone()),
        Claimed::Matrix(written) => {
            if actual.nrows() != written.nrows() || actual.ncols() != written.ncols() {
                return wrong_shape(written.render());
            }
            for (row, (actual_row, claimed_row)) in actual
                .rows
                .iter()
                .zip(written.rows.iter())
                .enumerate()
            {
                for (col, (a, b)) in actual_row.iter().zip(claimed_row.iter()).enumerate() {
                    if a != b {
                        return wrong_entry(row + 1, col + 1, *a, *b, actual);
                    }
                }
            }
            MethodCheck::Right
        }
    }
}

/// Whether a paragraph is a bracket-matrix claim, valid or not. A
/// malformed one is still claimed here, so it cannot fall through and be
/// guessed at. The line must begin with the matrix itself (optionally
/// negated), a determinant bar, or one exact scalar factor, so a sentence
/// that mentions a nested list keeps its own lane.
pub fn is_claim(input: &str) -> bool {
    let text = input.trim();
    if !text.contains("[[") || !text.contains('=') {
        return false;
    }
    let Some(open) = text.find('[') else {
        return false;
    };
    let prefix = text[..open].trim_end();
    if prefix.is_empty() || prefix == "|" || prefix == "-" {
        return true;
    }
    match prefix.strip_suffix('*').or_else(|| prefix.strip_suffix('\u{d7}')) {
        Some(factor) => entry(factor).is_ok(),
        None => false,
    }
}

/// Checks one bracket-matrix claim exactly, or refuses it.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    let text = input.trim();
    let (left, right) = text
        .split_once('=')
        .ok_or(StepError::UnsupportedMatrix)?;
    let actual = left_value(left)?;
    let written = claimed_side(right)?;
    Ok(check_matrices(&actual, &written))
}
