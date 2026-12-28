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
//! - `det([[1, 2], [3, 4]]) = -2`, `|[[1, 2], [3, 4]]| = -2`
//! - `[[1, 2], [3, 4]]^-1 = [[-2, 1], [3/2, -1/2]]` and `inverse(...)`
//! - `[[1, 2], [3, 4]]^T = [[1, 3], [2, 4]]` and `transpose(...)`
//!
//! Everything outside that slice stays grey: an operation whose sizes do
//! not fit (adding unlike shapes, a product with unlike inner
//! dimensions, a determinant or inverse of a non-square matrix), a
//! singular inverse, a ragged or malformed matrix, a variable or decimal
//! entry, more than five rows or entries in a row, chains of operations
//! and any overflow.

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

    fn transpose(&self) -> Self {
        let mut rows = Vec::with_capacity(self.ncols());
        for col in 0..self.ncols() {
            let mut row = Vec::with_capacity(self.nrows());
            for source in &self.rows {
                row.push(source[col]);
            }
            rows.push(row);
        }
        Matrix { rows }
    }

    fn determinant(&self) -> Result<Rational, StepError> {
        if self.nrows() != self.ncols() {
            return Err(StepError::UnsupportedMatrix);
        }
        let size = self.nrows();
        if size == 1 {
            return Ok(self.rows[0][0]);
        }
        if size == 2 {
            let a = self.rows[0][0].times(self.rows[1][1]);
            let b = self.rows[0][1].times(self.rows[1][0]);
            return a
                .and_then(|a| b.and_then(|b| a.minus(b)))
                .ok_or(StepError::Overflow);
        }
        let mut total = Rational::ZERO;
        for col in 0..size {
            let entry = self.rows[0][col];
            if entry.is_zero() {
                continue;
            }
            let mut minor = Vec::with_capacity(size - 1);
            for row in &self.rows[1..] {
                let mut kept = Vec::with_capacity(size - 1);
                for (index, value) in row.iter().enumerate() {
                    if index != col {
                        kept.push(*value);
                    }
                }
                minor.push(kept);
            }
            let cofactor = Matrix { rows: minor }.determinant()?;
            let term = entry.times(cofactor).ok_or(StepError::Overflow)?;
            total = if col % 2 == 0 {
                total.plus(term)
            } else {
                total.minus(term)
            }
            .ok_or(StepError::Overflow)?;
        }
        Ok(total)
    }

    fn inverse(&self) -> Result<Self, StepError> {
        if self.nrows() != self.ncols() {
            return Err(StepError::UnsupportedMatrix);
        }
        let size = self.nrows();
        let mut aug: Vec<Vec<Rational>> = Vec::with_capacity(size);
        for (index, row) in self.rows.iter().enumerate() {
            let mut wide = row.clone();
            wide.extend((0..size).map(|col| {
                if col == index {
                    Rational::ONE
                } else {
                    Rational::ZERO
                }
            }));
            aug.push(wide);
        }
        for col in 0..size {
            let pivot = (col..size)
                .find(|&row| !aug[row][col].is_zero())
                .ok_or(StepError::UnsupportedMatrix)?;
            aug.swap(col, pivot);
            let divisor = aug[col][col];
            for value in &mut aug[col] {
                *value = value.over(divisor).ok_or(StepError::Overflow)?;
            }
            let pivot_row = aug[col].clone();
            for (row, slots) in aug.iter_mut().enumerate() {
                if row == col {
                    continue;
                }
                let factor = slots[col];
                if factor.is_zero() {
                    continue;
                }
                for (slot, pivot_value) in slots.iter_mut().zip(pivot_row.iter()) {
                    let term = factor.times(*pivot_value).ok_or(StepError::Overflow)?;
                    *slot = slot.minus(term).ok_or(StepError::Overflow)?;
                }
            }
        }
        Ok(Matrix {
            rows: aug.into_iter().map(|row| row[size..].to_vec()).collect(),
        })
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
    // The reader can write a mathematical minus sign as well as a hyphen.
    // Fold the leading sign here without broadening the rational grammar.
    let normalized;
    let text = if let Some(rest) = text.trim_start().strip_prefix('−') {
        normalized = format!("-{rest}");
        normalized.as_str()
    } else {
        text
    };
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
    if let Some(name) = prefix.strip_suffix('(').map(str::trim_end) {
        if ["det", "inverse", "inv", "transpose"]
            .iter()
            .any(|function| name.eq_ignore_ascii_case(function))
        {
            return true;
        }
    }
    match prefix.strip_suffix('*').or_else(|| prefix.strip_suffix('\u{d7}')) {
        Some(factor) => entry(factor).is_ok(),
        None => false,
    }
}

/// The trimmed inside of `name(...)` when `text` is that call.
fn call_argument<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    if !text.get(..name.len())?.eq_ignore_ascii_case(name) {
        return None;
    }
    let rest = text.get(name.len()..)?.trim_start();
    Some(rest.strip_prefix('(')?.strip_suffix(')')?.trim())
}

/// The matrix inside determinant bars, `|[[...]]|`.
fn bars_argument(text: &str) -> Option<&str> {
    let inner = text.strip_prefix('|')?.strip_suffix('|')?.trim();
    inner.starts_with('[').then_some(inner)
}

enum PowerOp {
    Inverse,
    Transpose,
}

/// The matrix before a power suffix such as `^-1` or `^T`, and the operation
/// it names.
fn power_suffix(text: &str) -> Option<(&str, PowerOp)> {
    for (suffix, operation) in [
        ("^-1", PowerOp::Inverse),
        ("^{-1}", PowerOp::Inverse),
        ("^T", PowerOp::Transpose),
        ("^{T}", PowerOp::Transpose),
        ("^t", PowerOp::Transpose),
        ("^{t}", PowerOp::Transpose),
    ] {
        if let Some(base) = text.strip_suffix(suffix) {
            let base = base.trim_end();
            if base.starts_with('[') {
                return Some((base, operation));
            }
        }
    }
    None
}

/// Compares a determinant with a written scalar, or reports the computed
/// scalar against a written matrix, vector or other value.
fn check_scalar(actual: Rational, right: &str) -> Result<MethodCheck, StepError> {
    let text = right.trim();
    if text.starts_with('[') {
        let claimed = match claimed_side(text)? {
            Claimed::Matrix(written) => written.render(),
            Claimed::Rendered(rendered) => rendered,
        };
        return Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::Matrix(MatrixEvidence::Shape {
                actual: rational_text(actual),
                claimed,
            }),
        });
    }
    let claimed = entry(text)?;
    if actual == claimed {
        Ok(MethodCheck::Right)
    } else {
        Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::Matrix(MatrixEvidence::Value { actual, claimed }),
        })
    }
}

/// Checks one bracket-matrix claim exactly, or refuses it.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    let text = input.trim();
    let (left, right) = text
        .split_once('=')
        .ok_or(StepError::UnsupportedMatrix)?;
    let left = left.trim();
    if let Some(inner) = call_argument(left, "det").or_else(|| bars_argument(left)) {
        let actual = left_value(inner)?.determinant()?;
        return check_scalar(actual, right);
    }
    if let Some(inner) = call_argument(left, "inverse").or_else(|| call_argument(left, "inv")) {
        let actual = matrix(inner)?.inverse()?;
        let written = claimed_side(right)?;
        return Ok(check_matrices(&actual, &written));
    }
    if let Some(inner) = call_argument(left, "transpose") {
        let actual = matrix(inner)?.transpose();
        let written = claimed_side(right)?;
        return Ok(check_matrices(&actual, &written));
    }
    if let Some((inner, operation)) = power_suffix(left) {
        let base = matrix(inner)?;
        let actual = match operation {
            PowerOp::Inverse => base.inverse()?,
            PowerOp::Transpose => base.transpose(),
        };
        let written = claimed_side(right)?;
        return Ok(check_matrices(&actual, &written));
    }
    let actual = left_value(left)?;
    let written = claimed_side(right)?;
    Ok(check_matrices(&actual, &written))
}
