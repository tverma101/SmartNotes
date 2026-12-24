//! Small linear systems: one to four equations in at most three written
//! variables, compared as exact affine solution sets. No floats, no sampling.

use crate::math::{CanonError, Counterexample, ParseError, Rational, Step, StepError};

const MAX_VARS: usize = 3;
const MAX_EQUATIONS: usize = 4;
const MAX_DEPTH: u8 = 32;

/// Whether a typed line belongs to the system checker: it joins equations with
/// `and`, or it names a variable other than the one-variable checker's `x`.
pub(crate) fn shaped(text: &str) -> bool {
    // An `and` of inequalities is a relation line in the equation lane, not
    // a system; only an `and` joining equations is shaped here.
    if has_and(text) && !has_inequality_relation(text) {
        return true;
    }
    let bytes = text.as_bytes();
    for (i, byte) in bytes.iter().enumerate() {
        if matches!(*byte, b'y' | b'z')
            && (i == 0 || !bytes[i - 1].is_ascii_alphabetic())
            && (i + 1 == bytes.len() || !bytes[i + 1].is_ascii_alphabetic())
        {
            return true;
        }
    }
    false
}

/// Whether a shaped line parses as a system. Used to decide if it joins a
/// typed derivation chain.
pub(crate) fn parses(text: &str) -> bool {
    parse(text).is_ok()
}

pub(crate) fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    let a = parse(previous)?;
    let b = parse(current)?;
    compare(&a, &b)
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Form {
    constant: Rational,
    terms: Vec<(char, Rational)>,
    seen: Vec<char>,
}

impl Form {
    fn constant(value: Rational) -> Self {
        Form { constant: value, terms: Vec::new(), seen: Vec::new() }
    }

    fn variable(name: char) -> Self {
        Form {
            constant: Rational::ZERO,
            terms: vec![(name, Rational::ONE)],
            seen: vec![name],
        }
    }

    fn constant_value(&self) -> Option<Rational> {
        self.terms.is_empty().then_some(self.constant)
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut terms = self.terms.clone();
        for (name, value) in &other.terms {
            if let Some((_, existing)) = terms.iter_mut().find(|(n, _)| n == name) {
                *existing = existing.plus(*value).ok_or(StepError::Overflow)?;
            } else if !value.is_zero() {
                terms.push((*name, *value));
            }
        }
        terms.retain(|(_, value)| !value.is_zero());
        terms.sort_by_key(|(name, _)| *name);
        let mut seen = self.seen.clone();
        seen.extend(&other.seen);
        seen.sort_unstable();
        seen.dedup();
        Ok(Form {
            constant: self.constant.plus(other.constant).ok_or(StepError::Overflow)?,
            terms,
            seen,
        })
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut terms = Vec::with_capacity(self.terms.len());
        for (name, value) in &self.terms {
            terms.push((*name, value.negated().ok_or(StepError::Overflow)?));
        }
        Ok(Form {
            constant: self.constant.negated().ok_or(StepError::Overflow)?,
            terms,
            seen: self.seen.clone(),
        })
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        self.add(&other.neg()?)
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let mut terms = Vec::with_capacity(self.terms.len());
        for (name, value) in &self.terms {
            let value = value.times(by).ok_or(StepError::Overflow)?;
            if !value.is_zero() {
                terms.push((*name, value));
            }
        }
        Ok(Form {
            constant: self.constant.times(by).ok_or(StepError::Overflow)?,
            terms,
            seen: self.seen.clone(),
        })
    }

    fn multiply(&self, other: &Self) -> Result<Self, StepError> {
        if let Some(value) = self.constant_value() {
            return other.scale(value);
        }
        if let Some(value) = other.constant_value() {
            return self.scale(value);
        }
        Err(StepError::NotLinearOrQuadratic)
    }

    fn divide(&self, other: &Self) -> Result<Self, StepError> {
        let Some(value) = other.constant_value() else {
            return Err(StepError::Canon(CanonError::DivisorHasVariable));
        };
        if value.is_zero() {
            return Err(StepError::Canon(CanonError::ZeroDivisor));
        }
        self.scale(Rational::ONE.over(value).ok_or(StepError::Overflow)?)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Equation {
    rows: Vec<(char, Rational)>,
    rhs: Rational,
    seen: Vec<char>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct System {
    vars: Vec<char>,
    /// Reduced row-echelon form, augmented. Empty when the system has no
    /// solutions or when every point is a solution.
    rows: Vec<Vec<Rational>>,
    pivots: Vec<usize>,
    inconsistent: bool,
}

impl System {
    pub(crate) fn vars(&self) -> &[char] {
        &self.vars
    }

    pub(crate) fn is_inconsistent(&self) -> bool {
        self.inconsistent
    }

    /// Whether the system pins every one of its variables: consistent, with
    /// a pivot in every column, so its solution set is a single point.
    pub(crate) fn is_determined(&self) -> bool {
        !self.inconsistent && !self.vars.is_empty() && self.pivots.len() == self.vars.len()
    }
}

fn has_inequality_relation(text: &str) -> bool {
    text.contains('<')
        || text.contains('>')
        || text.contains('≤')
        || text.contains('≥')
        || text.contains('≠')
        || text.contains("!=")
}

/// The byte index of the first top-level whole `and`, if there is one. A
/// word inside parentheses is not a separator.
fn find_and(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b'a' if depth == 0 && bytes[i..].starts_with(b"and") => {
                let left = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
                let after = i + 3;
                let right = after == bytes.len() || !bytes[after].is_ascii_alphanumeric();
                if left && right {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn has_and(text: &str) -> bool {
    find_and(text).is_some()
}

fn split_and(text: &str) -> Result<Vec<&str>, StepError> {
    let mut pieces = Vec::new();
    let mut rest = text;
    while let Some(at) = find_and(rest) {
        pieces.push(rest[..at].trim());
        rest = &rest[at + 3..];
    }
    pieces.push(rest.trim());
    if pieces.len() > MAX_EQUATIONS {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if pieces.iter().any(|piece| piece.is_empty()) {
        return Err(StepError::EmptySide);
    }
    Ok(pieces)
}

fn parse(text: &str) -> Result<System, StepError> {
    let equations = equations_of(text)?;
    let mut vars: Vec<char> = equations.iter().flat_map(|e| e.seen.iter().copied()).collect();
    vars.sort_unstable();
    vars.dedup();
    build(&equations, &vars)
}

/// The equations of one line: its `and` pieces, each parsed on its own.
fn equations_of(text: &str) -> Result<Vec<Equation>, StepError> {
    let mut equations = Vec::new();
    for piece in split_and(text)? {
        equations.push(parse_equation(piece)?);
    }
    Ok(equations)
}

/// Reduces equations over a fixed variable set. An equation naming a
/// variable outside the set is a mismatch; the bounds of the one-line lane
/// (at most three variables and four equations) apply to the whole set.
fn build(equations: &[Equation], vars: &[char]) -> Result<System, StepError> {
    if vars.len() > MAX_VARS || equations.len() > MAX_EQUATIONS {
        return Err(StepError::NotLinearOrQuadratic);
    }
    if equations.iter().flat_map(|e| e.seen.iter()).any(|name| !vars.contains(name)) {
        return Err(StepError::VariableMismatch);
    }
    if vars.is_empty() {
        if equations.iter().all(|e| e.rhs.is_zero()) {
            return Err(StepError::NotLinearOrQuadratic);
        }
        return Ok(System {
            vars: Vec::new(),
            rows: Vec::new(),
            pivots: Vec::new(),
            inconsistent: true,
        });
    }
    let mut rows = Vec::with_capacity(equations.len());
    for equation in equations {
        let mut row = Vec::with_capacity(vars.len() + 1);
        for name in vars {
            row.push(
                equation
                    .rows
                    .iter()
                    .find(|(variable, _)| variable == name)
                    .map_or(Rational::ZERO, |(_, value)| *value),
            );
        }
        row.push(equation.rhs);
        rows.push(row);
    }
    reduce(vars.to_vec(), rows)
}

/// The system one line states on its own, as [`parse`] reads it.
pub(crate) fn parse_line(text: &str) -> Result<System, StepError> {
    parse(text)
}

/// Whether `c` may name a parameter in a general linear system (e.g. `A, B, C`
/// when solving partial-fraction coefficients). Excludes `e` and `i` so Euler's
/// number and the imaginary unit keep their exact meanings.
fn is_any_variable(c: char) -> bool {
    c.is_ascii_alphabetic() && !matches!(c, 'e' | 'i')
}

/// Equations parsed allowing up to three arbitrary single-letter variables
/// (excluding `e` and `i`). Rejects multi-letter words (e.g. `sin`, `mean`).
fn equations_of_any(text: &str) -> Result<Vec<Equation>, StepError> {
    let mut equations = Vec::new();
    for piece in split_and(text)? {
        equations.push(parse_equation_with(piece, true)?);
    }
    Ok(equations)
}

/// Parses one line as a linear system in any 1..=3 single-letter variables
/// (excluding `e` and `i`), without altering the `x`/`y`/`z`-only lane.
pub(crate) fn parse_line_any(text: &str) -> Result<System, StepError> {
    let equations = equations_of_any(text)?;
    let mut vars: Vec<char> = equations.iter().flat_map(|e| e.seen.iter().copied()).collect();
    vars.sort_unstable();
    vars.dedup();
    build(&equations, &vars)
}

/// Joins consecutive linear equations in any 1..=3 single-letter variables.
pub(crate) fn context_any(lines: &[&str]) -> Result<System, StepError> {
    let mut equations = Vec::new();
    for line in lines {
        equations.extend(equations_of_any(line)?);
    }
    let mut vars: Vec<char> = equations.iter().flat_map(|e| e.seen.iter().copied()).collect();
    vars.sort_unstable();
    vars.dedup();
    build(&equations, &vars)
}

/// One general-letter linear equation line read over a fixed variable set.
pub(crate) fn over_any(text: &str, vars: &[char]) -> Result<System, StepError> {
    let equations = equations_of_any(text)?;
    build(&equations, vars)
}

/// Builds a reduced linear system directly from `(rows, rhs)` coefficients
/// over `vars`, returning `Err` if bounds are exceeded.
pub(crate) fn from_rows(vars: &[char], rows: Vec<Vec<Rational>>) -> Result<System, StepError> {
    if vars.is_empty() || vars.len() > MAX_VARS {
        return Err(StepError::NotLinearOrQuadratic);
    }
    reduce(vars.to_vec(), rows)
}

/// The conjunction of several consecutive lines, reduced over the union of
/// their variables: the system context a run of equation lines forms.
pub(crate) fn context(lines: &[&str]) -> Result<System, StepError> {
    let mut equations = Vec::new();
    for line in lines {
        equations.extend(equations_of(line)?);
    }
    let mut vars: Vec<char> = equations.iter().flat_map(|e| e.seen.iter().copied()).collect();
    vars.sort_unstable();
    vars.dedup();
    build(&equations, &vars)
}

/// One line read over a fixed variable set, so it can be compared with a
/// context over the same variables.
pub(crate) fn over(text: &str, vars: &[char]) -> Result<System, StepError> {
    let equations = equations_of(text)?;
    build(&equations, vars)
}

/// Whether every point of `context` satisfies `line`, both read over the
/// same variables. `Ok(None)` means the line follows from the context.
/// `Ok(Some(point))` is an exact point of the context that the line
/// excludes — or, when the context is inconsistent and the line is not, a
/// point of the line, exactly as the one-line lane names it. Two
/// inconsistent systems entail each other, keeping the empty-set meaning.
pub(crate) fn entails(
    context: &System,
    line: &System,
) -> Result<Option<Vec<(char, Rational)>>, StepError> {
    if context.inconsistent || line.inconsistent {
        if context.inconsistent && line.inconsistent {
            return Ok(None);
        }
        let other = if context.inconsistent { line } else { context };
        return Ok(Some(other.vars.iter().copied().zip(other.point()).collect()));
    }
    Ok(witness_not_in(context, line)?
        .map(|point| context.vars.iter().copied().zip(point).collect()))
}

fn parse_equation(text: &str) -> Result<Equation, StepError> {
    parse_equation_with(text, false)
}

fn parse_equation_with(text: &str, any_var: bool) -> Result<Equation, StepError> {
    let mut equals = None;
    let mut depth = 0i32;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            '<' | '>' => return Err(StepError::NotLinearOrQuadratic),
            '=' if depth == 0 => {
                if equals.is_some() {
                    return Err(StepError::ManyEquals);
                }
                equals = Some(i);
            }
            _ => {}
        }
    }
    let at = equals.ok_or(StepError::NoEquals)?;
    let left = text[..at].trim();
    let right = text[at + 1..].trim();
    if left.is_empty() || right.is_empty() {
        return Err(StepError::EmptySide);
    }
    let left = parse_form_with(left, any_var)?;
    let right = parse_form_with(right, any_var)?;
    let delta = left.sub(&right)?;
    let mut seen = left.seen.clone();
    seen.extend(&right.seen);
    seen.sort_unstable();
    seen.dedup();
    Ok(Equation {
        rows: delta.terms,
        rhs: delta.constant.negated().ok_or(StepError::Overflow)?,
        seen,
    })
}

fn reduce(vars: Vec<char>, mut rows: Vec<Vec<Rational>>) -> Result<System, StepError> {
    let width = vars.len();
    let mut pivots = Vec::new();
    let mut pivot_row = 0;
    for column in 0..width {
        let Some(found) = (pivot_row..rows.len()).find(|&r| !rows[r][column].is_zero()) else {
            continue;
        };
        rows.swap(pivot_row, found);
        let pivot = rows[pivot_row][column];
        for value in rows[pivot_row].iter_mut() {
            *value = value.over(pivot).ok_or(StepError::Overflow)?;
        }
        for r in 0..rows.len() {
            if r == pivot_row {
                continue;
            }
            let factor = rows[r][column];
            if factor.is_zero() {
                continue;
            }
            for c in 0..=width {
                let sub = factor.times(rows[pivot_row][c]).ok_or(StepError::Overflow)?;
                rows[r][c] = rows[r][c].minus(sub).ok_or(StepError::Overflow)?;
            }
        }
        pivots.push(column);
        pivot_row += 1;
        if pivot_row == rows.len() {
            break;
        }
    }
    let inconsistent = rows.iter().any(|row| {
        row[..width].iter().all(|value| value.is_zero()) && !row[width].is_zero()
    });
    if inconsistent {
        return Ok(System { vars, rows: Vec::new(), pivots: Vec::new(), inconsistent: true });
    }
    rows.retain(|row| !row.iter().all(|value| value.is_zero()));
    Ok(System { vars, rows, pivots, inconsistent: false })
}

impl System {
    fn point(&self) -> Vec<Rational> {
        let mut point = vec![Rational::ZERO; self.vars.len()];
        for (row, column) in self.pivots.iter().enumerate() {
            point[*column] = self.rows[row][self.vars.len()];
        }
        point
    }

    fn directions(&self) -> Result<Vec<Vec<Rational>>, StepError> {
        let mut out = Vec::new();
        for column in 0..self.vars.len() {
            if self.pivots.contains(&column) {
                continue;
            }
            let mut direction = vec![Rational::ZERO; self.vars.len()];
            direction[column] = Rational::ONE;
            for (row, pivot) in self.pivots.iter().enumerate() {
                direction[*pivot] = self.rows[row][column]
                    .negated()
                    .ok_or(StepError::Overflow)?;
            }
            out.push(direction);
        }
        Ok(out)
    }

    fn contains(&self, point: &[Rational]) -> Result<bool, StepError> {
        if self.inconsistent {
            return Ok(false);
        }
        if point.len() != self.vars.len() {
            return Err(StepError::VariableMismatch);
        }
        for row in &self.rows {
            let mut value = Rational::ZERO;
            for (column, at) in point.iter().enumerate() {
                value = row[column]
                    .times(*at)
                    .and_then(|term| value.plus(term))
                    .ok_or(StepError::Overflow)?;
            }
            if value != row[self.vars.len()] {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn offset(point: &[Rational], direction: &[Rational]) -> Result<Vec<Rational>, StepError> {
    point
        .iter()
        .zip(direction)
        .map(|(at, step)| at.plus(*step).ok_or(StepError::Overflow))
        .collect()
}

/// A point in `a` that is not in `b`, if the two spaces are comparable.
fn witness_not_in(a: &System, b: &System) -> Result<Option<Vec<Rational>>, StepError> {
    if a.inconsistent {
        return Ok(None);
    }
    if b.inconsistent {
        return Ok(Some(a.point()));
    }
    if a.vars != b.vars {
        return Err(StepError::VariableMismatch);
    }
    let point = a.point();
    if !b.contains(&point)? {
        return Ok(Some(point));
    }
    for direction in a.directions()? {
        let candidate = offset(&point, &direction)?;
        if !b.contains(&candidate)? {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

fn wrong(system: &System, point: Vec<Rational>) -> Step {
    Step::Wrong {
        counterexample: Counterexample::point(
            system.vars.iter().copied().zip(point).collect(),
        ),
    }
}

fn compare(a: &System, b: &System) -> Result<Step, StepError> {
    if a.inconsistent || b.inconsistent {
        if a.inconsistent && b.inconsistent {
            return Ok(Step::Right);
        }
        let other = if a.inconsistent { b } else { a };
        return Ok(wrong(other, other.point()));
    }
    if a.vars != b.vars {
        return Err(StepError::VariableMismatch);
    }
    if a.rows == b.rows {
        return Ok(Step::Right);
    }
    if let Some(point) = witness_not_in(a, b)? {
        return Ok(wrong(a, point));
    }
    if let Some(point) = witness_not_in(b, a)? {
        return Ok(wrong(b, point));
    }
    Err(StepError::NoCounterexample)
}

struct Parser {
    s: Vec<char>,
    at: usize,
    deep: u8,
    any_var: bool,
}

fn parse_form_with(text: &str, any_var: bool) -> Result<Form, StepError> {
    let mut parser = Parser { s: text.chars().collect(), at: 0, deep: 0, any_var };
    parser.space();
    if parser.peek().is_none() {
        return Err(StepError::Parse(ParseError::Empty));
    }
    let out = parser.expr()?;
    parser.space();
    if let Some(c) = parser.peek() {
        return Err(if c.is_alphabetic() {
            StepError::Parse(ParseError::UnsupportedVariable(c))
        } else {
            StepError::Parse(ParseError::Unexpected(c))
        });
    }
    Ok(out)
}

impl Parser {
    fn is_var(&self, c: char) -> bool {
        if self.any_var { is_any_variable(c) } else { is_variable(c) }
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

    fn expr(&mut self) -> Result<Form, StepError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    left = left.add(&self.term()?)?;
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    left = left.sub(&self.term()?)?;
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<Form, StepError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    left = left.multiply(&self.unary()?)?;
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    left = left.divide(&self.unary()?)?;
                }
                Some(c) if self.is_var(c) || c == '(' => {
                    left = left.multiply(&self.unary()?)?;
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<Form, StepError> {
        self.deep += 1;
        if self.deep > MAX_DEPTH {
            self.deep -= 1;
            return Err(StepError::Parse(ParseError::TooDeep));
        }
        self.space();
        let out = match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.unary()?.neg()
            }
            _ => self.primary(),
        };
        self.deep -= 1;
        out
    }

    fn primary(&mut self) -> Result<Form, StepError> {
        self.space();
        if self.eat("(").is_some() {
            let out = self.expr()?;
            self.space();
            if self.eat(")").is_none() {
                return Err(match self.peek() {
                    Some(c) => StepError::Parse(ParseError::Unexpected(c)),
                    None => StepError::Parse(ParseError::UnexpectedEnd),
                });
            }
            return Ok(out);
        }
        if let Some(name) = self.peek().filter(|c| self.is_var(*c)) {
            if self.any_var && self.s.get(self.at + 1).is_some_and(|c| c.is_ascii_alphabetic()) {
                // Reject multi-letter words (e.g. `sin`, `mean`, `AB`) unless
                // separated, so prose or function names never look like a
                // product of unknown variables.
                return Err(StepError::Parse(ParseError::UnsupportedVariable(name)));
            }
            self.at += 1;
            return Ok(Form::variable(name));
        }
        if self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.') {
            return self.number();
        }
        Err(match self.peek() {
            Some(c) if c.is_alphabetic() => {
                StepError::Parse(ParseError::UnsupportedVariable(c))
            }
            Some(c) => StepError::Parse(ParseError::Unexpected(c)),
            None => StepError::Parse(ParseError::UnexpectedEnd),
        })
    }

    fn number(&mut self) -> Result<Form, StepError> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n
                        .checked_mul(10)
                        .and_then(|value| value.checked_add(c as i128 - '0' as i128))
                        .ok_or(StepError::Parse(ParseError::Overflow))?;
                    if dot {
                        d = d
                            .checked_mul(10)
                            .ok_or(StepError::Parse(ParseError::Overflow))?;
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
            return Err(StepError::Parse(ParseError::Unexpected('.')));
        }
        if dot && places == 0 {
            return Err(StepError::Parse(ParseError::Unexpected('.')));
        }
        Rational::new(n, d)
            .map(Form::constant)
            .ok_or(StepError::Parse(ParseError::Overflow))
    }
}

fn is_variable(c: char) -> bool {
    matches!(c, 'x'..='z')
}

#[cfg(test)]
mod tests {
    use super::*;

    fn point(values: &[(char, i128)]) -> Counterexample {
        Counterexample::point(
            values
                .iter()
                .map(|(name, value)| (*name, Rational::from_int(*value)))
                .collect(),
        )
    }

    #[test]
    fn supported_system_variables_are_exactly_x_y_z() {
        for c in 'a'..='z' {
            assert_eq!(is_variable(c), ['x', 'y', 'z'].contains(&c), "{c}");
        }
        for c in ['X', 'Y', 'Z', '{', 'ÿ', '0', ' '] {
            assert!(!is_variable(c), "{c}");
        }
    }

    #[test]
    fn and_is_only_a_separator_at_the_top_level() {
        assert!(has_and("x+y=3 and x-y=1"));
        assert!(!has_and("x+y=3"));
        assert!(!has_and("(x and y)=3"));
        assert!(!has_and("candy=3"));
        assert_eq!(split_and(" x+y=3 and x-y=1 ").unwrap(), vec!["x+y=3", "x-y=1"]);
        assert!(split_and("x+y=3 and ").is_err());
    }

    #[test]
    fn a_system_parses_and_reduces() {
        let system = parse("x+y=3 and x-y=1").unwrap();
        assert_eq!(system.vars, vec!['x', 'y']);
        assert!(!system.inconsistent);
        assert_eq!(system.rows.len(), 2);
        assert_eq!(system.point(), vec![Rational::from_int(2), Rational::from_int(1)]);
    }

    #[test]
    fn empty_and_underdetermined_systems_are_exact() {
        assert!(parse("x+y=3 and x+y=4").unwrap().inconsistent);
        let line = parse("x+y=3").unwrap();
        assert_eq!(line.directions().unwrap().len(), 1);
        assert_eq!(
            compare(&line, &line).unwrap(),
            Step::Right
        );
    }

    #[test]
    fn points_are_named_for_display() {
        let a = parse("x+y=3 and x-y=1").unwrap();
        let b = parse("x=2 and y=2").unwrap();
        assert_eq!(
            compare(&a, &b).unwrap(),
            Step::Wrong { counterexample: point(&[('x', 2), ('y', 1)]) }
        );
    }

    #[test]
    fn a_context_joins_consecutive_lines() {
        let both = context(&["x + y = 5", "x - y = 1"]).unwrap();
        let joined = parse("x + y = 5 and x - y = 1").unwrap();
        assert_eq!(both, joined);
        assert!(both.is_determined());
        assert_eq!(
            both.point(),
            vec![Rational::from_int(3), Rational::from_int(2)]
        );
        // A dependent line leaves a one-equation context underdetermined.
        let one = context(&["x + y = 5"]).unwrap();
        assert!(!one.is_determined());
        assert!(!one.is_inconsistent());
    }

    #[test]
    fn entailment_names_the_exact_witness() {
        let ctx = context(&["x + y = 5", "x - y = 1"]).unwrap();
        // A partial solution and an elimination step both follow.
        assert_eq!(entails(&ctx, &over("x = 3", ctx.vars()).unwrap()).unwrap(), None);
        assert_eq!(entails(&ctx, &over("2x = 6", ctx.vars()).unwrap()).unwrap(), None);
        assert_eq!(
            entails(&ctx, &over("x = 3 and y = 2", ctx.vars()).unwrap()).unwrap(),
            None
        );
        // A wrong value is excluded at the system's own point.
        assert_eq!(
            entails(&ctx, &over("x = 4", ctx.vars()).unwrap()).unwrap(),
            Some(vec![
                ('x', Rational::from_int(3)),
                ('y', Rational::from_int(2)),
            ])
        );
        // An underdetermined context excludes a particular value at an
        // exact point of its line: (5, 0) satisfies x + y = 5, not x = 3.
        let open = context(&["x + y = 5"]).unwrap();
        assert_eq!(
            entails(&open, &over("x = 3", open.vars()).unwrap()).unwrap(),
            Some(vec![
                ('x', Rational::from_int(5)),
                ('y', Rational::ZERO),
            ])
        );
        // An equivalent rewrite still follows.
        assert_eq!(
            entails(&open, &over("y = 5 - x", open.vars()).unwrap()).unwrap(),
            None
        );
    }

    #[test]
    fn inconsistent_contexts_keep_the_empty_set_meaning() {
        let ctx = context(&["x + y = 3", "x + y = 4"]).unwrap();
        assert!(ctx.is_inconsistent());
        assert!(!ctx.is_determined());
        // A claimed point is wrong at that point.
        assert_eq!(
            entails(&ctx, &over("x = 2 and y = 2", ctx.vars()).unwrap()).unwrap(),
            Some(vec![
                ('x', Rational::from_int(2)),
                ('y', Rational::from_int(2)),
            ])
        );
        // An inconsistent line follows from an inconsistent context.
        assert_eq!(
            entails(&ctx, &over("x + y = 3 and x + y = 4", ctx.vars()).unwrap()).unwrap(),
            None
        );
    }

    #[test]
    fn a_line_outside_the_context_variables_is_a_mismatch() {
        let ctx = context(&["x + y = 5"]).unwrap();
        assert_eq!(
            over("x + z = 1", ctx.vars()),
            Err(StepError::VariableMismatch)
        );
        // Bounds apply to the whole context: a fifth equation is refused.
        assert_eq!(
            context(&["x+y=1", "x+y=2", "x+y=3", "x+y=4", "x+y=5"]),
            Err(StepError::NotLinearOrQuadratic)
        );
    }
}
