use std::collections::{HashMap, HashSet};

use super::*;

const MAX_DEPTH: usize = 24;
const MAX_EXPANDED: usize = 16_384;

/// The `given` definitions in one typed box, and the exact checks that use
/// them. A scope never crosses a box: changing or removing a definition
/// recomputes only its own box.
#[derive(Clone, Debug, Default)]
pub struct GivenScope {
    definitions: HashMap<char, String>,
    conflicts: HashSet<char>,
    given_lines: Vec<bool>,
    names: Vec<Option<char>>,
    issues: Vec<Option<StepError>>,
}

impl GivenScope {
    pub fn new(lines: &[&str]) -> Self {
        let mut scope = GivenScope {
            given_lines: vec![false; lines.len()],
            names: vec![None; lines.len()],
            issues: vec![None; lines.len()],
            ..Default::default()
        };
        for (at, line) in lines.iter().enumerate() {
            if !is_definition_line(line) {
                continue;
            }
            scope.given_lines[at] = true;
            match parse_definition(line) {
                Ok((name, body)) => {
                    scope.names[at] = Some(name);
                    if scope
                        .definitions
                        .get(&name)
                        .is_some_and(|old| old.trim() != body.trim())
                    {
                        scope.conflicts.insert(name);
                    } else {
                        scope.definitions.insert(name, body);
                    }
                }
                Err(error) => scope.issues[at] = Some(error),
            }
        }
        for at in 0..lines.len() {
            let Some(name) = scope.names[at] else {
                continue;
            };
            if scope.conflicts.contains(&name) {
                scope.issues[at] = Some(StepError::ConflictingGiven);
                continue;
            }
            let Some(body) = scope.definitions.get(&name).cloned() else {
                continue;
            };
            let mut stack = vec![name];
            if let Err(error) = scope.validate(&body, &mut stack) {
                scope.issues[at] = Some(error);
            }
        }
        scope
    }

    fn validate(&self, body: &str, stack: &mut Vec<char>) -> Result<(), StepError> {
        let expanded = expand(body, &self.definitions, &self.conflicts, stack, 0)?;
        let expr = parse(&expanded).map_err(StepError::Parse)?;
        if expr.has_special() {
            return Err(StepError::UnsupportedGiven);
        }
        Ok(())
    }

    /// Whether this paragraph is a `given` declaration, valid or not.
    pub fn is_definition(&self, at: usize) -> bool {
        self.given_lines.get(at).copied().unwrap_or(false)
    }

    /// Why a `given` declaration cannot be used, or None when it is valid.
    pub fn definition_error(&self, at: usize) -> Option<StepError> {
        self.issues.get(at).copied().flatten()
    }

    /// Checks one claim that uses a function from this scope. The expression
    /// is fully expanded before it is judged, so definitions cannot smuggle a
    /// proposed answer into the checker as if it were a fresh fact.
    pub fn check(&self, line: &str) -> Result<Step, StepError> {
        let (left, right) = split_exact_equality(line).ok_or(StepError::GivenForm)?;
        let nested = has_nested_call(left) || has_nested_call(right);
        let mut stack = Vec::new();
        let left = expand(left, &self.definitions, &self.conflicts, &mut stack, 0)?;
        let right = expand(right, &self.definitions, &self.conflicts, &mut stack, 0)?;
        let left = parse(&left).map_err(StepError::Parse)?;
        let right = parse(&right).map_err(StepError::Parse)?;
        if left.has_special() || right.has_special() {
            return Err(StepError::UnsupportedGiven);
        }
        // A value at a rational point gets exact numeric evidence, while an
        // expression with x is compared as a rational function over its
        // written domain. One side with x and one without is an equation in x,
        // not a function identity; solving equations is outside this slice,
        // so it stays grey instead of becoming a false red.
        match (left.names_x(), right.names_x()) {
            (false, false) => {
                let (Some(actual), Some(claimed)) = (left.constant(), right.constant()) else {
                    return Err(StepError::UnsupportedGiven);
                };
                Ok(if actual == claimed {
                    Step::Right
                } else {
                    Step::Wrong {
                        counterexample: Counterexample::numbers(actual, claimed),
                    }
                })
            }
            (true, true) if nested => check_function_expressions(&left, &right),
            // A single call with x on both sides is an equation such as
            // `f(x) = x`, not a composition identity. Solving it is outside
            // this slice, and calling it unequal would be a false red.
            _ => Err(StepError::UnsupportedGiven),
        }
    }
}

/// Whether a paragraph is a `given` declaration. A malformed declaration is
/// still claimed by this lane so it cannot fall through and be guessed at.
pub fn is_definition_line(line: &str) -> bool {
    let text = line.trim_start();
    let Some(rest) = text.strip_prefix("given") else {
        return false;
    };
    rest.is_empty() || rest.chars().next().is_some_and(|c| c.is_whitespace())
}

/// Whether a paragraph names a one-letter function call. That shape belongs
/// to this lane even when the function has no definition, so a missing given
/// stays grey instead of becoming an algebra verdict.
pub fn is_claim(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.chars().count() == 1 && word != "x" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    return true;
                }
            }
        } else {
            at += 1;
        }
    }
    false
}

/// Whether a call contains another function call in its argument, as in
/// `f(g(x))`. That shape is a composition identity; a single `f(x)` on both
/// sides is more likely an equation to solve and stays grey.
fn has_nested_call(line: &str) -> bool {
    let chars: Vec<char> = line.chars().collect();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.chars().count() == 1 && word != "x" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    let Some(close) = matching_close(&chars, open) else {
                        return false;
                    };
                    let argument: String = chars[open + 1..close].iter().collect();
                    if is_claim(&argument) {
                        return true;
                    }
                    at = close + 1;
                    continue;
                }
            }
        } else {
            at += 1;
        }
    }
    false
}

fn parse_definition(line: &str) -> Result<(char, String), StepError> {
    let text = line
        .trim_start()
        .strip_prefix("given")
        .ok_or(StepError::GivenForm)?
        .trim();
    let (left, right) = split_exact_equality(text).ok_or(StepError::GivenForm)?;
    let left: String = left.chars().filter(|c| !c.is_whitespace()).collect();
    let mut chars = left.chars();
    let name = chars.next().ok_or(StepError::GivenForm)?;
    if !name.is_ascii_alphabetic() || name == 'x' {
        return Err(StepError::GivenForm);
    }
    if chars.next() != Some('(')
        || chars.next() != Some('x')
        || chars.next() != Some(')')
        || chars.next().is_some()
    {
        return Err(StepError::GivenForm);
    }
    if right.trim().is_empty() {
        return Err(StepError::GivenForm);
    }
    Ok((name, right.trim().to_string()))
}

/// Expands every defined one-letter call to its definition, substituting the
/// written argument for x. Undefined names, conflicts and cycles are errors;
/// they are never treated as unknown functions that might cancel.
fn expand(
    text: &str,
    definitions: &HashMap<char, String>,
    conflicts: &HashSet<char>,
    stack: &mut Vec<char>,
    depth: usize,
) -> Result<String, StepError> {
    if depth > MAX_DEPTH {
        return Err(StepError::GivenForm);
    }
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.chars().count() == 1 && word != "x" {
                let mut open = at;
                while open < chars.len() && chars[open].is_whitespace() {
                    open += 1;
                }
                if chars.get(open) == Some(&'(') {
                    let close = matching_close(&chars, open).ok_or(StepError::GivenForm)?;
                    let name = word.chars().next().unwrap_or('x');
                    if conflicts.contains(&name) {
                        return Err(StepError::ConflictingGiven);
                    }
                    let Some(body) = definitions.get(&name) else {
                        return Err(StepError::UnknownGiven);
                    };
                    if stack.contains(&name) {
                        return Err(StepError::CircularGiven);
                    }
                    stack.push(name);
                    let argument: String = chars[open + 1..close].iter().collect();
                    let argument = expand(&argument, definitions, conflicts, stack, depth + 1)?;
                    let body = expand(body, definitions, conflicts, stack, depth + 1)?;
                    stack.pop();
                    // Refuse on the estimated substituted length before
                    // building it: a body with thousands of `x`s times a
                    // long argument would otherwise allocate megabytes
                    // past the cap before the check below could refuse.
                    let copies = count_x(&body);
                    let substituted = body.len() + copies * (argument.len() + 2);
                    if out.len() + 2 + substituted > MAX_EXPANDED {
                        return Err(StepError::GivenForm);
                    }
                    let body = replace_x(&body, &argument);
                    out.push('(');
                    out.push_str(&body);
                    out.push(')');
                    if out.len() > MAX_EXPANDED {
                        return Err(StepError::GivenForm);
                    }
                    at = close + 1;
                    continue;
                }
            }
            out.push_str(&word);
            continue;
        }
        out.push(chars[at]);
        at += 1;
    }
    if out.len() > MAX_EXPANDED {
        Err(StepError::GivenForm)
    } else {
        Ok(out)
    }
}

/// How many standalone `x` words `replace_x` would substitute. Mirrors the
/// word scan there so the caller can bound the product before building it.
fn count_x(text: &str) -> usize {
    let chars: Vec<char> = text.chars().collect();
    let mut count = 0;
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            if chars[start..at] == ['x'] {
                count += 1;
            }
        } else {
            at += 1;
        }
    }
    count
}

fn replace_x(text: &str, argument: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut at = 0;
    while at < chars.len() {
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word == "x" {
                out.push('(');
                out.push_str(argument);
                out.push(')');
            } else {
                out.push_str(&word);
            }
        } else {
            out.push(chars[at]);
            at += 1;
        }
    }
    out
}

fn matching_close(chars: &[char], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (at, c) in chars.iter().enumerate().skip(open) {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}
