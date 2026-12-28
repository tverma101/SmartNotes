//! Lines that ask where a function has a value: `f(x) = 0`, `f(x) = g(x)`,
//! `f'(c) = 3`. They claim nothing by themselves, so each is read as the
//! equation it stands for, and the lines below are judged as solving it.

use crate::math::{check_step, parse, sole_letter, FunctionScope, NameUses, Step};

/// The line each of these stands for, and None for every other line.
pub(crate) fn read(lines: &[&str]) -> Vec<Option<String>> {
    let mut out: Vec<Option<String>> = Vec::with_capacity(lines.len());
    let (mut uses, mut functions) = (NameUses::default(), FunctionScope::stated(lines));
    for (at, line) in lines.iter().enumerate() {
        if let Some(scope) = uses.go_on(&functions, lines, at, line) {
            functions = scope;
        }
        let asked = call(line.split('=').next().unwrap_or("")).and_then(|_| {
            let above = over(&lines[..at], &out);
            let scope = uses.scope(&above, at);
            // A box lists the definitions its run needs after the run.
            let around = || {
                let lines = [&above[..], &lines[at + 1..]].concat();
                equation(line, &lines, &uses.scope(&lines, at))
            };
            equation(line, &above, &scope).or_else(|| set(line, lines.get(at + 1)?, &scope)).or_else(around)
        });
        out.push(asked);
    }
    out
}

/// The lines with what they stand for put in.
pub(crate) fn over<'a>(lines: &[&'a str], read: &'a [Option<String>]) -> Vec<&'a str> {
    lines.iter().zip(read).map(|(line, read)| read.as_deref().unwrap_or(line)).collect()
}

/// `f''(c)` as its name, its number of primes and its letter.
fn call(text: &str) -> Option<(char, u8, char)> {
    let text: Vec<char> = text.chars().filter(|c| !c.is_whitespace()).collect();
    let primes = text.get(1..)?.iter().take_while(|c| **c == '\'').count();
    let [name, .., '(', letter, ')'] = text[..] else { return None };
    let fits = text.len() == 4 + primes && primes <= 2 && name.is_ascii_alphabetic() && letter.is_ascii_lowercase() && letter != 'e';
    fits.then_some((name, primes as u8, letter))
}

fn equation(line: &str, above: &[&str], scope: &FunctionScope) -> Option<String> {
    let (left, right) = line.split_once('=')?;
    let right = right.trim();
    let (name, order, letter) = call(left)?;
    if right.is_empty() || right.contains(['=', '≈', '<', '>', '≤', '≥', ',', '±']) || right.contains(" or ") {
        return None;
    }
    let param = scope.letter_of(name)?;
    // `f'(x) = 3` has its own reading, beside the derivative it may state.
    if order > 0 && letter == param {
        return None;
    }
    let number = !right.contains('x') && sole_letter(&[right]).is_none() && parse(right).is_ok_and(|e| !e.names_x());
    // `v(t) = s'(t)` says what `v` is.
    let other = call(right).filter(|(other, slope, at)| *other != name && *slope == order && *at == letter);
    if !number && other.is_none() {
        // `f'(c) = 3c^2 - 1` is the derivative, read at another letter.
        let own = order > 0 && sole_letter(&[right]) == Some(letter);
        return own.then(|| format!("{name}{}({param}) = {}", "'".repeat(order.into()), put(right, letter, param)));
    }
    if number && order == 1 {
        if let Some(average) = above.iter().rev().find_map(|line| scope.average_slope(name, line, right)) {
            return Some(format!("{name}'({letter}) = {average}"));
        }
    }
    let body = scope.body_at(name, order)?;
    // A logarithm's slope goes on where the logarithm has stopped, so its
    // equation alone would allow a point that is not on the curve.
    if order > 0 && ["ln", "log"].iter().any(|word| scope.body_at(name, 0).is_none_or(|body| body.contains(word))) {
        return None;
    }
    let right = match other {
        Some((other, ..)) => out_of_x(&scope.body_at(other, order)?, letter)?,
        None => right.to_string(),
    };
    Some(format!("{} = {right}", out_of_x(&body, letter)?))
}

/// `f'(x) = 4` where nothing above has the derivative. It says the slope is
/// 4 everywhere, unless the line under it starts solving for where.
fn set(line: &str, next: &str, scope: &FunctionScope) -> Option<String> {
    let (equation, _) = slope(line, scope)?;
    (check_step(&equation, next) == Step::Right).then_some(equation)
}

/// The equation `f'(x) = 4` sets, and what was done to write it.
pub(crate) fn slope(line: &str, scope: &FunctionScope) -> Option<(String, String)> {
    let (left, right) = line.split_once('=')?;
    let (name, order, letter) = call(left)?;
    let number = parse(right).ok().filter(|e| !e.names_x())?.constant()?;
    if order == 0 || number.is_zero() || scope.letter_of(name)? != letter || sole_letter(&[right]).is_some() {
        return None;
    }
    let body = out_of_x(&scope.body_at(name, order)?, letter)?;
    Some((format!("{body} = {}", right.trim()), format!("Differentiate {name}({letter}).")))
}

/// What was done to write out the equation that `line` asks.
pub(crate) fn why(line: &str) -> Option<String> {
    let (left, right) = line.split_once('=')?;
    let (name, order, letter) = call(left)?;
    Some(match (order, call(right)) {
        (0, None) => format!("Put in {name}({letter})."),
        (0, Some((other, ..))) => format!("Put in {name}({letter}) and {other}({letter})."),
        _ => format!("Differentiate {name}, and put in {letter}."),
    })
}

pub(crate) fn out_of_x(body: &str, letter: char) -> Option<String> {
    let out = put(body, 'x', letter);
    (letter == 'x' || !out.contains('x')).then_some(out)
}

/// `text` with the letter `from` written as `to`.
fn put(text: &str, from: char, to: char) -> String {
    let chars: Vec<char> = text.chars().collect();
    let joined = |at: Option<usize>| at.and_then(|at| chars.get(at)).is_some_and(|c| c.is_alphabetic());
    chars.iter().enumerate().map(|(at, c)| if *c == from && !joined(at.checked_sub(1)) && !joined(Some(at + 1)) { to } else { *c }).collect()
}
