//! Lines with `≈`. A rounded value is judged through the exact one it rounds:
//! each line comes back as the exact line that settles it, and the verdict on
//! that is the verdict on the line.

use crate::check::LineState;
use crate::math::{closed_roots, is_integral_claim, is_limit, is_subscript_name, names_var, parse, rounds_to, rounds_to_whole, sole_letter, substitute_var, StepError};

/// The exact line to judge for each `≈` line, and None for the others.
pub(crate) fn read(lines: &[&str]) -> Vec<Option<String>> {
    (0..lines.len()).map(|at| value(lines[at], &lines[..at])).collect()
}

/// The verdict on a `≈` line, from the one on its exact line.
pub(crate) fn settle(state: &mut LineState, line: &str) {
    match state {
        LineState::Wrong { .. } if to_whole(line) => *state = LineState::Unsupported(StepError::UnclearPrecision),
        LineState::Unsupported(StepError::Rounded) => *state = LineState::Proven,
        // Read as a premise, so nothing was judged.
        LineState::Premise => *state = LineState::Unsupported(StepError::NoEquals),
        _ => {}
    }
}

/// Whether a line rounds to a whole number. Its last place is not stated, so
/// `347 ≈ 350` may be to the nearest ten: it can be right, but never wrong.
pub(crate) fn to_whole(line: &str) -> bool {
    line.rsplit_once('≈').is_some_and(|(_, value)| crate::numeric::is_whole(value.trim().trim_start_matches('±')))
}

/// Whether a value rounds to a claim, to the places it writes.
fn rounds(actual: &str, claimed: &str) -> bool {
    rounds_to(actual, claimed) || rounds_to_whole(actual, claimed)
}

/// `ln(2) ≈ 0.693`, a limit, an integral or a Newton iterate, a function at
/// a number, or the answer of the equation above. Plain arithmetic has its own
/// rounding rule.
fn value(line: &str, above: &[&str]) -> Option<String> {
    if !line.contains('≈') || crate::numeric::is_relation(line) {
        return None;
    }
    if let Some(line) = answers(line, above).or_else(|| by_tangent(line, above)) {
        return Some(line);
    }
    let (left, right) = line.split_once('≈')?;
    let (left, right) = (left.trim(), right.trim());
    if left.is_empty() || right.parse::<f64>().is_err() {
        return None;
    }
    // `… = ln(2) ≈ 0.693`: the exact part is judged, where the last of it
    // does round that way.
    if let Some((_, last)) = left.rsplit_once('=').filter(|(_, last)| !last.contains('{')) {
        let closed = parse(last).is_ok_and(|e| !e.names_x());
        return (closed && rounds(last, right)).then(|| left.to_string());
    }
    let equal = format!("{left} = {right}");
    if is_limit(left) || is_limit(&equal) || is_integral_claim(&equal) || is_subscript_name(left) && !to_whole(line) {
        return Some(equal);
    }
    // `f(1.1)` is what its definition above comes to.
    let called = called(left, above);
    let text = called.as_deref().unwrap_or(left);
    if !parse(text).is_ok_and(|e| !e.names_x()) {
        return None;
    }
    if rounds(text, right) {
        return Some(format!("{text} = {text}"));
    }
    // A tangent line gives `f(4.5) ≈ 2.125`, near the value but not it
    // rounded: no mistake that can be shown.
    let tangent = above.iter().any(|line| definition(line).is_some_and(|(name, ..)| name == 'L') || line.contains('≈') && line.contains("(x"));
    (called.is_none() && !tangent && !to_whole(line)).then_some(equal)
}

/// `f(x) = body` as its name, letter and body.
fn definition(line: &str) -> Option<(char, char, &str)> {
    let (head, body) = line.split_once('=')?;
    let head: Vec<char> = head.trim().chars().collect();
    let [name, '(', letter, ')'] = head[..] else { return None };
    (name.is_ascii_alphabetic() && letter.is_ascii_alphabetic() && !body.contains(['=', '≈', '\''])).then(|| (name, letter, body.trim()))
}

/// `f(4.1)` with the definition of `f` put in, when that leaves a number.
fn called(text: &str, above: &[&str]) -> Option<String> {
    let mut chars = text.chars();
    let name = chars.next().filter(char::is_ascii_alphabetic)?;
    let point = chars.as_str().strip_prefix('(')?.strip_suffix(')')?;
    if point.contains(['(', ')']) || !parse(point).is_ok_and(|e| !e.names_x()) {
        return None;
    }
    let (_, letter, body) = above.iter().rev().filter_map(|line| definition(line)).find(|(other, ..)| *other == name)?;
    names_var(body, letter).then(|| substitute_var(body, letter, &format!("({point})")))
}

/// `f(4.1) ≈ L(4.1) = 2.025`: the tangent line's own value is what is claimed.
fn by_tangent(line: &str, above: &[&str]) -> Option<String> {
    let (left, right) = line.split_once('≈')?;
    let (near, claimed) = right.split_once('=')?;
    called(near.trim(), above)?;
    (!left.contains('=') && !claimed.contains(['=', '≈'])).then(|| right.trim().to_string())
}

/// `x ≈ 1.414 or x ≈ -1.414` under `x^2 = 2`: each decimal stands for the
/// answer it rounds, out of the nearest line above that has answers.
fn answers(line: &str, above: &[&str]) -> Option<String> {
    let listed = line.split_once('≈').and_then(|(name, value)| {
        let size = value.trim().strip_prefix('±')?;
        Some(format!("{name}≈ {size} or {name}≈ -{size}"))
    });
    let line = listed.as_deref().unwrap_or(line);
    let mut letter = None;
    let mut written = Vec::new();
    for piece in line.split(" or ") {
        let (name, value) = piece.split_once('≈')?;
        let mut name = name.trim().chars();
        let (Some(own), None) = (name.next().filter(char::is_ascii_alphabetic), name.next()) else { return None };
        if letter.is_some_and(|seen| seen != own) || value.trim().parse::<f64>().is_err() {
            return None;
        }
        letter = Some(own);
        written.push(value.trim().to_string());
    }
    let letter = letter?;
    let roots = above.iter().rev().take(12).filter(|line| !line.contains('≈')).find_map(|line| {
        let own = sole_letter(&[line]).unwrap_or('x') == letter && names_var(line, letter);
        own.then(|| closed_roots(line)).flatten().filter(|roots| !roots.is_empty())
    })?;
    let texts: Vec<String> = roots.iter().filter_map(crate::insight::render_nice).collect();
    let exact = |value: &String| {
        let found = texts.iter().find(|text| rounds(text, value));
        found.or((!crate::numeric::is_whole(value)).then_some(value)).map(|value| format!("{letter} = {value}"))
    };
    Some(written.iter().map(exact).collect::<Option<Vec<_>>>()?.join(" or "))
}
