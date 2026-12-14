//! Colon proportions with one unknown.
//!
//! The algebra lane reads one variable, `x`. A line such as `2:3 = x:6` is
//! rewritten to `(2)/(3) = (x)/(6)` for proof, and a written `a` is rewritten
//! to `x` for the pair. Two names, or an unknown on both sides, stay grey.

use super::*;

struct Proportion {
    equation: String,
    name: char,
}

/// Whether a line is a one-unknown colon proportion.
pub(crate) fn is_proportion_claim(input: &str) -> bool {
    proportion(input).is_some()
}

/// Normalize a pair when one line is a one-unknown colon proportion.
pub(crate) fn normalize_pair(previous: &str, current: &str) -> Option<(String, String, char)> {
    if !previous.contains(':') && !current.contains(':') {
        return None;
    }
    let prev = proportion(previous);
    let cur = proportion(current);
    if prev.is_none() && cur.is_none() {
        return None;
    }
    let name = match (prev.as_ref().map(|p| p.name), cur.as_ref().map(|p| p.name)) {
        (Some(a), Some(b)) if a != b => return None,
        (Some(a), _) | (_, Some(a)) => a,
        (None, None) => return None,
    };
    for line in [previous, current] {
        if names(line).iter().any(|(_, _, found)| *found != name) {
            return None;
        }
    }
    Some((
        prev.map_or_else(|| rename(previous, name), |p| p.equation),
        cur.map_or_else(|| rename(current, name), |p| p.equation),
        name,
    ))
}

/// Put the written name back into a counterexample proved with `x`.
pub(crate) fn restore(step: Step, name: char) -> Step {
    if name == 'x' {
        return step;
    }
    match step {
        Step::Wrong { mut counterexample } => {
            for (written, _) in &mut counterexample.values {
                if *written == 'x' {
                    *written = name;
                }
            }
            Step::Wrong { counterexample }
        }
        other => other,
    }
}

fn proportion(line: &str) -> Option<Proportion> {
    // A pure fraction ratio is already the algebra lane's job.
    if !line.contains(':') {
        return None;
    }
    let (left, right) = split_exact_equality(line.trim())?;
    let (a, b) = ratio_parts(left)?;
    let (c, d) = ratio_parts(right)?;
    let mut name = None;
    let mut parts = [""; 4];
    for (at, slot) in [a, b, c, d].into_iter().enumerate() {
        if let Some(found) = unknown_slot(slot) {
            if name.replace(found).is_some() {
                return None;
            }
            parts[at] = "x";
        } else if is_number(slot) {
            parts[at] = slot.trim();
        } else {
            return None;
        }
    }
    // Build the equation only for a one-unknown proportion, so a plain
    // numeric ratio such as `2:3 = 4:6` allocates nothing here.
    Some(Proportion {
        equation: format!(
            "({}) / ({}) = ({}) / ({})",
            parts[0], parts[1], parts[2], parts[3]
        ),
        name: name?,
    })
}

fn ratio_parts(side: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut colon = None;
    let mut slash = None;
    for (at, c) in side.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ':' if depth == 0 && colon.is_some() => return None,
            ':' if depth == 0 => colon = Some(at),
            '/' if depth == 0 && slash.is_some() => return None,
            '/' if depth == 0 => slash = Some(at),
            _ => {}
        }
    }
    let at = match (colon, slash) {
        (Some(at), None) | (None, Some(at)) => at,
        _ => return None,
    };
    let left = side[..at].trim();
    let right = side[at + 1..].trim();
    if left.is_empty() || right.is_empty() {
        None
    } else {
        Some((left, right))
    }
}

fn unknown_slot(slot: &str) -> Option<char> {
    let slot = slot.trim();
    if slot == "θ" || slot.eq_ignore_ascii_case("theta") {
        return Some('θ');
    }
    let mut chars = slot.chars();
    let c = chars.next()?;
    if chars.next().is_some()
        || !c.is_ascii_alphabetic()
        || reserved(c)
        || is_number(slot)
    {
        return None;
    }
    Some(c)
}

/// Names that already mean something other than a free unknown, matching the
/// one-free-name rule from the unknown-letter lane. `x` is the checker's own
/// variable and is allowed here.
fn reserved(c: char) -> bool {
    matches!(c, 'y' | 'Y' | 'e' | 'E' | 'i' | 'I' | 'C' | 'P')
}

fn is_number(slot: &str) -> bool {
    parse(slot.trim()).is_ok_and(|expr| !expr.has_special() && expr.constant().is_some())
}

fn names(line: &str) -> Vec<(usize, usize, char)> {
    let chars: Vec<char> = line.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        if chars[at] == 'θ' {
            if free(&chars, at, at + 1) {
                out.push((at, at + 1, 'θ'));
            }
            at += 1;
            continue;
        }
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let word: String = chars[start..at].iter().collect();
            if word.eq_ignore_ascii_case("theta") && free(&chars, start, at) {
                out.push((start, at, 'θ'));
            } else if at - start == 1 {
                let c = chars[start];
                if !reserved(c) && free(&chars, start, at) {
                    out.push((start, at, c));
                }
            }
            continue;
        }
        at += 1;
    }
    out
}

fn free(chars: &[char], start: usize, end: usize) -> bool {
    if start > 0 && chars[start - 1] == '_' {
        return false;
    }
    if end < chars.len() && chars[end] == '_' {
        return false;
    }
    let mut at = end;
    while at < chars.len() && chars[at] == ' ' {
        at += 1;
    }
    !matches!(chars.get(at), Some('(' | '['))
}

fn rename(line: &str, name: char) -> String {
    if name == 'x' {
        return line.to_string();
    }
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let mut at = 0;
    for (start, end, found) in names(line) {
        if found != name || start < at {
            continue;
        }
        out.extend(chars[at..start].iter().copied());
        out.push('x');
        at = end;
    }
    out.extend(chars[at..].iter().copied());
    out
}
