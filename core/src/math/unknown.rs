//! One written unknown under another name.
//!
//! The exact rules read one variable, `x`. A student may write any single
//! letter, or `theta`, for that same unknown. This module finds the one
//! free name in a box so the derivation checker can read it as `x` for
//! proof and put the written name back into any counterexample.
//!
//! The rule is deliberately narrow: every line must name the same one free
//! name. A second name, a reserved name, or a box with a structured claim
//! that names a free symbol leaves the whole box exactly as it was.
//! The rewrite is only a spelling for the checker; the stored and rendered
//! line is never changed.

use super::{
    is_complex_claim, is_coord_formula, is_coord_value_claim, is_definition_line, is_derivative,
    is_mat172_claim,
    is_discrete_claim, is_discrete_definition, is_discrete_set_claim, is_division_claim,
    is_given_claim, is_improper_claim, is_integral_claim, is_matrix_claim, is_method_claim,
    is_multivar_claim, is_probability_claim, is_probability_model_line, is_sequence_claim,
    is_sequence_list, is_sequence_subscript, is_series_claim, is_stats_claim, is_stats_declaration,
    is_taylor_claim, is_unit_claim, is_vector_claim, MAX_LINE_BYTES,
};

/// The one free name a box writes for its unknown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unknown {
    /// One Latin letter, as written.
    Letter(char),
    /// `theta` or the Greek letter, both read as the same angle.
    Theta,
}

impl Unknown {
    /// The name to put back into evidence.
    pub(crate) fn written(self) -> char {
        match self {
            Unknown::Letter(c) => c,
            Unknown::Theta => 'θ',
        }
    }
}

/// The one free name in `lines`, or `None` when the box must keep its
/// written names. A name is free when it is a single letter outside a
/// subscript and not a function name. A box with a reserved name, a
/// second free name, or a structured claim that names a free symbol keeps
/// every name as written.
pub(crate) fn one_unknown(lines: &[&str]) -> Option<Unknown> {
    if lines.iter().any(|line| line.trim().len() > MAX_LINE_BYTES) {
        return None;
    }
    // Most boxes already use `x`, or hold no free name at all. Both miss
    // the normalisation without building a name list; the slow path is
    // only for a box that may really write another letter.
    let mut found = None;
    // Bare `d = ...` / `r = ...` lines are sequence parameters only when the
    // box actually states a sequence (listed start, subscript claim, or given).
    let has_sequence = lines
        .iter()
        .any(|line| is_sequence_list(line) || is_sequence_subscript(line) || is_definition_line(line));
    // Reuse both buffers across lines: the common box has several lines and
    // must not allocate a name list for each one.
    let mut chars = Vec::new();
    let mut line_names = Vec::new();
    for line in lines {
        let (free_x, letters) = quick_scan(line);
        if free_x {
            return None;
        }
        if !letters {
            continue;
        }
        names_into(line, &mut line_names, &mut chars);
        if line_names.is_empty() {
            continue;
        }
        if structured(line, has_sequence) {
            return None;
        }
        for &(_, _, name) in &line_names {
            match found {
                None => found = Some(name),
                Some(seen) if seen == name => {}
                Some(_) => return None,
            }
        }
    }
    let found = found?;
    if let Unknown::Letter(c) = found {
        if reserved(c) {
            return None;
        }
    }
    Some(found)
}

/// `line` with the free name spelled as the checker's `x`.
pub(crate) fn rewrite(line: &str, unknown: Unknown) -> String {
    rewrite_inner::<false>(line, unknown).0
}

/// `line` with the free name spelled as `x`, plus a map from each rewritten
/// character to its character index in `line`. Hints use the map to splice a
/// repair back into the student's original spelling.
pub(crate) fn rewrite_with_map(line: &str, unknown: Unknown) -> (String, Vec<usize>) {
    rewrite_inner::<true>(line, unknown)
}

fn rewrite_inner<const MAP: bool>(line: &str, unknown: Unknown) -> (String, Vec<usize>) {
    let chars: Vec<char> = line.chars().collect();
    let mut out = String::with_capacity(line.len());
    let mut map = Vec::new();
    if MAP {
        map.reserve(chars.len());
    }
    let mut at = 0;
    for (start, end, name) in names(line) {
        if name != unknown || start < at {
            continue;
        }
        out.extend(chars[at..start].iter().copied());
        if MAP {
            map.extend(at..start);
        }
        out.push('x');
        if MAP {
            map.push(start);
        }
        at = end;
    }
    out.extend(chars[at..].iter().copied());
    if MAP {
        map.extend(at..chars.len());
    }
    (out, map)
}

/// Find a free `x` and any letter in one pass. A box that already writes
/// the checker's own variable cannot be one-unknown work: `x` is either
/// the only name (reserved) or one of several.
fn quick_scan(line: &str) -> (bool, bool) {
    let bytes = line.as_bytes();
    let mut letters = false;
    for (at, &byte) in bytes.iter().enumerate() {
        if !byte.is_ascii_alphabetic() {
            continue;
        }
        letters = true;
        if matches!(byte, b'x' | b'X') && free_x_at(line, at) {
            return (true, letters);
        }
    }
    (false, letters || line.contains('θ'))
}

fn free_x_at(line: &str, at: usize) -> bool {
    let is_name_char = |c: char| c.is_alphabetic() || c == '_';
    if line[..at].chars().next_back().is_some_and(is_name_char) {
        return false;
    }
    let after = &line[at + 1..];
    if after.chars().next().is_some_and(is_name_char) {
        return false;
    }
    let next = after.trim_start_matches(' ').as_bytes().first().copied();
    !matches!(next, Some(b'(' | b'['))
}

/// Reserved names already mean something other than an unknown.
fn reserved(c: char) -> bool {
    matches!(c, 'x' | 'X' | 'y' | 'Y' | 'e' | 'E' | 'i' | 'I' | 'C' | 'P')
}

/// Whether a claim uses a name for its own structure. A box with any
/// such line keeps its names: rewriting the line could change what the
/// claim means. Limits and applications still name their one variable
/// freely, so they are not here.
fn structured(line: &str, has_sequence: bool) -> bool {
    let line = line.trim();
    is_derivative(line)
        || is_integral_claim(line)
        || is_improper_claim(line)
        || is_series_claim(line)
        || is_sequence_subscript(line)
        || (has_sequence && is_sequence_claim(line))
        || is_taylor_claim(line)
        || is_given_claim(line)
        || is_definition_line(line)
        || is_unit_claim(line)
        || is_discrete_definition(line)
        || is_discrete_set_claim(line)
        || is_discrete_claim(line)
        || is_probability_claim(line)
        || is_probability_model_line(line)
        || is_stats_claim(line)
        || is_stats_declaration(line)
        || is_multivar_claim(line)
        || is_matrix_claim(line)
        || is_vector_claim(line)
        || is_coord_value_claim(line)
        || is_coord_formula(line)
        || is_complex_claim(line)
        || is_mat172_claim(line)
        || is_division_claim(line)
        || is_method_claim(line)
}

/// Whether the single-letter `'a'` at `start` is the English article in
/// `... has a local minimum/maximum ...`, not a mathematical variable.
fn is_english_article(chars: &[char], start: usize) -> bool {
    if !chars[start].eq_ignore_ascii_case(&'a') {
        return false;
    }
    let before: String = chars[..start].iter().collect();
    let after: String = chars[start + 1..].iter().collect();
    let b = before.trim_end();
    let a = after.trim_start();
    // `get`, because the cut may land inside a sign like `×` or `π`.
    let ends_has = b.len() >= 3
        && b.get(b.len() - 3..).is_some_and(|word| word.eq_ignore_ascii_case("has"))
        && (b.len() == 3 || !b.as_bytes()[b.len() - 4].is_ascii_alphabetic());
    let starts_local = a.get(..5).is_some_and(|word| word.eq_ignore_ascii_case("local"))
        && (a.len() == 5 || !a.as_bytes()[5].is_ascii_alphabetic());
    ends_has && starts_local
}

/// Every free name in `line`, with its character span. A word of two or
/// more letters is never a name, except the word `theta`.
fn names(line: &str) -> Vec<(usize, usize, Unknown)> {
    let mut out = Vec::new();
    let mut chars = Vec::new();
    names_into(line, &mut out, &mut chars);
    out
}

fn names_into(line: &str, out: &mut Vec<(usize, usize, Unknown)>, chars: &mut Vec<char>) {
    out.clear();
    chars.clear();
    chars.extend(line.chars());
    let mut at = 0;
    while at < chars.len() {
        if chars[at] == 'θ' {
            if free(chars, at, at + 1) {
                out.push((at, at + 1, Unknown::Theta));
            }
            at += 1;
            continue;
        }
        if chars[at].is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_alphabetic() {
                at += 1;
            }
            let is_theta = chars[start..at] == ['t', 'h', 'e', 't', 'a'];
            if is_theta && free(chars, start, at) {
                out.push((start, at, Unknown::Theta));
            } else if at - start == 1 && free(chars, start, at) && !is_english_article(chars, start) {
                out.push((start, at, Unknown::Letter(chars[start])));
            }
            continue;
        }
        at += 1;
    }
}

/// Whether a name at `start..end` is a free unknown: not a subscript, not
/// the head of a function call, and not glued to a longer name.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_box_with_one_free_name_gets_that_name() {
        assert_eq!(
            one_unknown(&["a^2 + 3^2 = 5^2", "a = 4 or a = -4"]),
            Some(Unknown::Letter('a'))
        );
        assert_eq!(
            one_unknown(&["2n + 3 = 11", "n = 4"]),
            Some(Unknown::Letter('n'))
        );
        assert_eq!(
            one_unknown(&["sin(theta) = 1/2", "theta = pi/6"]),
            Some(Unknown::Theta)
        );
        assert_eq!(
            one_unknown(&["sin(θ) = 1/2", "θ = pi/6"]),
            Some(Unknown::Theta)
        );
    }

    #[test]
    fn a_second_name_or_a_reserved_name_keeps_the_box_as_it_was() {
        assert_eq!(one_unknown(&["x + a = 5", "a = 5 - x"]), None);
        assert_eq!(one_unknown(&["x^2 = 4", "x = 2 or x = -2"]), None);
        assert_eq!(one_unknown(&["i^2 = -1"]), None);
        assert_eq!(one_unknown(&["y = 3"]), None);
    }

    #[test]
    fn a_structured_claim_keeps_the_name_for_its_own_role() {
        assert_eq!(one_unknown(&["sum_{n=1}^10 n = 55"]), None);
        assert_eq!(one_unknown(&["int_0^1 t^2 dt = 1/3"]), None);
        assert_eq!(one_unknown(&["5 m = 500 cm"]), None);
        assert_eq!(one_unknown(&["given f(a) = a^2", "f(3) = 9"]), None);
        assert_eq!(one_unknown(&["A = pi*r^2", "r = 3", "A = 9*pi"]), None);
    }

    #[test]
    fn a_name_beside_a_wide_sign_is_still_read() {
        assert_eq!(one_unknown(&["A = 5 × 3"]), Some(Unknown::Letter('A')));
        assert_eq!(one_unknown(&["2a = 8", "a = 8 ÷ 2"]), Some(Unknown::Letter('a')));
        assert_eq!(one_unknown(&["−4a = 8", "a = −2"]), Some(Unknown::Letter('a')));
        // The article is still no name.
        assert_eq!(rewrite("a^2 has a local minimum", Unknown::Letter('a')), "x^2 has a local minimum");
    }

    #[test]
    fn rewrite_changes_only_the_free_name() {
        assert_eq!(
            rewrite("a^2 + 3^2 = 5^2", Unknown::Letter('a')),
            "x^2 + 3^2 = 5^2"
        );
        assert_eq!(rewrite("tan(a) = 1", Unknown::Letter('a')), "tan(x) = 1");
        assert_eq!(rewrite("theta = pi/6", Unknown::Theta), "x = pi/6");
        assert_eq!(rewrite("θ = pi/6", Unknown::Theta), "x = pi/6");
        assert_eq!(rewrite("tan(theta)", Unknown::Theta), "tan(x)");
    }

    #[test]
    fn rewrite_with_map_keeps_written_offsets() {
        let (line, map) = rewrite_with_map("theta = pi/6", Unknown::Theta);
        assert_eq!(line, "x = pi/6");
        assert_eq!((map[0], map[1], map[2]), (0, 5, 6));
    }
}
