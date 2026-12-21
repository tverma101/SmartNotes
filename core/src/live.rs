//! Live answers for handwriting: what a line ending in a bare `=` comes
//! to, shown grey as the writer finishes it.
//!
//! The arithmetic is [`crate::words::answer`]'s, the same evaluation a
//! typed sum gets, exact where it can be. An answer is offered only from
//! a confident reading whose every alternative reading gives the same
//! answer: a variable, a partial expression, or a division by zero is
//! never answered, and neither is a guess between readings. The answer is
//! a drawn hint, not a verdict and not ink: it is never saved, exported or
//! selectable, carries no green or red, and vanishes with the ink it was
//! read from.

use crate::words;

/// The answer one handwritten line shows, if any. `main` is the line's
/// confident transcript, `alternatives` its other readings after
/// translation (`None` for one the reader's format cannot translate).
/// Every alternative must translate and give the same answer, or there is
/// no answer. When `strip_number` is set, a written question number at
/// the line's head ("1. 12×4=") is set aside first, as the checker sets
/// it aside; the rest must still hold an operator, never a bare number
/// that a decimal point could be hiding in.
pub fn answer(main: &str, alternatives: &[Option<String>], strip_number: bool) -> Option<String> {
    let value = arithmetic_answer(main, strip_number)?;
    for alternative in alternatives {
        if arithmetic_answer(alternative.as_deref()?, strip_number).as_deref() != Some(value.as_str()) {
            return None;
        }
    }
    Some(value)
}

fn arithmetic_answer(text: &str, strip_number: bool) -> Option<String> {
    let text = strip(text, strip_number)?;
    // The typed sum evaluator removes all whitespace. A digit gap still
    // present in the translated handwriting can separate a whole number
    // from its fraction; don't silently turn 2 1/2 into 21/2.
    let parts = text.split_whitespace();
    let digit_gap = parts.clone().zip(parts.skip(1)).any(|(left, right)| {
        left.as_bytes().last().is_some_and(u8::is_ascii_digit)
            && right.as_bytes().first().is_some_and(u8::is_ascii_digit)
    });
    if digit_gap { return None; }
    words::answer(&text)
}

fn strip(text: &str, strip_number: bool) -> Option<String> {
    let text = text.trim();
    if !strip_number {
        // words::answer itself refuses anything that is not a complete
        // numeric expression ending in a bare '=', but a second '=' would
        // let it answer only the tail, so refuse an equation outright. A
        // possible question number is refused too: "1. 12×4=" read as the
        // decimal 1.12×4 is a guess unless we are told to set the number
        // aside, as the first line of an automatic question is.
        if number_prefix(text).is_some() {
            return None;
        }
        return (text.matches('=').count() == 1).then(|| text.to_string());
    }
    match number_prefix(text) {
        Some(at) => {
            let rest = &text[at..];
            let operator = rest.chars().any(|c| "+-*/×·÷^−–".contains(c));
            (operator && rest.matches('=').count() == 1).then(|| rest.to_string())
        }
        None => (text.matches('=').count() == 1).then(|| text.to_string()),
    }
}

/// The answer for every line of a read question, aligned with `texts`.
/// `strip` marks the lines whose written question number may be set
/// aside (the first line of each automatic question).
pub fn answers(texts: &[String], alternatives: &[Vec<Option<String>>], strip: &[bool]) -> Vec<Option<String>> {
    texts
        .iter()
        .enumerate()
        .map(|(i, text)| answer(text, alternatives.get(i).map(Vec::as_slice).unwrap_or(&[]), strip.get(i).copied().unwrap_or(false)))
        .collect()
}

/// The byte index where the mathematics after a written question number
/// starts, if `text` opens with one: one or two digits, a dot or a closing
/// bracket, then a blank ("1. 2x+6=14", "2) x=4"). A point with no blank
/// after it belongs to the number it follows, so "1.5x=3" has no prefix.
pub(crate) fn number_prefix(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut at = 0;
    while at < bytes.len() && bytes[at].is_ascii_digit() && at < 2 {
        at += 1;
    }
    if at == 0 || at >= bytes.len() || !matches!(bytes[at], b'.' | b')') {
        return None;
    }
    at += 1;
    let blank = at;
    while at < bytes.len() && (bytes[at] == b' ' || bytes[at] == b'\t') {
        at += 1;
    }
    if at == blank || at >= bytes.len() {
        return None;
    }
    Some(at)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn some(texts: &[&str]) -> Vec<Option<String>> {
        texts.iter().map(|t| Some(t.to_string())).collect()
    }

    #[test]
    fn a_bare_equals_gets_the_typed_answer() {
        assert_eq!(answer("12×4=", &[], false).as_deref(), Some("48"));
        assert_eq!(answer("12×4 =", &some(&["12×4="]), false).as_deref(), Some("48"));
        assert_eq!(answer("1/2+1/4=", &[], false).as_deref(), Some("0.75"));
        assert_eq!(answer("3+4*2=", &[], false).as_deref(), Some("11"));
    }

    #[test]
    fn only_a_complete_numeric_expression_is_answered() {
        for text in ["2x=", "x+1=", "12×=", "12×4", "12×4=48", "1/0=", "12×4==", "=48"] {
            assert_eq!(answer(text, &[], false), None, "{text}");
        }
    }

    #[test]
    fn a_disagreeing_alternative_drops_the_answer() {
        assert_eq!(answer("12×4=", &some(&["12×9="]), false), None);
        assert_eq!(answer("12×4=", &some(&["2x="]), false), None, "an alternative with no answer refuses");
        assert_eq!(answer("12×4=", &[None], false), None, "an untranslatable alternative refuses");
        assert_eq!(answer("12×4=", &some(&["12×4 ="]), false).as_deref(), Some("48"));
    }

    #[test]
    fn a_question_number_is_set_aside_only_when_asked() {
        assert_eq!(answer("1. 12×4=", &[], true).as_deref(), Some("48"));
        assert_eq!(answer("1. 12×4=", &[], false), None);
        assert_eq!(answer("12) 3+4=", &some(&["12) 3+4="]), true).as_deref(), Some("7"));
        assert_eq!(answer("1. 5=", &[], true), None, "a bare number after the point may be a decimal");
        assert_eq!(answer("1.5×2=", &[], true).as_deref(), Some("3"), "no blank, no number");
    }
}
