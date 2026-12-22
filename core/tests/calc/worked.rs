//! The rest of a question: steps the checker proves, all the way to the
//! answer, or nothing at all.

use smartnotes::check::{check, LineState};
use smartnotes::worked::{rest, why};

pub(crate) fn lines(page: &[&str]) -> Vec<String> {
    rest(page).into_iter().map(|s| s.line).collect()
}

/// Every step shown is one the checker calls right under the page.
pub(crate) fn proved(page: &[&str]) {
    let steps = lines(page);
    let mut whole = page.to_vec();
    whole.extend(steps.iter().map(String::as_str));
    for (i, state) in check(&whole).lines.iter().enumerate().skip(page.len()) {
        assert!(!matches!(state, LineState::Premise | LineState::Wrong { .. } | LineState::Carried { .. } | LineState::Unsupported(_)), "{whole:?} line {i}: {state:?}");
    }
}

#[test]
fn equations_are_worked_one_move_to_a_line() {
    let cases: &[(&str, &[&str])] = &[
        ("2x + 6 = 14", &["2x = 8", "x = 4"]),
        ("3(x - 2) + 4 = 13", &["3x - 6 + 4 = 13", "3x - 2 = 13", "3x = 15", "x = 5"]),
        ("5x - 3 = 2x + 9", &["3x - 3 = 9", "3x = 12", "x = 4"]),
        ("x/3 = 4", &["x = 12"]),
        ("7 = 2x + 1", &["2x + 1 = 7", "2x = 6", "x = 3"]),
        ("2t + 1 = 7", &["2t = 6", "t = 3"]),
        ("5 - x = 2", &["-x = -3", "x = 3"]),
        ("x/2 + 1/3 = 4", &["3x + 2 = 24", "3x = 22", "x = 22/3"]),
        ("x^2 - 5x + 6 = 0", &["(x - 2)(x - 3) = 0", "x - 2 = 0 or x - 3 = 0", "x = 2 or x = 3"]),
        ("x^2 - 5x = -6", &["x^2 - 5x + 6 = 0", "(x - 2)(x - 3) = 0", "x - 2 = 0 or x - 3 = 0", "x = 2 or x = 3"]),
        ("2x^2 - 5x - 3 = 0", &["(2x + 1)(x - 3) = 0", "2x + 1 = 0 or x - 3 = 0", "x = -1/2 or x = 3"]),
        ("(x - 2)(x + 5) = 0", &["x + 5 = 0 or x - 2 = 0", "x = -5 or x = 2"]),
        ("x^2 - 4x = 0", &["x(x - 4) = 0", "x = 0 or x - 4 = 0", "x = 0 or x = 4"]),
        ("x^2 + 6x + 9 = 0", &["(x + 3)^2 = 0", "x = -3"]),
        ("2x^2 - 18 = 0", &["2x^2 = 18", "x^2 = 9", "x = 3 or x = -3"]),
        ("x^2 = 12", &["x = 2sqrt(3) or x = -2sqrt(3)"]),
        ("x^2 - 4x + 1 = 0", &["x = (4 + sqrt(12))/2 or x = (4 - sqrt(12))/2", "x = 2 + sqrt(3) or x = 2 - sqrt(3)"]),
        ("x - 2 = 0 or x - 3 = 0", &["x = 2 or x = 3"]),
    ];
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(&[from]);
        let got = lines(&[from]);
        if got != *want {
            off.push(format!("{from}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn the_rest_goes_on_from_the_last_line() {
    assert_eq!(lines(&["2x + 6 = 14", "2x = 8"]), ["x = 4"]);
    assert!(lines(&["2x + 6 = 14", "2x = 8", "x = 4"]).is_empty(), "nothing is left");
}

#[test]
fn a_question_that_cannot_be_finished_shows_nothing() {
    for page in ["", "x + y = 3", "x^2 = -4", "x = x", "x = x + 1", "x^2 + x + 1 = 0", "hello", "x > 3", "x^5 - x = 1"] {
        assert!(lines(&[page]).is_empty(), "{page}: {:?}", lines(&[page]));
    }
}

#[test]
fn each_step_says_what_was_done() {
    let steps = rest(&["3(t - 2) + 4 = 13"]);
    let words: Vec<&str> = steps.iter().map(|s| s.why.as_str()).collect();
    assert_eq!(words, ["Multiply out the brackets.", "Collect like terms.", "Add 2 to both sides.", "Divide both sides by 3."]);
    let of = |a, b| why(a, b).unwrap_or_else(|| panic!("{a} -> {b} has no one name"));
    assert_eq!(of("2x + 6 = 14", "2x = 8"), "Subtract 6 from both sides.");
    assert_eq!(of("2t = 8", "t = 4"), "Divide both sides by 2.");
    assert_eq!(of("5t = 2t + 9", "3t = 9"), "Subtract 2t from both sides.");
    assert_eq!(of("x^2 - 5x + 6 = 0", "(x - 2)(x - 3) = 0"), "Factor.");
    assert_eq!(of("(x - 2)(x - 3) = 0", "x = 2 or x = 3"), "One of the factors must be zero.");
    assert_eq!(why("3(x - 2) + 4 = 13", "x = 5"), None, "several moves at once have no one name");
}
