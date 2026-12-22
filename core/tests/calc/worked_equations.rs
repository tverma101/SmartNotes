//! Equations worked out to their answers, and critical points through them.

use super::worked::{lines, proved};
use smartnotes::check::LineState;
use smartnotes::worked::rest;

fn all(cases: &[(&[&str], &[&str])]) {
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(from);
        let got = lines(from);
        if got != *want {
            off.push(format!("{from:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn exponentials_and_logarithms_are_undone_from_the_outside_in() {
    all(&[
        (&["3e^(2x) - 5 = 10"], &["3e^(2x) = 15", "e^(2x) = 5", "2x = ln(5)", "x = ln(5)/2"]),
        (&["e^(2x-1) = 4"], &["2x - 1 = ln(4)", "2x = ln(4) + 1", "x = (ln(4) + 1)/2"]),
        (&["e^(1-x) = 1/3"], &["1 - x = -ln(3)", "x = 1 + ln(3)"]),
        (&["100e^(0.05t) = 200"], &["e^(t/20) = 2", "t/20 = ln(2)", "t = 20ln(2)"]),
        (&["50e^(-2t) = 25"], &["e^(-2t) = 1/2", "-2t = -ln(2)", "t = ln(2)/2"]),
        (&["5*2^x = 40"], &["2^x = 8", "x = 3"]),
        (&["2^x = 5"], &["x = ln(5)/ln(2)"]),
        (&["ln(x-1) = 2"], &["x - 1 = e^2", "x = e^2 + 1"]),
        (&["2 - 3ln(x) = 5"], &["3 ln(x) = -3", "ln(x) = -1", "x = e^(-1)"]),
        (&["log_2(x) = 3"], &["x = 8"]),
        (&["e^(2x) = e^(x+1)"], &["2x = x + 1", "x = 1"]),
        (&["e^(x^2-1) = 1"], &["x^2 - 1 = 0", "x^2 = 1", "x = 1 or x = -1"]),
        (&["e^(2x) - e^x - 6 = 0"], &["(e^x + 2)(e^x - 3) = 0", "e^x = 3", "x = ln(3)"]),
        (&["ln(x)^2 - ln(x) - 2 = 0"], &["(ln(x) + 1)(ln(x) - 2) = 0", "ln(x) = -1 or ln(x) = 2", "x = e^(-1) or x = e^2"]),
        // ln(0) has no value, so `x = 0` is no answer.
        (&["2x ln(x) + x = 0"], &["x (2 ln(x) + 1) = 0", "2 ln(x) + 1 = 0", "2 ln(x) = -1", "ln(x) = -1/2", "x = e^(-1/2)"]),
        // Nothing solves this, and nothing is shown.
        (&["e^x = -1"], &[]),
    ]);
}

#[test]
fn higher_powers_and_letters_below_a_line_are_solved() {
    all(&[
        (&["x^3 = 4x"], &["x^3 - 4x = 0", "x(x + 2)(x - 2) = 0", "x = -2 or x = 0 or x = 2"]),
        (&["4x^3 - 8x = 0"], &["4x(x^2 - 2) = 0", "x = 0 or x^2 - 2 = 0", "x = 0 or x = sqrt(2) or x = -sqrt(2)"]),
        (&["x^3 + x = 0"], &["x(x^2 + 1) = 0", "x = 0"]),
        (&["3/(x+1) = 2"], &["3 = 2x + 2", "2x + 2 = 3", "2x = 1", "x = 1/2"]),
        (&["1/x + 1/(x+1) = 1"], &["2x + 1 = x^2 + x", "x^2 - x - 1 = 0", "x = (1 + sqrt(5))/2 or x = (1 - sqrt(5))/2"]),
        // Its only root is where it has no value.
        (&["x/(x-1) = 1/(x-1)"], &[]),
    ]);
}

/// Squaring lets an answer in that does not fit: it is shown, tried and
/// thrown out, and the last line is right.
#[test]
fn square_roots_are_got_alone_and_squared() {
    let cases: &[(&[&str], &[&str])] = &[
        (&["sqrt(2t+3) = 5"], &["2t + 3 = 25", "2t = 22", "t = 11"]),
        (&["2sqrt(x) - 1 = 0"], &["sqrt(x) = 1/2", "x = 1/4"]),
        (&["1 - 1/(2sqrt(x)) = 0"], &["2sqrt(x) - 1 = 0", "sqrt(x) = 1/2", "x = 1/4"]),
        (
            &["sqrt(x+2) = x"],
            &["x + 2 = x^2", "x^2 - x - 2 = 0", "(x + 1)(x - 2) = 0", "x + 1 = 0 or x - 2 = 0", "x = -1 or x = 2", "x = 2"],
        ),
        (
            &["x/sqrt(x^2+1) = 1/2"],
            &["2x = sqrt(x^2 + 1)", "x^2 + 1 = 4x^2", "3x^2 = 1", "x^2 = 1/3", "x = sqrt(3)/3 or x = -sqrt(3)/3", "x = sqrt(3)/3"],
        ),
        (&["f(x) = sqrt(x)(x-3)", "f'(x) = 0"], &["(x - 3)/(2 sqrt(x)) + sqrt(x) = 0", "3x - 3 = 0", "3x = 3", "x = 1"]),
        (
            &["f(x) = x sqrt(4-x^2)", "f'(x) = 0"],
            &["sqrt(4 - x^2) - x^2/sqrt(4 - x^2) = 0", "-2x^2 + 4 = 0", "2x^2 = 4", "x^2 = 2", "x = sqrt(2) or x = -sqrt(2)"],
        ),
        // A root is never negative.
        (&["sqrt(x) = -2"], &[]),
    ];
    for (page, want) in cases {
        assert_eq!(lines(page), *want, "{page:?}");
        let whole: Vec<&str> = page.iter().chain(*want).copied().collect();
        let states = smartnotes::check::check(&whole).lines;
        assert!(want.is_empty() || matches!(states.last(), Some(LineState::Proven)), "{page:?}: {states:?}");
        assert!(!states.iter().any(|state| matches!(state, LineState::Wrong { .. } | LineState::Carried { .. })), "{page:?}: {states:?}");
    }
    let why = |page: &[&str], at: usize| rest(page)[at].why.clone();
    assert_eq!(why(&["sqrt(x+2) = x"], 0), "Square both sides, which can add answers.");
    assert_eq!(why(&["sqrt(x+2) = x"], 5), "Put each one in the equation before squaring: x = -1 does not fit.");
}

#[test]
fn critical_points_go_on_to_the_answer() {
    all(&[
        (&["f(x) = x^3 - 2x", "f'(x) = 0"], &["3x^2 - 2 = 0", "3x^2 = 2", "x^2 = 2/3", "x = sqrt(6)/3 or x = -sqrt(6)/3"]),
        (&["f(x) = ln(x)/x", "f'(x) = 0"], &["(1 - ln(x))/x^2 = 0", "1 - ln(x) = 0", "ln(x) = 1", "x = e"]),
        (&["f(x) = x e^(-x/2)", "f'(x) = 0"], &["e^(-x/2) (1 - x/2) = 0", "x = 2"]),
        (
            &["f(x) = x e^(-x^2)", "f'(x) = 0"],
            &["e^(-x^2) (1 - 2x^2) = 0", "1 - 2x^2 = 0", "2x^2 = 1", "x^2 = 1/2", "x = sqrt(2)/2 or x = -sqrt(2)/2"],
        ),
        (&["f(x) = e^x + e^(-x)", "f'(x) = 0"], &["e^x - e^(-x) = 0", "e^x = e^(-x)", "e^(2x) = 1", "2x = 0", "x = 0"]),
        // The other root is outside the logarithm, so it is left out.
        (&["f(x) = x^2 - 8ln(x)", "f'(x) = 0"], &["2x - 8/x = 0", "(2x^2 - 8)/x = 0", "2(x - 2) (x + 2)/x = 0", "x = 2"]),
        (&["f(x) = x^2 - ln(x)", "f'(x) = 0"], &["2x - 1/x = 0", "2x^2 - 1 = 0", "2x^2 = 1", "x^2 = 1/2", "x = sqrt(2)/2"]),
    ]);
    let whys: Vec<String> = smartnotes::worked::rest(&["f(x) = x^2 - ln(x)", "f'(x) = 0"]).into_iter().map(|s| s.why).collect();
    assert!(whys.last().is_some_and(|why| why.ends_with("f(x) has no value at x = -sqrt(2)/2.")), "{whys:?}");
}

#[test]
fn a_lone_power_is_undone_with_its_root() {
    all(&[
        (&["2x^3 - 500 = 0"], &["2x^3 = 500", "x^3 = 250", "x = 5*2^(1/3)"]),
        (&["x^4 = 5"], &["x = 5^(1/4) or x = -5^(1/4)"]),
        (&["3x^3 + 1 = 0"], &["3x^3 = -1", "x^3 = -1/3", "x = -(1/3)^(1/3)"]),
        (&["2x^5 = -64"], &["x^5 = -32", "x = -2"]),
        (&["x^3 = 16/27"], &["x = 2/3*2^(1/3)"]),
        (
            &["f(x) = x^2 + 500/x", "f'(x) = 0"],
            &["2x - 500/x^2 = 0", "2x^3 - 500 = 0", "2x^3 = 500", "x^3 = 250", "x = 5*2^(1/3)"],
        ),
    ]);
    // An even power is never negative.
    assert!(rest(&["x^4 = -5"]).is_empty());
}

#[test]
fn where_a_function_has_a_value_is_solved() {
    all(&[
        (&["f(x) = x^2 - 1", "f(x) = 0"], &["x^2 - 1 = 0", "x^2 = 1", "x = 1 or x = -1"]),
        (
            &["f(x) = x^2", "g(x) = 2x", "f(x) = g(x)"],
            &["x^2 = 2x", "x^2 - 2x = 0", "x(x - 2) = 0", "x = 0 or x - 2 = 0", "x = 0 or x = 2"],
        ),
        (&["f(x) = x^2", "f'(x) = 2x", "f'(x) = 4"], &["2x = 4", "x = 2"]),
        (&["f(x) = x^2", "f'(c) = 4"], &["2c = 4", "c = 2"]),
        (&["P(t) = 100e^(2t)", "P(t) = 300"], &["100e^(2t) = 300", "e^(2t) = 3", "2t = ln(3)", "t = ln(3)/2"]),
        (
            &["f(x) = x^3 - x", "[0, 2]", "f'(c)"],
            &[
                "f(2) = 6",
                "f(0) = 0",
                "(f(2) - f(0))/(2 - 0) = 3",
                "f'(c) = (f(2) - f(0))/(2 - 0)",
                "3c^2 - 1 = 3",
                "3c^2 = 4",
                "c^2 = 4/3",
                "c = 2sqrt(3)/3 or c = -2sqrt(3)/3",
                "c = 2sqrt(3)/3",
            ],
        ),
        (
            &["f(x) = 1/x", "f'(c) = (f(4) - f(1))/(4 - 1)"],
            &["-1/c^2 = -1/4", "-4 = -c^2", "-c^2 = -4", "c^2 = 4", "c = 2 or c = -2", "c = 2"],
        ),
    ]);
}
