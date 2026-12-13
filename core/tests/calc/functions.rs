//! A named function as context: working under `f(x) = ...` line by line,
//! in handwriting derivations and in typed boxes alike.
use smartnotes::check::{check, check_with_cache, check_with_deps, CheckCache, LineState};
use smartnotes::math::{Counterexample, DerivativeEvidence, StepError};
use smartnotes::words::checks;

fn states(lines: &[&str]) -> Vec<LineState> {
    check(lines).lines
}

fn is_proved(state: &LineState) -> bool {
    matches!(
        state,
        LineState::Proven
            | LineState::Recovered
            | LineState::Derivative { .. }
            | LineState::Limit { .. }
            | LineState::Given
    )
}

fn is_grey(state: &LineState) -> bool {
    matches!(state, LineState::Unsupported(_) | LineState::Premise)
}

#[test]
fn derivatives_values_and_second_derivatives_follow_the_definition() {
    let got = states(&["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4", "f''(x) = 6x"]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    assert!(matches!(got[2], LineState::Derivative { .. }), "{got:?}");

    let got = states(&["f(x) = x^3 - 4x", "f'(2) = 8", "f(1) = -3"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");

    // A dropped term and a wrong sign are red with the exact point.
    let got = states(&["f(x) = x^3 - 4x", "f'(x) = 3x^2"]);
    let LineState::Wrong { counterexample } = &got[1] else {
        panic!("{got:?}");
    };
    assert_eq!(
        counterexample.derivative_evidence(),
        Some(DerivativeEvidence::Value {
            at: smartnotes::math::Rational::ZERO,
            actual: smartnotes::math::Rational::from_int(-4),
            claimed: smartnotes::math::Rational::ZERO,
        })
    );
    let got = states(&["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4", "f''(x) = -6x"]);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    let got = states(&["f(x) = x^3 - 4x", "f'(2) = 9"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
}

#[test]
fn a_wrong_derivative_never_proves_what_follows_it() {
    // The second derivative of the wrong first derivative is carried.
    let (_, deps) = check_with_deps(&["f(x) = x^3 - 4x", "f'(x) = 6x", "f''(x) = 6"]);
    let got = states(&["f(x) = x^3 - 4x", "f'(x) = 6x", "f''(x) = 6"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
    assert!(
        matches!(got[2], LineState::Carried { root: 1, .. }),
        "{got:?}"
    );
    assert_eq!(deps[2], Some(vec![0, 1]), "{deps:?}");
    // The true second derivative recovers, and a point value is judged
    // from the function itself, not from the wrong stated derivative.
    let got = states(&["f(x) = x^3 - 4x", "f'(x) = 6x", "f''(x) = 6x"]);
    assert!(matches!(got[2], LineState::Recovered), "{got:?}");
    let got = states(&["f(x) = x^3 - 4x", "f'(x) = x", "f'(2) = 8"]);
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
}

#[test]
fn bare_names_become_functions_only_when_differentiated() {
    let got = states(&["y = x^3 - 4x", "dy/dx = 3x^2 - 4"]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    let got = states(&["y = x^3", "y' = 3x^2", "y'' = 6x"]);
    assert!(is_proved(&got[1]) && is_proved(&got[2]), "{got:?}");
    let got = states(&["y = x^3", "d^2y/dx^2 = 6x"]);
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    let got = states(&["A = x(20 - x)", "A = 20x - x^2", "A' = 20 - 2x"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    assert!(matches!(got[2], LineState::Derivative { .. }), "{got:?}");
    // Parameter letters other than x.
    let got = states(&["f(t) = t^2", "f'(t) = 2t"]);
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    let got = states(&["g(r) = r^2 - r", "g'(r) = 2r - 1", "g(2) = 2"]);
    assert!(
        is_proved(&got[1]) && matches!(got[2], LineState::Proven),
        "{got:?}"
    );
    let got = states(&["h(u) = u^2", "h'(u) = u"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
    // Without a differentiating line the old owners keep their lines.
    let got = states(&["y = 2x + 1", "y = 2x + 2"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
    let got = states(&["y = x^2 - 4", "0 = x^2 - 4"]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    assert!(matches!(got[1], LineState::Premise), "{got:?}");
    let got = states(&["A = pi*r^2"]);
    assert!(matches!(got[0], LineState::Unsupported(_)), "{got:?}");
    let got = states(&["A = {1,2}"]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
}

#[test]
fn critical_points_are_an_ordinary_equation_derivation() {
    let got = states(&[
        "f(x) = x^3 - 3x",
        "f'(x) = 3x^2 - 3",
        "f'(x) = 0",
        "3x^2 - 3 = 0",
        "x = 1 or x = -1",
    ]);
    // Setting the slope to nought is a question, not a result.
    assert!(matches!(got[2], LineState::Premise), "{got:?}");
    assert!(matches!(got[3], LineState::Proven), "{got:?}");
    assert!(matches!(got[4], LineState::Proven), "{got:?}");
    for (page, last) in [
        (["f(x) = x^3 - 3x", "f'(x) = 0", "x = 1 or x = -1"], true),
        (["f(x) = x^3 - 3x", "f'(x) = 0", "x = 2"], false),
        (["f(x) = x^3", "f''(x) = 0", "x = 0"], true),
    ] {
        let got = states(&page);
        assert!(matches!(got[1], LineState::Premise), "{page:?} {got:?}");
        assert_eq!(matches!(got[2], LineState::Proven), last, "{page:?} {got:?}");
        assert_eq!(matches!(got[2], LineState::Wrong { .. }), !last, "{page:?} {got:?}");
    }
    assert!(matches!(states(&["f(x) = 2x + 1", "f''(x) = 0"])[1], LineState::Proven));

    let got = states(&[
        "f(x) = x^3 - 3x",
        "f'(x) = 3x^2 - 3",
        "3x^2 - 3 = 0",
        "x = 1",
        "x = 1 or x = -1",
    ]);
    assert!(
        matches!(
            got[3],
            LineState::Unsupported(StepError::IncompleteSolutions)
        ),
        "{got:?}"
    );
    assert!(matches!(got[4], LineState::Proven), "{got:?}");

    // A wrong rearrangement and a wrong solution are red, with the
    // definition and the stated derivative named as dependencies.
    let (_, deps) = check_with_deps(&[
        "f(x) = x^3 - 3x",
        "f'(x) = 3x^2 - 3",
        "3x^2 - 3 = 0",
        "x = 2",
    ]);
    let got = states(&[
        "f(x) = x^3 - 3x",
        "f'(x) = 3x^2 - 3",
        "3x^2 - 3 = 0",
        "x = 2",
    ]);
    assert!(matches!(got[3], LineState::Wrong { .. }), "{got:?}");
    assert_eq!(deps[3], Some(vec![0, 1, 2]), "{deps:?}");

    // Jumping from the derivative statement to a solution skips setting
    // it to zero, so it stays grey.
    let got = states(&["A = x(20 - x)", "dA/dx = 20 - 2x", "x = 10"]);
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    assert!(is_grey(&got[2]), "{got:?}");
}

#[test]
fn tangents_and_linearisations_need_the_point_in_the_box() {
    let got = states(&["f(x) = x^2", "f'(3) = 6", "y - 9 = 6(x - 3)", "y = 6x - 9"]);
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    assert!(matches!(got[3], LineState::Proven), "{got:?}");
    let got = states(&["f(x) = x^2", "f'(3) = 6", "y - 9 = 5(x - 3)"]);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    // No point fixed in the box: the line is not a tangent claim.
    let got = states(&["f(x) = x^2", "y = 6x - 9"]);
    assert!(is_grey(&got[1]), "{got:?}");
    // Words can fix the point instead.
    let got = states(&["f(x) = x^2", "tangent at x = 3: y = 6x - 9"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    // A wrong stated slope carries a tangent that uses it, and the true
    // tangent recovers.
    let got = states(&["f(x) = x^2", "f'(3) = 5", "y - 9 = 5(x - 3)"]);
    assert!(
        matches!(got[2], LineState::Carried { root: 1, .. }),
        "{got:?}"
    );
    let got = states(&["f(x) = x^2", "f'(3) = 5", "y - 9 = 6(x - 3)"]);
    assert!(matches!(got[2], LineState::Recovered), "{got:?}");
    // Linearisation at a point a square root makes exact.
    let got = states(&["f(x) = sqrt(x)", "f'(4) = 1/4", "L(x) = 2 + (1/4)(x - 4)"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    let got = states(&["f(x) = sqrt(x)", "f'(4) = 1/4", "L(x) = 3 + (1/4)(x - 4)"]);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    let got = states(&["f(x) = sqrt(x)", "f'(4) = 1/2"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
}

#[test]
fn average_rates_limits_and_continuity_expand_the_function() {
    let got = states(&["f(x) = x^2", "(f(3) - f(1))/(3 - 1) = 4"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    let got = states(&["f(x) = x^2", "(f(3) - f(1))/(3 - 1) = 5"]);
    let LineState::Wrong { counterexample } = &got[1] else {
        panic!("{got:?}");
    };
    assert_eq!(
        *counterexample,
        Counterexample::numbers(
            smartnotes::math::Rational::from_int(4),
            smartnotes::math::Rational::from_int(5)
        )
    );

    let got = states(&["f(x) = x^2 + 1", "lim_{x->2} f(x) = 5", "f(2) = 5"]);
    assert!(matches!(got[1], LineState::Limit { .. }), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    let got = states(&["f(x) = x^2 + 1", "lim_{x->2} f(x) = 4"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
    // A hole is grey, never a value.
    let got = states(&["f(x) = 1/x", "f(0) = 0"]);
    assert!(matches!(got[1], LineState::Unsupported(_)), "{got:?}");
    // Composition and operator form expand the same way.
    let got = states(&["f(x) = x^2 + 1", "f(f(2)) = 26"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    let got = states(&["f(x) = x^2", "d/dx (f(x)) = 2x"]);
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
}

#[test]
fn integral_definitions_and_initial_values_judge_the_last_line() {
    let got = states(&["F(x) = int_0^x t^2 dt", "F'(x) = x^2"]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    let got = states(&["F(x) = int_0^x t^2 dt", "F'(x) = 2x"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");

    let got = states(&["f'(x) = 2x", "f(0) = 3", "f(x) = x^2 + 3"]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    assert!(matches!(got[1], LineState::Premise), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    // A wrong constant is red with the exact numbers.
    let got = states(&["f'(x) = 2x", "f(0) = 3", "f(x) = x^2 + 4"]);
    let LineState::Wrong { counterexample } = &got[2] else {
        panic!("{got:?}");
    };
    assert_eq!(
        *counterexample,
        Counterexample::numbers(
            smartnotes::math::Rational::from_int(4),
            smartnotes::math::Rational::from_int(3)
        )
    );
    // A wrong derivative is red with the exact point.
    let got = states(&["f'(x) = 2x", "f(0) = 3", "f(x) = x^3 + 3"]);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    let (_, deps) = check_with_deps(&["f'(x) = 2x", "f(0) = 3", "f(x) = x^2 + 4"]);
    assert_eq!(deps[2], Some(vec![0, 1]), "{deps:?}");
}

#[test]
fn second_statements_are_rewritings_or_equations() {
    let got = states(&["f(x) = x^2 - 1", "f(x) = x^2 - 1"]);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    let got = states(&["f(x) = x^2 - 1", "f(x) = x^2 + 1"]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
    // With no parameter on the right it is an equation to solve, grey.
    let got = states(&["f(x) = x^2 - 1", "f(x) = 5"]);
    assert!(
        !is_proved(&got[1]) && !matches!(got[1], LineState::Wrong { .. }),
        "{got:?}"
    );
    // Two names in one box never cross.
    let got = states(&["f(x) = x^2", "g(x) = x^3", "g'(x) = 3x^2", "f'(x) = 3x^2"]);
    assert!(matches!(got[2], LineState::Derivative { .. }), "{got:?}");
    assert!(matches!(got[3], LineState::Wrong { .. }), "{got:?}");
    // An unrelated line between definition and claim changes nothing.
    let got = states(&["f(x) = x^2 + 1", "x = 1", "f(1) = 2"]);
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    // Missing context and cycles stay grey.
    let got = states(&["f'(2) = 8"]);
    assert!(matches!(got[0], LineState::Unsupported(_)), "{got:?}");
    let got = states(&["f(x) = g(x)", "g(x) = f(x)", "f(2) = 4"]);
    assert!(
        got.iter().all(|s| matches!(s, LineState::Unsupported(_))),
        "{got:?}"
    );
}

#[test]
fn hostile_lines_stay_grey_without_hanging() {
    let deep = format!("f(x) = {}x{}", "(".repeat(400), ")".repeat(400));
    let got = check(&[deep.as_str(), "f'(2) = 1"]).lines;
    assert!(
        got.iter().all(|s| matches!(s, LineState::Unsupported(_))),
        "{got:?}"
    );
    let long = format!("f(x) = x + {}", "1+".repeat(5000));
    let got = check(&[long.as_str(), "f(2) = 2"]).lines;
    assert!(got.iter().all(is_grey), "{got:?}");
}

#[test]
fn typed_boxes_share_the_same_scope() {
    let got = checks("f(x) = x^2 + 1\nf(2) = 5");
    assert_eq!(got[0], None);
    assert!(matches!(got[1], Some(LineState::Proven)), "{got:?}");
    let got = checks("f(x) = x^3 - 4x\nf'(x) = 3x^2 - 4");
    assert_eq!(got[0], None);
    assert!(
        matches!(got[1], Some(LineState::Derivative { .. })),
        "{got:?}"
    );
    let got = checks("f(x) = x^3 - 4x\nf'(x) = 3x^2");
    assert!(matches!(got[1], Some(LineState::Wrong { .. })), "{got:?}");
    let got = checks("f(x) = x^2\nf'(3) = 6\ny - 9 = 6(x - 3)\ny = 6x - 9");
    assert!(
        got.iter()
            .skip(1)
            .all(|s| matches!(s, Some(LineState::Proven))),
        "{got:?}"
    );
    let got = checks("f(x) = x^3 - 3x\nf'(x) = 3x^2 - 3\n3x^2 - 3 = 0\nx = 1 or x = -1");
    assert!(matches!(got[2], Some(LineState::Proven)), "{got:?}");
    assert!(matches!(got[3], Some(LineState::Proven)), "{got:?}");
    let got = checks("f'(x) = 2x\nf(0) = 3\nf(x) = x^2 + 4");
    assert!(matches!(got[2], Some(LineState::Wrong { .. })), "{got:?}");
    let got = checks("f(x) = sqrt(x)\nf'(4) = 1/4\nL(x) = 2 + (1/4)(x - 4)");
    assert!(matches!(got[2], Some(LineState::Proven)), "{got:?}");
    // The given form keeps its own lane and verdicts.
    let got = checks("given f(x) = x^2 + 1\nf(2) = 5");
    assert_eq!(got[0], None);
    assert_eq!(got[1], Some(LineState::Given));
    let got = checks("given f(x) = x^2 + 1\nf(x) = x");
    assert_eq!(
        got[1],
        Some(LineState::Unsupported(StepError::UnsupportedGiven))
    );
}

#[test]
fn cached_verdicts_match_fresh_ones() {
    let boxes: &[&[&str]] = &[
        &["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4", "f'(2) = 8"],
        &[
            "f(x) = x^3 - 3x",
            "f'(x) = 3x^2 - 3",
            "3x^2 - 3 = 0",
            "x = 2",
        ],
        &["f(x) = x^2", "f'(3) = 5", "y - 9 = 5(x - 3)"],
        &["f'(x) = 2x", "f(0) = 3", "f(x) = x^2 + 4"],
        &["y = 2x + 1", "y = 2x + 2"],
    ];
    for lines in boxes {
        let mut cache = CheckCache::default();
        let fresh = check(lines);
        let cached = check_with_cache(lines, &mut cache);
        assert_eq!(cached, fresh, "{lines:?}");
        let again = check_with_cache(lines, &mut cache);
        assert_eq!(again, fresh, "{lines:?}");
    }
}

#[test]
fn counterexamples_only_name_the_values_they_witness() {
    // A wrong value and a wrong derivative each carry exact evidence of
    // their own kind, never a bare guess.
    let got = states(&["f(x) = x^2 + 1", "f(2) = 6"]);
    let LineState::Wrong { counterexample } = &got[1] else {
        panic!("{got:?}");
    };
    assert_eq!(
        *counterexample,
        Counterexample::numbers(
            smartnotes::math::Rational::from_int(5),
            smartnotes::math::Rational::from_int(6)
        )
    );
}

#[test]
fn an_integral_that_breaks_before_x_defines_nothing() {
    for lines in [
        ["F(x) = int_0^x 1/t^2 dt", "F'(x) = 1/x^2"],
        ["F(x) = int_1^x 1/t dt", "F'(-1) = -1"],
    ] {
        assert!(matches!(check(&lines).lines[1], LineState::Unsupported(_)), "{lines:?}");
    }
    assert!(matches!(check(&["F(x) = int_1^x 1/t dt", "F'(2) = 1/2"]).lines[1], LineState::Proven));
}

#[test]
fn solving_where_two_functions_meet_is_not_a_wrong_rewrite() {
    let lines = check(&["f(x) = x^2", "f(x) = 2x", "x^2 = 2x", "x = 0 or x = 2"]).lines;
    assert!(lines.iter().all(|s| !matches!(s, LineState::Wrong { .. } | LineState::Carried { .. })), "{lines:?}");
    let lines = check(&["f(x) = (x+1)^2", "f(x) = x^2 + 1"]).lines;
    assert!(matches!(lines[1], LineState::Wrong { .. }));
}
