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

/// `+` proven, `x` wrong or carried, `?` anything that claims nothing, the
/// same in a box and in a typed one.
fn marks(page: &[&str]) -> String {
    let mark = |state: &LineState| match state {
        LineState::Wrong { .. } | LineState::Carried { .. } => 'x',
        state if is_proved(state) => '+',
        _ => '?',
    };
    let boxed: String = states(page).iter().map(mark).collect();
    let typed: String = checks(&page.join("\n")).iter().map(|state| state.as_ref().map_or('?', mark)).collect();
    assert_eq!(boxed, typed, "{page:?}");
    boxed
}

#[test]
fn a_line_under_a_differentiated_curve_can_be_its_tangent() {
    let page = |last| ["y = x^2", "y' = 2x", "x = 3", "y' = 6", "y = 9", "y - 9 = 6(x-3)", last];
    assert_eq!(marks(&page("y = 6x - 9")), "?+?++?+");
    assert_eq!(marks(&page("y = 6x - 8")), "?+?++?x");
    assert_eq!(marks(&["y = x^2", "y' = 2x", "y'(3) = 6", "y = 6x - 9", "y'(1) = 2", "y = 2x - 1"]), "?+++++");
    assert_eq!(marks(&["y = x^2", "y' = 2x", "y'(3) = 6", "y = 6x + 9"]), "?++x");
    // The normal, or another line altogether, is left open.
    assert_eq!(marks(&["y = x^2", "y' = 2x", "y'(3) = 6", "y = -x/6 + 19/2"]), "?++?");
    assert_eq!(marks(&["y = x^2", "y' = 2x", "x = 3", "y' = 6", "y = x + 2"]), "?+?+?");
    // The curve written again is still that.
    assert_eq!(marks(&["y = (x+1)^2", "y' = 2x + 2", "y = x^2 + 2x + 2"]), "?+x");
}

#[test]
fn the_next_function_can_use_the_same_name() {
    assert_eq!(marks(&["y = 3x^2", "y' = 6x", "y = 5x^3", "y' = 15x^2", "y = x^4", "y' = 4x^3"]), "?+?+?+");
    assert_eq!(marks(&["y = 3x^2", "y' = 6x", "y = 5x^3", "y' = 15x^3"]), "?+?x");
    assert_eq!(marks(&["f(x) = 3x^2", "f'(x) = 6x", "f(x) = 5x^3", "f'(x) = 15x^2", "f(2) = 40", "f(2) = 12"]), "?+?++x");
    // A derivative that still fits the first one speaks of that.
    assert_eq!(marks(&["f(x) = x(x-2)", "f'(x) = 2x - 2", "f(x) = x^2 - 3x", "f'(x) = 2x - 2"]), "?+x+");
}

#[test]
fn a_new_equation_does_not_follow_from_the_last_answer() {
    let page = |asked, answer| ["f(x) = x^3 - 3x", "f'(x) = 3x^2 - 3", "3x^2 - 3 = 0", "x = 1 or x = -1", "f''(x) = 6x", asked, answer];
    assert_eq!(marks(&page("6x = 0", "x = 0")), "?++++++");
    assert_eq!(marks(&page("0 = 6x", "x = 0")), "?++++++");
    assert_eq!(marks(&page("6x = 0", "x = 1")), "?+++++x");
    let page = |asked| ["f(x) = x^2 - 4x + 3", "f'(x) = 2x - 4", "2x - 4 = 0", "x = 2", "f(2) = -1", asked, "x = 1 or x = 3"];
    assert_eq!(marks(&page("x^2 - 4x + 3 = 0")), "?++++?+");
    // `x = 2` solves this one too, but it is not the function's.
    assert_eq!(marks(&page("x^2 - 4x + 4 = 0")), "?++++??");
    assert_eq!(marks(&page("x^2 - 4x + 5 = 0")), "?++++xx");
}

#[test]
fn a_second_derivative_is_not_taken_for_the_first() {
    assert_eq!(marks(&["f''(x) = 6x", "f'(0) = 1", "f(0) = 2", "f'(x) = 3x^2 + 1", "f(x) = x^3 + x + 2"]), "???++");
    assert_eq!(marks(&["f''(x) = 6x", "f'(0) = 1", "f(0) = 2", "f'(x) = 3x^2 + 2", "f(x) = x^3 + 2x + 2"]), "???xx");
    assert_eq!(marks(&["f''(x) = 6x", "f'(0) = 1", "f(0) = 2", "f'(x) = 3x^2 + 1", "f(x) = x^3 + x + 3"]), "???+x");
    assert_eq!(marks(&["f''(x) = 6x", "f'(x) = 6x"]), "?x");
    // Nothing fixes the constant yet.
    assert_eq!(marks(&["f''(x) = 6x", "f'(x) = 3x^2 + 1"]), "??");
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

/// The verdicts on a page, which must be the same typed as written. A typed
/// definition has none.
fn both(page: &[&str]) -> Vec<LineState> {
    let written = check(page).lines;
    let typed: Vec<LineState> = checks(&page.join("\n")).into_iter().map(|state| state.unwrap_or(LineState::Premise)).collect();
    assert_eq!(written, typed, "{page:?}");
    written
}

#[test]
fn asking_where_a_function_has_a_value_starts_an_equation() {
    for page in [
        &["f(x) = x^2 - 1", "f(x) = 0", "x = 1 or x = -1"][..],
        &["f(x) = x^2", "g(x) = 2x", "f(x) = g(x)", "x^2 = 2x", "x = 0 or x = 2"],
        &["P(t) = 100e^(2t)", "P(t) = 200", "e^(2t) = 2", "t = ln(2)/2"],
        &["f(x) = x^2", "f'(c) = 4", "2c = 4", "c = 2"],
        &["f(x) = x^2 + 1", "f'(x) = 2", "2x = 2", "x = 1"],
        // Each question starts over, whatever was solved above it.
        &["s(t) = t^2 - 4t", "s(t) = 0", "t = 0 or t = 4", "v(t) = s'(t)", "v(t) = 2t - 4", "v(t) = 0", "t = 2"],
        &["R(x) = 10x", "C(x) = x^2 + 1", "P(x) = R(x) - C(x)", "P(x) = 10x - x^2 - 1", "P'(x) = 10 - 2x", "P'(x) = 0", "x = 5"],
    ] {
        let got = both(page);
        assert!(got.iter().all(|s| is_proved(s) || *s == LineState::Premise), "{page:?}: {got:?}");
        assert_eq!(got.last(), Some(&LineState::Proven), "{page:?}: {got:?}");
    }
    for page in [
        &["f(x) = x^2", "g(x) = 2x", "f(x) = g(x)", "x^2 = 3x"][..],
        &["f(x) = x^2", "f'(c) = 4", "2c = 5"],
        &["f(x) = x^2 - 1", "f(x) = 0", "x = 2"],
        &["f(x) = x^3 - x", "f'(c) = 3c^2 + 1"],
        // Nothing under it solves it, so it says what the derivative is.
        &["f(x) = x^2 + 1", "f'(x) = 2"],
    ] {
        let got = both(page);
        assert!(matches!(got.last(), Some(LineState::Wrong { .. })), "{page:?}: {got:?}");
    }
    // One of two answers, and a slope whose logarithm ends where it does not.
    for page in [&["f(x) = x^2", "f(x) = 4", "x = 2"][..], &["f(x) = x^2 - 8ln(x)", "f'(c) = 0", "c = 2 or c = -2"]] {
        assert!(matches!(both(page).last(), Some(LineState::Unsupported(_))), "{page:?}");
    }
}

#[test]
fn a_mean_value_page_ends_on_the_answers_inside_the_interval() {
    for page in [
        &["f(x) = x^3 - x", "(f(2) - f(0))/(2 - 0) = 3", "f'(c) = 3", "3c^2 - 1 = 3", "3c^2 = 4", "c = 2/sqrt(3)"][..],
        &["f(x) = x^3 - 3x", "f'(c) = (f(3) - f(0))/(3 - 0)", "3c^2 - 3 = 6", "c = sqrt(3) or c = -sqrt(3)", "c = sqrt(3)"],
        &["f(x) = sqrt(x)", "f'(c) = (f(9) - f(1))/(9 - 1) = 1/4", "1/(2sqrt(c)) = 1/4", "c = 4"],
        &["f(x) = x^3 - x", "f'(c) = (f(1) - f(-1))/(1 - (-1))", "c = 1/sqrt(3) or c = -1/sqrt(3)"],
    ] {
        let got = both(page);
        assert!(got[1..].iter().all(is_proved), "{page:?}: {got:?}");
    }
    let got = both(&["f(x) = x^2", "f'(c) = (f(3) - f(1))/(3 - 1)", "2c = 5"]);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    // Outside the interval, or not told apart from what is inside.
    let got = both(&["f(x) = x^3 - x", "f'(c) = (f(2) - f(0))/(2 - 0)", "3c^2 - 1 = 3", "c = -2/sqrt(3)"]);
    assert!(matches!(got[3], LineState::Unsupported(_)), "{got:?}");
}
