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
    // Nor is a slope of the function before it any measure.
    let page = ["f(x) = -x^2 - 2x", "f'(x) = -2x - 2", "f'(1) = -4", "y = 3x^2 - 2x + 4", "y' = 6x - 2", "x = -2", "y' = -14", "y - 20 = -14(x+2)"];
    assert_eq!(marks(&page), "?++?+?+?");
    assert_eq!(marks(&["f(x) = -x^2 - 2x", "f'(x) = -2x - 2", "f'(1) = -4", "y + 3 = -4(x+1)"]), "?++x");
    assert_eq!(marks(&["f(x) = -x^2 - 2x", "f'(x) = -2x - 2", "f'(1) = -4", "y + 3 = 1/4(x-1)"]), "?++?");
    assert!(!marks(&["f(x) = -x^2 - 2x", "f'(x) = -2x - 2", "f'(1) = -4", "r = 2", "r^2 = 4", "x^2 + y^2 = 4"]).ends_with('x'));
    // The curve written again is still that.
    assert_eq!(marks(&["y = (x+1)^2", "y' = 2x + 2", "y = x^2 + 2x + 2"]), "?+x");
}

#[test]
fn the_next_function_can_use_the_same_name() {
    assert_eq!(marks(&["y = 3x^2", "y' = 6x", "y = 5x^3", "y' = 15x^2", "y = x^4", "y' = 4x^3"]), "?+?+?+");
    assert_eq!(marks(&["y = 3x^2", "y' = 6x", "y = 5x^3", "y' = 15x^3"]), "?+?x");
    assert_eq!(marks(&["f(x) = 3x^2", "f'(x) = 6x", "f(x) = 5x^3", "f'(x) = 15x^2", "f(2) = 40", "f(2) = 12"]), "?+?++x");
    assert_eq!(marks(&["g(x) = 3x^2", "g'(x) = 6x", "g(x) = 5x + 1", "g'(x) = 5", "g(2) = 11"]), "?+?++");
    assert_eq!(marks(&["g(x) = 3x^2", "g'(x) = 6x", "g(x) = 5x + 1", "g'(x) = 4"])[..3], *"?+x");
    // Solved is worked with too, and so is what an inner function stood for.
    assert_eq!(marks(&["s(t) = t^2 - 4", "s(t) = 0", "t = 2 or t = -2", "s(x) = x^3 - 3x", "s'(x) = 3x^2 - 3"]), "??+?+");
    let chain = ["y = u^3", "u = x^2 + 1", "dy/du = 3u^2", "du/dx = 2x", "dy/dx = 3u^2*2x"];
    let next = |last| [&chain[..], &["y = sqrt(u)", "u = 3x + 5", "dy/du = 1/(2sqrt(u))", "du/dx = 3", last]].concat();
    assert_eq!(marks(&next("dy/dx = 3/(2sqrt(3x+5))")), "??+++??+++");
    assert_eq!(marks(&next("dy/dx = 3/(2sqrt(3x-5))")), "??+++??++x");
    assert_eq!(marks(&["y = e^u", "u = x^2 + x", "dy/du = e^u", "du/dx = 2x + 1", "dy/dx = e^u(2x+1)"]), "??+++");
    assert_eq!(marks(&["y = e^u", "u = x^2 + x", "dy/du = e^u", "du/dx = 2x + 1", "dy/dx = e^u(2x-1)"]), "??++x");
    // So is what it stood for when the same curve is given once more.
    let page = ["y = u^4", "u = 3x^2 + 6", "dy/dx = 4u^3*6x", "y = w^2", "w = 3x^2 + 6", "dy/dx = 2w*6x", "y = w^2", "w = 5x^2 + 2", "dy/dw = 2w"];
    let next = |last: [&str; 2]| marks(&[&page[..], &last].concat())[6..].to_string();
    assert_eq!(next(["dw/dx = 10x", "dy/dx = 2w*10x"]), "??+++");
    assert_eq!(next(["dw/dx = 10x", "dy/dx = 2w*12x"]), "??++x");
    let page = ["w = x^3 + 1", "y = w^2", "dy/dx = 2w*3x^2", "y = u^2", "u = 2x + 2", "dy/du = 2u", "du/dx = 2", "dy/dx = 2u*2"];
    let got = marks(&[&page[..], &["y = u^2", "u = 3x^2 + 1", "dy/dx = 2u*6x"]].concat());
    assert!(!got[3..].contains('x'), "{got}");
    let page = ["y = w^3", "w = 5x^2 + 3", "dy/dw = 3w^2", "dw/dx = 10x", "dy/dx = 3w^2*10x", "w = x^2 + 2", "y = w^3", "dy/dx = 3w^2*2x"];
    let got = marks(&page);
    assert!(!got.contains('x'), "{got}");
    // A function that comes back is the one it was.
    assert_eq!(marks(&["f(x) = x^2 + 1", "f'(x) = 2x", "f(x) = x^5 + 4", "f'(x) = 5x^4", "f(x) = x^2 + 1", "f(7) = 50", "f(7) = 51"]), "?+?+?+x");
    let page = [
        "u = 3x^2", "y = u^5", "dy/du = 5u^4", "du/dx = 6x", "y = u^3", "u = x + 1", "du/dx = 1", "y = v^3", "v = x^3 + 4", "dy/dv = 3v^2", "dv/dx = 3x^2",
        "y = u^3", "u = 4x + 5", "dy/du = 3u^2", "du/dx = 4", "dy/dx = 3u^2*4",
    ];
    assert_eq!(marks(&page)[11..], *"??+++");
    let page = ["g(x) = 2x^3 + 3x", "g'(x) = 6x^2 + 3", "g(x) = x^2 + 6x + 5", "x^2 + 6x + 5 = -3", "x^2 + 6x + 8 = 0", "x = -4 or x = -2", "x^2 + 6x + 5 = 0", "x = -5 or x = -1"];
    assert_eq!(marks(&page), "?+??++?+");
    assert_eq!(marks(&["f(x) = x^4 + 2", "f'(x) = 4x^3", "f(x) = x^2 + 6x + 4", "f(x) = -1", "x^2 + 6x + 5 = 0", "x = -1 or x = -5"]), "?+??++");
    assert_eq!(marks(&["f(x) = (2x+1)(x-3)", "f'(x) = 4x - 5", "f(x) = x^2 + 6x + 4", "f(x) = -4", "x^2 + 6x + 8 = 0"])[2..].find('x'), None);
    assert_eq!(marks(&["y = u^2", "u = x^2 + 5", "dy/du = 2u", "du/dx = 2x", "dy/dx = 2u*2x", "dy/dx = 3y"]), "??+++?");
    let page = ["y = v^5", "v = 5x^2 + 5", "dy/dx = 5v^4*10x", "y = x^3", "y' = 3x^2", "y = v^5", "v = x^3", "dy/dv = 5v^4", "dv/dx = 3x^2", "dy/dx = 5v^4*3x^2"];
    assert!(!marks(&page)[3..].contains('x'), "{}", marks(&page));
    let page = ["y = u^5", "u = 2x + 6", "dy/du = 5u^4", "du/dx = 2", "dy/dx = 5u^4*2", "w = x^2 + 4", "y = w^5", "dy/dx = 5w^4*2x", "y = u^5", "u = x^2 + 6", "dy/dx = 5(x^2+6)^4*2x"];
    assert!(!marks(&page).contains('x'), "{}", marks(&page));
    let page = ["y = v^3", "v = 5x + 2", "dy/dv = 3v^2", "dv/dx = 5", "y = e^u", "u = 3x + 1", "dy/dx = e^u*3", "u = 3x + 3", "y = e^u"];
    assert!(!marks(&page).contains('x'), "{}", marks(&page));
    // The same but for the number added is another exercise too.
    assert_eq!(marks(&["y = x^5 + 2", "y' = 5x^4", "y = x^5 + 5", "y' = 5x^4"]), "?+?+");
    assert_eq!(marks(&["y = x^2 + 2*3", "y' = 2x", "y = x^2 + 5", "y' = 2x"]), "?+x+");
    // Half of a curve, with an `x` beside it, is left open.
    assert!(!marks(&["y = x^2 + 1", "y' = 2x", "x = t^2", "y = t^3", "t = 2", "dy/dx = 3"])[2..].contains('x'));
    let page = ["f(x) = x^2 - 3x", "f'(x) = 2x - 3", "f'(1) = -1", "g(x) = 3x - 2", "g'(x) = 3", "g(2) = 4"];
    assert_eq!(marks(&page), "?++?++");
    // A derivative that still fits the first one speaks of that.
    assert_eq!(marks(&["f(x) = x(x-2)", "f'(x) = 2x - 2", "f(x) = x^2 - 3x", "f'(x) = 2x - 2"]), "?+x+");
}

#[test]
fn a_sum_worked_out_below_other_work_is_its_own() {
    let limit = ["lim_{h->0} (-2h^2)/h", "= lim_{h->0} (-2h)", "= 0"];
    let last = |lines: [&str; 3]| marks(&[&limit[..], &lines].concat())[3..].to_string();
    assert!(!last(["c = 3^2 + 3^2", "= 9 - 9", "= 18"]).contains(['+', 'x']));
    assert!(!last(["c = 3^2 + 3^2", "= 9 + 9", "= 18"]).contains('x'));
    let page = ["int 2x dx", "= x^2 + C", "A = 4*5", "= 20", "A = pi r^2", "dA/dt = 2pi r dr/dt"];
    assert_eq!(marks(&page)[..4], *"?+?+");
    assert!(!marks(&["int 2x dx", "= x^2 + C", "A = 4*5", "= 21", "A = pi r^2", "dA/dt = 2pi r dr/dt"])[3..].contains('+'));
}

#[test]
fn an_equation_for_the_next_function_is_not_the_last_ones_slope() {
    let page = |slope, last| ["f(x) = x^3 + 6", "f'(x) = 3x^2", "f''(x) = 8", "f'(2) = 13", "f(2) = 15", slope, last];
    assert_eq!(marks(&page("f'(x) = 8x - 3", "f(x) = 4x^2 - 3x + 5")), "?+???++");
    assert!(marks(&page("f'(x) = 8x - 3", "f(x) = 4x^2 - 3x + 6")).ends_with('x'));
    assert_eq!(marks(&page("f'(x) = 8x - 4", "f(x) = 4x^2 - 4x + 7"))[..6], *"?+???x");
    assert_eq!(marks(&["y = x^3 + 6", "y' = 3x^2", "y'' = 8", "y'(2) = 13", "y(2) = 15", "y' = 8x - 4", "y = 4x^2 - 4x + 7"]), "?+?????");
    // With both values the old function's, the second derivative is a slip.
    assert_eq!(marks(&["f(x) = x^3 + 6", "f'(x) = 3x^2", "f''(x) = 8", "f'(2) = 12", "f(2) = 14"]), "?+x++");
}

#[test]
fn a_line_through_two_points_is_no_tangent_of_the_last_curve() {
    let page = ["f(x) = (x+2)^2", "f'(x) = 2x + 4", "f(3) = 25", "f'(3) = 10", "x_1 = 3", "y_1 = 7", "m = 3", "y - 7 = 3(x-3)"];
    assert!(!marks(&page).contains('x'), "{}", marks(&page));
    let page = ["x_1 = 2", "y_1 = 6", "m = 1", "y - 6 = 1(x-2)", "g(x) = (3x-2)^2", "g'(x) = 18x - 12", "g(-1) = 25", "g'(-1) = -30"];
    assert!(!matches!(states(&page)[3], LineState::Wrong { .. }));
    let page = ["f(x) = (x+2)^2", "f'(x) = 2x + 4", "f(3) = 25", "f'(3) = 10", "y - 25 = 3(x-3)"];
    assert!(marks(&page).ends_with('x'), "{}", marks(&page));
}

#[test]
fn a_function_is_asked_for_one_value_after_another() {
    let page = ["f(x) = x^3 - 12x", "f'(x) = 3x^2 - 12", "f'(x) = 0", "3x^2 = 12", "x^2 = 4", "x = 2 or x = -2", "f(2) = -16", "f(x) = 0", "x^3 - 12x = 0", "x(x^2 - 12) = 0"];
    assert_eq!(marks(&page), "?+?++++?++");
    let page = |last| ["f(x) = x^2 + x - 7", "x^2 + x - 7 = -7", "x^2 + x = 0", "x = 0 or x = -1", "x^2 + x - 7 = -5", last];
    assert_eq!(marks(&page("x^2 + x - 2 = 0")), "??++?+");
    assert_eq!(marks(&page("x^2 + x - 12 = 0")), "??++?x");
    let page = |next| ["2x + 6 = 14", "x = 4", "f(x) = x^2 + x - 7", "f'(x) = 2x + 1", "x^2 + x - 7 = -7", next];
    assert_eq!(marks(&page("x^2 + x = 0")), "?+?+?+");
    assert_eq!(marks(&page("x^2 + x = 1")), "?+?+?x");
}

#[test]
fn a_number_or_a_slope_of_the_next_curve_is_not_the_last_ones() {
    assert_eq!(marks(&["y = x^3 + 2", "y' = 3x^2", "y = 2x + 7", "x = 3", "y = 2(3) + 7"]), "?+???");
    assert_eq!(marks(&["y = x^3 + 2", "y' = 3x^2", "x = 3", "y = 2(3) + 7"]), "?+?x");
    let page = ["y = sin(u)", "u = 3x + 1", "(dy)/(dx) = cos(u)*3", "y = (3x-5)(x-1)", "y' = 6x - 8", "y = x^2 - 8x + 5", "y' = 2x - 8"];
    assert_eq!(marks(&page)[3..], *"?+??");
}

#[test]
fn a_bracket_multiplied_out_wrongly_is_not_the_next_function() {
    assert_eq!(marks(&["y = (x+1)^2", "y' = 2(x+1)", "y = x^2 + 2x + 1", "y' = 2x + 2"]), "?+++");
    assert_eq!(marks(&["y = (x+1)^2", "y' = 2(x+1)", "y = x^2 + 1", "y' = 2x"]), "?+??");
    let page = ["f(x) = (2x+1)(x+3)", "f'(x) = 4x + 7", "f(x) = 2x^2 + 6x + 3", "f'(x) = 4x + 6", "f'(1) = 10"];
    assert_eq!(marks(&page), "?+???");
    // Below other work under the same name it is still that.
    let page = ["f(x) = x^2 - 4", "f(x) = 0", "x = 2 or x = -2", "f(x) = (x+1)^3", "f'(x) = 3(x+1)^2", "f(x) = x^3 + 1", "f'(x) = 3x^2"];
    assert!(marks(&page).ends_with("??"));
    // Another degree, or another bracket, is another exercise.
    assert_eq!(marks(&["y = (x+1)^2", "y' = 2(x+1)", "y = x^2 + 1", "y' = 2x", "y = x^3 + 1", "y' = 3x^2"]), "?+???+");
    assert_eq!(marks(&["y = (x+1)^2", "y' = 2(x+1)", "y = (x-3)^2", "y' = 2(x-3)"]), "?+?+");
}

#[test]
fn a_long_list_under_one_name_stays_quick() {
    let page: Vec<String> = (1..=80)
        .flat_map(|k| [format!("f(x) = {k}x^3 + x"), format!("f'(x) = {}x^2 + 1", 3 * k), format!("f(1) = {}", k + 1), format!("f'(1) = {}", 3 * k + 1)])
        .collect();
    let page: Vec<&str> = page.iter().map(String::as_str).collect();
    let start = std::time::Instant::now();
    assert_eq!(marks(&page), "?+++".repeat(80));
    assert!(start.elapsed().as_secs() < 20, "{:?}", start.elapsed());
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
fn an_equation_not_yet_solved_is_not_left_for_another() {
    let page = |asked, next| ["f(x) = x^2 - 2x - 3", asked, next];
    for asked in ["x^2 - 2x - 3 = 5", "f(x) = 5", "x^2 - 2x - 3 = x + 1"] {
        assert_eq!(marks(&page(asked, "x^2 - 2x - 3 = 0")), "??x", "{asked}");
    }
    assert_eq!(marks(&page("x^2 - 2x - 3 = 5", "x^2 - 2x - 8 = 0")), "??+");
    assert_eq!(marks(&["h(t) = -5t^2 + 20t", "-5t^2 + 20t = 15", "-5t^2 + 20t = 0", "t = 0 or t = 4"]), "??xx");
    // Solved, or at least answered, the next question can be asked.
    let page = |answer| ["f(x) = x^2 - 2x - 3", "f(x) = 5", "x^2 - 2x - 8 = 0", answer, "x^2 - 2x - 3 = 0", "x = 3 or x = -1"];
    assert_eq!(marks(&page("x = 4 or x = -2")), "??++?+");
    assert_eq!(marks(&page("x = 4 or x = 2")), "??+x?+");
    // An answer to other work above does not count.
    for above in ["x = 5", "A = pi r^2"] {
        let page = [above, "f(x) = x^2 - 3x + 2", "2 = x^2 - 3x + 2", "x^2 - 3x + 2 = 0", "x = 1 or x = 2"];
        assert!(!marks(&page).contains('+'), "{above}");
    }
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

/// A second derivative the checker cannot decide is not the fault of an
/// earlier slip it does not follow from.
#[test]
fn an_undecided_second_derivative_is_not_carried() {
    let second = "f''(x) = -(2sec(x^2)^2 + 2x*2sec(x^2)*2x sec(x^2)tan(x^2))";
    let got = states(&["f(x) = -tan(x^2)", "f'(x) = -2sec(x^2)^2", "f'(x) = -2x sec(x^2)^2", second]);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
    assert!(is_proved(&got[2]), "{got:?}");
    assert!(!matches!(got[3], LineState::Carried { .. } | LineState::Wrong { .. }), "{got:?}");
    let got = states(&["y = 3x^2", "y' = 6", "y'' = 6 ?"]);
    assert!(is_grey(&got[2]), "{got:?}");
}

/// A formula can still fold to a number at a point where it has no value.
#[test]
fn a_value_where_the_function_has_none_is_not_proved() {
    for (f, claim) in [
        ("f(x) = x^x", "f(0) = 1"),
        ("f(x) = |sin(x)|", "f'(0) = 0"),
        ("f(x) = |ln(x)|", "f'(1) = 0"),
        ("f(x) = sin(x)/|sin(x)|", "f(0) = 0"),
    ] {
        let got = states(&[f, claim]);
        assert!(is_grey(&got[1]), "{f} ; {claim}: {got:?}");
    }
    for (f, claim) in [
        ("f(x) = x^x", "f(2) = 4"),
        ("f(x) = arcsin(x)", "f(1) = pi/2"),
        ("f(x) = sqrt(sin(x))", "f(pi) = 0"),
        ("f(x) = tan(x)", "f(1) = tan(1)"),
        ("f(x) = sin(x\u{b0})", "f(30) = 1/2"),
    ] {
        let got = states(&[f, claim]);
        assert!(is_proved(&got[1]), "{f} ; {claim}: {got:?}");
    }
}
