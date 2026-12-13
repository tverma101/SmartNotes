//! Whole Calculus 1 pages followed line by line: each page below is
//! proved green where the argument is exact, and its false twins
//! (wrong sign, wrong factor, wrong root, missing root, wrong value)
//! are never green, with the red on the line that is actually false.
//! Lines are judged only against the statements above them, so a
//! false intermediate line is red and true lines below it recover.

use smartnotes::check::{check, LineState};

fn states(lines: &[&str]) -> Vec<LineState> {
    check(lines).lines
}

fn is_green(state: &LineState) -> bool {
    matches!(
        state,
        LineState::Limit { .. }
            | LineState::Derivative { .. }
            | LineState::Integral { .. }
            | LineState::Definite
            | LineState::Proven
    )
}

fn is_wrong(state: &LineState) -> bool {
    matches!(state, LineState::Wrong { .. })
}

fn is_grey(state: &LineState) -> bool {
    matches!(state, LineState::Unsupported(_))
}

#[test]
fn chained_derivative_to_zero_then_critical_points() {
    let page = states(&[
        "f(x) = x^3-3x",
        "f'(x) = 3x^2-3 = 0",
        "x = 1 or x = -1",
    ]);
    assert!(matches!(page[0], LineState::Premise));
    assert!(matches!(page[1], LineState::Premise), "the = 0 line asks");
    assert!(matches!(page[2], LineState::Proven), "the roots follow");

    // Wrong sign in the derivative: that line is red, the true root
    // line below it is recovered, never green on the false premise.
    let twin = states(&[
        "f(x) = x^3-3x",
        "f'(x) = 3x^2+3 = 0",
        "x = 1 or x = -1",
    ]);
    assert!(is_wrong(&twin[1]), "wrong-sign derivative must be red");
    assert!(!is_green(&twin[2]), "roots must not be green from a false line");
    assert!(matches!(twin[2], LineState::Recovered));

    // A missing root is not a complete answer: never green.
    let missing = states(&[
        "f(x) = x^3-3x",
        "f'(x) = 3x^2-3 = 0",
        "x = 1",
    ]);
    assert!(!is_green(&missing[2]), "one of two roots must not be green");
}

#[test]
fn standalone_zero_equation_then_roots() {
    let page = states(&[
        "f(x) = x^3-3x",
        "f'(x) = 3x^2-3",
        "3x^2-3 = 0",
        "x = 1 or x = -1",
    ]);
    assert!(matches!(page[3], LineState::Proven));

    let factored = states(&[
        "f(x) = x^3-3x",
        "f'(x) = 3x^2-3",
        "3(x-1)(x+1) = 0",
        "x = 1 or x = -1",
    ]);
    assert!(matches!(factored[3], LineState::Proven));

    // A wrong root beside the right one is red on the root line.
    let twin = states(&[
        "f(x) = x^3-3x",
        "f'(x) = 3x^2-3",
        "3x^2-3 = 0",
        "x = 1 or x = 2",
    ]);
    assert!(is_wrong(&twin[3]), "wrong root must be red");
}

#[test]
fn named_derivatives_page() {
    let page = states(&[
        "s(t) = t^3-6t^2+9t",
        "v(t) = s'(t)",
        "v(t) = 3t^2-12t+9",
        "v(t) = 0",
        "t = 1 or t = 3",
        "a(t) = v'(t) = 6t-12",
    ]);
    assert!(matches!(page[1], LineState::Premise));
    assert!(matches!(page[2], LineState::Proven));
    assert!(matches!(page[3], LineState::Premise));
    assert!(matches!(page[4], LineState::Proven));
    assert!(
        matches!(page[5], LineState::Derivative { .. }),
        "acceleration line must be green"
    );

    // Sign twin on the acceleration value.
    let twin = states(&[
        "s(t) = t^3-6t^2+9t",
        "v(t) = s'(t)",
        "a(t) = v'(t) = -(6t-12)",
    ]);
    assert!(is_wrong(&twin[2]), "sign-flipped acceleration must be red");

    // Wrong velocity value.
    let twin = states(&[
        "s(t) = t^3-6t^2+9t",
        "v(t) = s'(t)",
        "v(t) = 3t^2-12t-9",
    ]);
    assert!(is_wrong(&twin[2]), "wrong velocity must be red");
}

#[test]
fn height_and_velocity_pages() {
    let page = states(&[
        "h = 40t-5t^2",
        "dh/dt = 40-10t",
        "40-10t = 0",
        "t = 4",
    ]);
    assert!(matches!(page[1], LineState::Derivative { .. }));
    assert!(matches!(page[3], LineState::Proven));

    let named = states(&["h = 40t-5t^2", "v = dh/dt = 40-10t"]);
    assert!(matches!(named[1], LineState::Derivative { .. }));

    let twin = states(&["h = 40t-5t^2", "dh/dt = 40+10t"]);
    assert!(is_wrong(&twin[1]), "sign-flipped rate must be red");

    let twin = states(&["h = 40t-5t^2", "dh/dt = 40-10t", "40-10t = 0", "t = 5"]);
    assert!(is_wrong(&twin[3]), "wrong root must be red");
}

#[test]
fn any_letter_and_pi_derivatives() {
    for line in [
        "d/dt (t^2+3t) = 2t+3",
        "d/dr (pi r^2) = 2 pi r",
        "d/dt (t^3) = 3t^2",
    ] {
        assert!(
            matches!(states(&[line])[0], LineState::Derivative { .. }),
            "true claim must be green: {line}"
        );
    }
    assert!(is_wrong(&states(&["d/dr (pi r^2) = 2r"])[0]), "dropped pi must be red");
    // A body in another letter than the claim's stays grey, never green.
    for line in ["d/ds (r^2) = 2r", "d/dt (t^2+3s) = 2t+3"] {
        let verdict = states(&[line]);
        assert!(!is_green(&verdict[0]), "must not be green: {line}");
        assert!(is_grey(&verdict[0]), "must stay grey: {line}");
    }
}

#[test]
fn second_derivative_comparison_page() {
    let page = states(&["f(x) = x^3-3x", "f''(x) = 6x", "f''(1) = 6 > 0"]);
    assert!(matches!(page[2], LineState::Proven));

    let other = states(&["f(x) = x^3-3x", "f''(x) = 6x", "f''(-1) = -6 < 0"]);
    assert!(matches!(other[2], LineState::Proven));

    for bad in ["f''(1) = 6 < 0", "f''(-1) = -6 > 0", "f''(1) = 5 > 0"] {
        let twin = states(&["f(x) = x^3-3x", "f''(x) = 6x", bad]);
        assert!(is_wrong(&twin[2]), "false comparison must be red: {bad}");
    }
}

#[test]
fn tangent_and_normal_pages() {
    for first in ["y = x^2", "f(x) = x^2"] {
        let page = states(&[first, "tangent at x = 3: y = 6x-9"]);
        assert!(matches!(page[1], LineState::Proven), "tangent page: {first}");
        let twin = states(&[first, "tangent at x = 3: y = 6x+9"]);
        assert!(is_wrong(&twin[1]), "wrong tangent must be red");
    }

    let normal = states(&["y = x^2", "normal at x = 3: y = -1/6(x-3)+9"]);
    assert!(matches!(normal[1], LineState::Proven));
    let twin = states(&["y = x^2", "normal at x = 3: y = 6x-9"]);
    assert!(is_wrong(&twin[1]), "tangent slope on a normal must be red");

    // The point-slope line is the tangent only when the page says so.
    let said = states(&[
        "y = 1/x",
        "dy/dx = -1/x^2",
        "at x = 1, dy/dx = -1",
        "tangent: y-1 = -1(x-1)",
    ]);
    assert!(matches!(said[2], LineState::Proven));
    assert!(matches!(said[3], LineState::Proven));

    let unsaid = states(&[
        "y = 1/x",
        "dy/dx = -1/x^2",
        "at x = 1, dy/dx = -1",
        "y-1 = -1(x-1)",
    ]);
    assert!(!is_green(&unsaid[3]), "unsaid tangent must not be green");
    assert!(is_grey(&unsaid[3]), "unsaid tangent stays grey");
}

#[test]
fn limit_definition_page() {
    let page = states(&[
        "f(x) = x^2+1",
        "f'(x) = lim_{h->0} (f(x+h)-f(x))/h",
        "= lim_{h->0} (2xh+h^2)/h",
        "= lim_{h->0} (2x+h)",
        "= 2x",
    ]);
    assert!(matches!(page[1], LineState::Derivative { .. }));
    for (at, verdict) in page.iter().enumerate().skip(2) {
        assert!(matches!(verdict, LineState::Proven), "line {at} must be proven");
    }

    // Wrong sign on h^2: red there, recovery after, and the true
    // final line green again — never green from the false step.
    let twin = states(&[
        "f(x) = x^2+1",
        "f'(x) = lim_{h->0} (f(x+h)-f(x))/h",
        "= lim_{h->0} (2xh-h^2)/h",
        "= lim_{h->0} (2x+h)",
        "= 2x",
    ]);
    assert!(is_wrong(&twin[2]), "false algebra step must be red");
    assert!(matches!(twin[3], LineState::Recovered));
    assert!(matches!(twin[4], LineState::Proven));

    // Wrong coefficient in the expansion.
    let twin = states(&[
        "f(x) = x^2+1",
        "f'(x) = lim_{h->0} (f(x+h)-f(x))/h",
        "= lim_{h->0} (3xh+h^2)/h",
        "= 2x",
    ]);
    assert!(is_wrong(&twin[2]), "wrong coefficient must be red");
    assert!(!is_green(&twin[3]) || matches!(twin[3], LineState::Recovered));
}

#[test]
fn chain_rule_with_named_inside_page() {
    let page = states(&[
        "y = u^3, u = 2x+1",
        "dy/du = 3u^2",
        "du/dx = 2",
        "dy/dx = 3u^2*2",
        "dy/dx = 6(2x+1)^2",
    ]);
    for (at, verdict) in page.iter().enumerate().skip(1) {
        assert!(
            matches!(verdict, LineState::Derivative { .. }),
            "line {at} must be green"
        );
    }

    // Missing chain factor.
    let twin = states(&[
        "y = u^3, u = 2x+1",
        "dy/du = 3u^2",
        "du/dx = 2",
        "dy/dx = 3u^2",
    ]);
    assert!(is_wrong(&twin[3]), "missing chain factor must be red");

    // Doubled final factor.
    let twin = states(&[
        "y = u^3, u = 2x+1",
        "dy/du = 3u^2",
        "du/dx = 2",
        "dy/dx = 3u^2*2",
        "dy/dx = 12(2x+1)^2",
    ]);
    assert!(is_wrong(&twin[4]), "doubled factor must be red");
}

#[test]
fn mean_value_theorem_page() {
    let page = states(&["f(x) = x^3-3x", "f'(c) = (f(3)-f(1))/(3-1)"]);
    assert!(matches!(page[1], LineState::Proven));

    // The average slope on [1, 3] is 10, not 12.
    let good = states(&["f(x) = x^3-3x", "f'(c) = (f(3)-f(1))/(3-1) = 10"]);
    assert!(matches!(good[1], LineState::Proven));
    let twin = states(&["f(x) = x^3-3x", "f'(c) = (f(3)-f(1))/(3-1) = 12"]);
    assert!(is_wrong(&twin[1]), "wrong average slope must be red");
}

#[test]
fn related_rates_and_optimisation_pages() {
    let page = states(&[
        "V = (4/3)pi r^3",
        "dV/dt = 4pi r^2 dr/dt",
        "dV/dt = 100",
        "r = 5",
        "100 = 4pi(5)^2 dr/dt",
        "dr/dt = 1/pi",
    ]);
    assert!(matches!(page[1], LineState::Proven));
    assert!(matches!(page[4], LineState::Proven));
    assert!(matches!(page[5], LineState::Proven));

    let twin = states(&[
        "V = (4/3)pi r^3",
        "dV/dt = 4pi r^2 dr/dt",
        "dV/dt = 100",
        "r = 5",
        "100 = 4pi(5)^2 dr/dt",
        "dr/dt = 2/pi",
    ]);
    assert!(is_wrong(&twin[5]), "doubled rate must be red");

    // The optimiser picks the critical point as a premise; the
    // value there is then proved, and a wrong value is red.
    let opt = states(&["A = x(20-2x)", "dA/dx = 20-4x", "x = 5", "A = 50"]);
    assert!(matches!(opt[3], LineState::Proven));
    let twin = states(&["A = x(20-2x)", "dA/dx = 20-4x", "x = 5", "A = 40"]);
    assert!(is_wrong(&twin[3]), "wrong maximum value must be red");
}

#[test]
fn lhopital_written_steps_and_linearisation() {
    for line in [
        "lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1",
        "lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1",
        "lim_{x->0} (e^x-1)/x = lim_{x->0} e^x/1 = 1",
    ] {
        assert!(is_green(&states(&[line])[0]), "must be green: {line}");
    }
    for line in [
        "lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/x = 1",
        "lim_{x->0} (e^x-1)/x = lim_{x->0} e^x/1 = 2",
    ] {
        assert!(is_wrong(&states(&[line])[0]), "must be red: {line}");
    }

    let page = states(&["f(x) = x^2+1", "L(x) = f(2)+f'(2)(x-2)"]);
    assert!(matches!(page[1], LineState::Proven));

    let twin = states(&["f(x) = x^2+1", "L(x) = f(2)+2(x-2)"]);
    assert!(is_wrong(&twin[1]), "wrong slope in the linearisation must be red");
}

fn wrong_count(got: &[LineState]) -> usize {
    got.iter()
        .filter(|state| matches!(state, LineState::Wrong { .. } | LineState::Carried { .. }))
        .count()
}

fn is_recovered_or_proven(state: &LineState) -> bool {
    matches!(state, LineState::Recovered | LineState::Proven)
}

#[test]
fn newtons_method_page_with_exact_iterates() {
    let page = [
        "f(x) = x^2-2",
        "x_0 = 1",
        "x_1 = x_0 - f(x_0)/f'(x_0)",
        "x_1 = 3/2",
        "x_2 = 17/12",
    ];
    let got = states(&page);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    assert!(matches!(got[1], LineState::Premise), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    assert!(matches!(got[3], LineState::Proven), "{got:?}");
    assert!(matches!(got[4], LineState::Proven), "{got:?}");

    // One mistake: the flipped sign in the update, judged on its own
    // page so the iterates after it are not carried by it here.
    let flipped = [
        "f(x) = x^2-2",
        "x_0 = 1",
        "x_1 = x_0 + f(x_0)/f'(x_0)",
        "x_1 = 3/2",
        "x_2 = 17/12",
    ];
    let got = states(&flipped);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    assert!(is_recovered_or_proven(&got[3]), "{got:?}");
    assert!(is_recovered_or_proven(&got[4]), "{got:?}");

    let wrong_iterate = [
        "f(x) = x^2-2",
        "x_0 = 1",
        "x_1 = 2",
        "x_2 = 17/12",
    ];
    let got = states(&wrong_iterate);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    assert!(is_recovered_or_proven(&got[3]), "{got:?}");
    assert_eq!(wrong_count(&got), 1, "{got:?}");
}

#[test]
fn riemann_sum_pages_with_exact_values() {
    let page = [
        "f(x) = x^2",
        "L_4 = (1/4)(f(0)+f(1/4)+f(1/2)+f(3/4))",
        "L_4 = 7/32",
    ];
    let got = states(&page);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");

    let right_page = [
        "f(x) = x^2",
        "R_4 = (1/4)(f(1/4)+f(1/2)+f(3/4)+f(1))",
        "R_4 = 15/32",
    ];
    let got = states(&right_page);
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");

    let wrong_value = [
        "f(x) = x^2",
        "L_4 = (1/4)(f(0)+f(1/4)+f(1/2)+f(3/4))",
        "L_4 = 7/16",
    ];
    let got = states(&wrong_value);
    assert!(matches!(got[2], LineState::Wrong { .. }), "{got:?}");
    assert_eq!(wrong_count(&got), 1, "{got:?}");

    let wrong_factor = [
        "f(x) = x^2",
        "L_4 = (1/5)(f(0)+f(1/4)+f(1/2)+f(3/4))",
    ];
    let got = states(&wrong_factor);
    assert!(matches!(got[1], LineState::Wrong { .. }), "{got:?}");
}
