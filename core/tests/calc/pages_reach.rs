//! Whole Calculus 1 pages followed line by line: each page below is
//! proved green where the argument is exact, and its false twins
//! (wrong sign, wrong factor, wrong root, missing root, wrong value)
//! are never green, with the red on the line that is actually false.
//! Lines are judged only against the statements above them, so a
//! false intermediate line is red and true lines below it recover.

use smartnotes::check::{check, LineState};
use smartnotes::math::StepError;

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
            | LineState::Application
            | LineState::Area
            | LineState::Improper { .. }
            | LineState::Trig { .. }
            | LineState::Unit
            | LineState::Series { .. }
            | LineState::Given
            | LineState::Discrete
    )
}

/// A whole page: every line decided green or premise, except the one
/// marked line when `red` is given, which must be the only red line.
/// Lines after a red line may recover instead of proving.
fn assert_page(lines: &[&str], red: Option<usize>) {
    let got = states(lines);
    assert_eq!(got.len(), lines.len(), "page {lines:?}");
    for (at, state) in got.iter().enumerate() {
        if red == Some(at) {
            assert!(is_wrong(state), "line {at} ({}) must be red in {lines:?}", lines[at]);
        } else {
            assert!(
                !is_wrong(state),
                "line {at} ({}) must not be red in {lines:?}",
                lines[at]
            );
            assert!(
                is_green(state)
                    || matches!(state, LineState::Premise)
                    || (red.is_some_and(|r| at > r)
                        && matches!(state, LineState::Recovered)),
                "line {at} ({}) must be decided in {lines:?}, got {state:?}",
                lines[at]
            );
        }
    }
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
    assert!(matches!(unsaid[3], LineState::Premise), "an unsaid tangent starts its own work");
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
fn numbered_points_and_roots_are_not_iterates() {
    for page in [
        &["f(x) = x^2", "x_0 = 0", "x_1 = 1/2", "x_2 = 1", "x_3 = 3/2"][..],
        &["f(x) = 3x^2-2x-3", "x_0 = 1", "x_1 = 3/2", "x_2 = 2"],
        &["f(x) = 2x+1", "x_1 = 1", "x_2 = 3", "y_1 = 3", "y_2 = 7"],
        &["f(x) = x^2-5x+6", "f(x) = 0", "x_1 = 2", "x_2 = 3"],
    ] {
        assert_eq!(wrong_count(&states(page)), 0, "{page:?}");
    }
    // One number that is the step on shows the method.
    for page in [&["f(x) = x^2-2", "x_0 = 1", "x_1 = 3/2", "x_2 = 5/4"][..], &["f(x) = x^2-2", "x_0 = 1", "x_1 = 1.5", "x_2 = 1.4167", "x_3 = 1.5"]] {
        assert_eq!(wrong_count(&states(page)), 1, "{page:?}");
        assert!(matches!(states(page).last(), Some(LineState::Wrong { .. })), "{page:?}");
    }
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

#[test]
fn concavity_page_for_a_cubic() {
    assert_page(
        &[
            "f(x) = x^3",
            "f'(x) = 3x^2",
            "f''(x) = 6x",
            "f is concave down on (-inf, 0)",
            "f is concave up on (0, inf)",
        ],
        None,
    );
    assert_page(
        &[
            "f(x) = x^3",
            "f'(x) = 3x^2",
            "f''(x) = 6x",
            "f is concave down on (-inf, 0)",
            "f is concave down on (0, inf)",
        ],
        Some(4),
    );
}

#[test]
fn inflection_point_page() {
    assert_page(
        &["f(x) = x^3-3x^2", "f''(x) = 6x-6", "f has an inflection point at x = 1"],
        None,
    );
    assert_page(
        &["f(x) = x^3-3x^2", "f''(x) = 6x-6", "f has an inflection point at x = 2"],
        Some(2),
    );
}

#[test]
fn critical_points_pages() {
    assert_page(
        &[
            "f(x) = x^3-3x",
            "f'(x) = 3x^2-3",
            "f has critical points at x = 1, x = -1",
        ],
        None,
    );
    // Naming a point that is not critical is red.
    assert_page(
        &[
            "f(x) = x^3-3x",
            "f'(x) = 3x^2-3",
            "f has critical points at x = 1, x = 2",
        ],
        Some(2),
    );
    // The hole at x = 1 is not a critical point: the function is not
    // defined there.
    assert_page(
        &["f(x) = x^2/(x-1)", "f has critical points at x = 0, x = 2"],
        None,
    );
    assert_page(
        &[
            "f(x) = x^2/(x-1)",
            "f has critical points at x = 0, x = 1, x = 2",
        ],
        Some(1),
    );
}

#[test]
fn mean_value_solve_pages() {
    assert_page(
        &["f(x) = x^3", "f'(c) = (f(2)-f(-1))/(2-(-1))", "c = 1"],
        None,
    );
    assert_page(
        &["f(x) = x^3", "f'(c) = (f(2)-f(-1))/(2-(-1))", "c = 2"],
        Some(2),
    );
    // The other algebraic root sits on the endpoint, outside the open
    // interval the theorem needs.
    assert_page(
        &["f(x) = x^3", "f'(c) = (f(2)-f(-1))/(2-(-1))", "c = -1"],
        Some(2),
    );
    assert_page(
        &["f(x) = x^2-2x", "f'(c) = (f(2)-f(0))/(2-0)", "c = 1"],
        None,
    );
    assert_page(
        &["f(x) = x^2-2x", "f'(c) = (f(2)-f(0))/(2-0)", "c = 0"],
        Some(2),
    );
}

#[test]
fn monotonic_complete_regions_pages() {
    assert_page(
        &[
            "f(x) = x^3-3x",
            "f is increasing on (-inf, -1) or (1, inf)",
            "f is decreasing on (-1, 1)",
        ],
        None,
    );
    assert_page(
        &[
            "f(x) = x^3-3x",
            "f is increasing on (-inf, inf)",
            "f is decreasing on (-1, 1)",
        ],
        Some(1),
    );
}

#[test]
fn local_extrema_page() {
    assert_page(
        &[
            "f(x) = x^3-3x",
            "f has a local maximum at x = -1",
            "f has a local minimum at x = 1",
        ],
        None,
    );
    assert_page(
        &[
            "f(x) = x^3-3x",
            "f has a local maximum at x = -1",
            "f has a local maximum at x = 1",
        ],
        Some(2),
    );
}

#[test]
fn closed_interval_extrema_page() {
    assert_page(
        &[
            "f(x) = x^2-4x+3",
            "f(x) on [0, 5] has minimum -1 at x = 2",
            "f(x) on [0, 5] has maximum 8 at x = 5",
        ],
        None,
    );
    assert_page(
        &[
            "f(x) = x^2-4x+3",
            "f(x) on [0, 5] has minimum 0 at x = 2",
            "f(x) on [0, 5] has maximum 8 at x = 5",
        ],
        Some(1),
    );
    // The endpoint value is not the maximum here.
    assert_page(
        &[
            "f(x) = x^2-4x+3",
            "f(x) on [0, 5] has minimum -1 at x = 2",
            "f(x) on [0, 5] has maximum 3 at x = 5",
        ],
        Some(2),
    );
}

#[test]
fn tangent_and_normal_line_page() {
    assert_page(
        &[
            "f(x) = x^2",
            "tangent at x = 2: y = 4x-4",
            "normal at x = 2: y = -1/4(x-2)+4",
        ],
        None,
    );
    assert_page(
        &[
            "f(x) = x^2",
            "tangent at x = 2: y = 4x-4",
            "normal at x = 2: y = 1/4(x-2)+4",
        ],
        Some(2),
    );
}

#[test]
fn linearisation_page() {
    assert_page(&["f(x) = x^3", "L(x) = f(2)+f'(2)(x-2)"], None);
    assert_page(&["f(x) = x^3", "L(x) = f(2)+8(x-2)"], Some(1));
}

#[test]
fn optimisation_page() {
    assert_page(
        &["A = x(24-2x)", "dA/dx = 24-4x", "x = 6", "A = 72"],
        None,
    );
    assert_page(
        &["A = x(24-2x)", "dA/dx = 24-4x", "x = 6", "A = 70"],
        Some(3),
    );
}

#[test]
fn fundamental_theorem_page() {
    assert_page(
        &[
            r"d/dx \int_{0}^{x} t^2 dt = x^2",
            r"d/dx \int_{0}^{x} e^t dt = e^x",
            "int_0^x t^2 dt = x^3/3",
        ],
        None,
    );
    assert_page(
        &[
            r"d/dx \int_{0}^{x} t^2 dt = x^2",
            r"d/dx \int_{0}^{x} e^t dt = e^x",
            "int_0^x t^2 dt = x^3",
        ],
        Some(2),
    );
}

#[test]
fn disc_and_washer_value_page() {
    assert_page(
        &["int_0^3 (9-x^2) dx = 18", "int_0^3 sqrt(9-x^2) dx = 9pi/4"],
        None,
    );
    assert_page(
        &["int_0^3 (9-x^2) dx = 18", "int_0^3 sqrt(9-x^2) dx = 9pi/2"],
        Some(1),
    );
}

#[test]
fn improper_integral_pages() {
    assert_page(
        &["int_1^inf 1/x^2 dx = 1", "int_0^inf e^(-x) dx = 1"],
        None,
    );
    assert_page(
        &["int_1^inf 1/x^2 dx = 1", "int_0^inf e^(-x) dx = 2"],
        Some(1),
    );
    assert_page(
        &["int_0^1 ln(x) dx = -1", "int_0^4 1/sqrt(x) dx = 4"],
        None,
    );
    assert_page(
        &["int_0^1 ln(x) dx = 1", "int_0^4 1/sqrt(x) dx = 4"],
        Some(0),
    );
}

#[test]
fn partial_fractions_page() {
    assert_page(
        &["1/(x^2-1)", "= (1/2)/(x-1) - (1/2)/(x+1)"],
        None,
    );
    assert_page(
        &["1/(x^2-1)", "= (1/2)/(x-1) + (1/2)/(x+1)"],
        Some(1),
    );
    // A repeated root, split and recombined.
    assert_page(
        &["1/(x*(x-1)^2)", "= 1/x - 1/(x-1) + 1/(x-1)^2"],
        None,
    );
    assert_page(
        &["1/(x*(x-1)^2)", "= 1/x - 1/(x-1) - 1/(x-1)^2"],
        Some(1),
    );
}

#[test]
fn second_derivative_operator_page() {
    assert_page(
        &["d^2/dx^2 (x^4) = 12x^2", "d^2/dx^2 (x^5) = 20x^3"],
        None,
    );
    assert_page(
        &["d^2/dx^2 (x^4) = 12x^2", "d^2/dx^2 (x^5) = 20x^2"],
        Some(1),
    );
    assert_page(&["y = x^4", "y'' = 12x^2"], None);
    assert_page(&["y = x^4", "y'' = 4x^3"], Some(1));
}

#[test]
fn concave_quartic_page() {
    assert_page(
        &[
            "f(x) = x^4",
            "f''(x) = 12x^2",
            "f is concave up on (-inf, 0) or (0, inf)",
        ],
        None,
    );
    assert_page(
        &[
            "f(x) = x^4",
            "f''(x) = 12x^2",
            "f is concave down on (-inf, 0)",
        ],
        Some(2),
    );
}

#[test]
fn mixed_limit_value_page() {
    assert_page(
        &[
            "lim_{x->0} (e^x-1)/x = 1",
            "lim_{x->inf} (3x^2+1)/(x^2-4) = 3",
        ],
        None,
    );
    assert_page(
        &[
            "lim_{x->0} (e^x-1)/x = 1",
            "lim_{x->inf} (3x^2+1)/(x^2-4) = 1",
        ],
        Some(1),
    );
}

#[test]
fn antiderivative_and_evaluation_page() {
    assert_page(&["int 2x dx = x^2 + C", "int_0^2 2x dx = 4"], None);
    assert_page(&["int 2x dx = 2x^2 + C", "int_0^2 2x dx = 4"], Some(0));
}

#[test]
fn named_product_page() {
    assert_page(
        &["f(x) = x^2", "g(x) = x^3", "f(x)*g(x) = x^5"],
        None,
    );
    assert_page(
        &["f(x) = x^2", "g(x) = x^3", "f(x)*g(x) = x^6"],
        Some(2),
    );
}

#[test]
fn area_pages() {
    assert_page(
        &[
            "area under x^2 from 0 to 1 = 1/3",
            "area under -x^2 from 0 to 1 = 1/3",
        ],
        None,
    );
    assert_page(
        &[
            "area under x^2 from 0 to 1 = 1/3",
            "area under -x^2 from 0 to 1 = -1/3",
        ],
        Some(1),
    );
}

#[test]
fn related_rates_page() {
    assert_page(
        &[
            "V = pi r^2 h",
            "dV/dt = pi(2r*h*dr/dt + r^2*dh/dt)",
            "r = 3",
            "h = 6",
            "dr/dt = 2",
            "dh/dt = 3",
            "dV/dt = 99pi",
        ],
        None,
    );
    assert_page(
        &[
            "V = pi r^2 h",
            "dV/dt = pi(2r*h*dr/dt + r^2*dh/dt)",
            "r = 3",
            "h = 6",
            "dr/dt = 2",
            "dh/dt = 3",
            "dV/dt = 98pi",
        ],
        Some(6),
    );
}

#[test]
fn an_equation_after_a_finished_claim_starts_its_own_work() {
    let page = states(&["d/dx (x^2-4x) = 2x-4", "2x-4 = 0", "x = 2"]);
    assert!(is_green(&page[0]));
    assert_eq!(page[1..], [LineState::Premise, LineState::Proven]);
    let twin = states(&["d/dx (x^2-4x) = 2x-4", "2x-4 = 0", "x = -2"]);
    assert!(is_wrong(&twin[2]));

    // Values written one under another are a list, so none is wrong.
    for page in [
        ["d/dx (x^3-3x) = 3x^2-3", "x = 1", "x = -1"],
        ["int_0^2 x dx = 2", "x = 0", "x = 2"],
        ["int_0^2 x dx = 2", "4/2 = 2", "3/2 = 1.5"],
    ] {
        let page = states(&page);
        assert!(is_green(&page[0]));
        assert!(is_grey(&page[1]) && is_grey(&page[2]), "{page:?}");
    }
}

#[test]
fn critical_points_of_exponentials_and_logarithms() {
    let page = states(&["f(x) = x e^(-x)", "f'(x) = (1-x)e^(-x)", "(1-x)e^(-x) = 0", "x = 1", "f(1) = 1/e"]);
    assert!(page[1..].iter().all(is_green), "{page:?}");
    let twin = states(&["f(x) = x e^(-x)", "f'(x) = (1-x)e^(-x)", "(1-x)e^(-x) = 0", "x = -1"]);
    assert!(is_wrong(&twin[3]));

    let page = states(&["ln(x) + 1 = 0", "ln(x) = -1", "x = e^(-1)"]);
    assert!(page[1..].iter().all(is_green), "{page:?}");
    let twin = states(&["ln(x) + 1 = 0", "ln(x) = -1", "x = e"]);
    assert!(is_wrong(&twin[2]));
}

#[test]
fn a_squared_equation_may_have_an_extra_answer_until_it_is_tried() {
    let extra = LineState::Unsupported(smartnotes::math::StepError::ExtraSolutions);
    let page = states(&["sqrt(x) = x-2", "x = (x-2)^2", "x^2-5x+4 = 0", "x = 1 or x = 4", "x = 4"]);
    assert_eq!(page[1..4], [extra.clone(), extra.clone(), extra.clone()]);
    assert!(is_green(&page[4]));
    let twin = states(&["sqrt(x) = x-2", "x = (x-2)^2", "x^2-5x+4 = 0", "x = 1"]);
    assert!(is_wrong(&twin[3]));
}

#[test]
fn a_trig_equation_to_solve_is_not_a_false_identity() {
    let grey = |state: &LineState| matches!(state, LineState::Unsupported(StepError::TrigEquation));
    let page = states(&[
        "f(x) = sin(x)+cos(x)",
        "f'(x) = cos(x)-sin(x)",
        "cos(x)-sin(x) = 0",
        "cos(x) = sin(x)",
    ]);
    assert!(grey(&page[2]) && grey(&page[3]), "{page:?}");
    assert!(grey(&states(&["f(x) = sin(x)+cos(x)", "f'(x) = cos(x)-sin(x)", "sin(x) = cos(x)"])[2]));
    // A lone claim and a slip are still wrong.
    for wrong in [
        &["sin(x)^2+cos(x)^2 = 0"][..],
        &["sin(x)+cos(x) = 1"],
        &["sin(x)^2+cos(x)^2 = 2"],
        &["sin(x)+cos(x) = 2"],
        &["sin(x) = cos(x)"],
        &["cos(x)-sin(x) = 0", "cos(x) = 2sin(x)"],
        &["sin(2x) = 2sin(x)"],
    ] {
        let page = states(wrong);
        assert!(matches!(page.last(), Some(LineState::Wrong { .. })), "{wrong:?}: {page:?}");
    }
}

#[test]
fn substitution_pages_past_rational_functions() {
    for page in [
        &["int 2x cos(x^2) dx", "u = x^2", "du = 2x dx", "= int cos(u) du", "= sin(u) + C", "= sin(x^2) + C"][..],
        &["int x e^(x^2) dx", "u = x^2", "du = 2x dx", "= 1/2 int e^u du", "= 1/2 e^u + C", "= 1/2 e^(x^2) + C"],
        &["int x sqrt(x+1) dx", "u = x+1", "du = dx", "= int (u-1)sqrt(u) du", "= 2/5 u^(5/2) - 2/3 u^(3/2) + C"],
        &["int ln(x)/x dx", "u = ln(x)", "du = 1/x dx", "= int u du", "= u^2/2 + C", "= ln(x)^2/2 + C"],
        &["int tan(x) dx", "u = cos(x)", "du = -sin(x) dx", "= -int 1/u du", "= -ln|u| + C", "= -ln|cos(x)| + C"],
        &["int_1^e ln(x)/x dx", "u = ln(x)", "du = 1/x dx", "= int_0^1 u du", "= 1/2"],
        &["int_0^2 x e^(x^2) dx", "u = x^2", "du = 2x dx", "= 1/2 int_0^4 e^u du", "= 1/2(e^4-1)"],
        &["int_0^1 x sqrt(1-x^2) dx", "u = 1-x^2", "du = -2x dx", "= -1/2 int_1^0 sqrt(u) du", "= 1/3"],
    ] {
        assert_page(page, None);
    }
}

#[test]
fn a_differential_may_be_turned_round() {
    for line in ["du = 2xdx", "dx = du/(2x)", "x dx = du/2", "x dx = 1/2 du", "1/2 du = x dx"] {
        assert_page(&["int x e^(x^2) dx", "u = x^2", line, "= 1/2 int e^u du"], None);
    }
    assert_page(&["int x e^(x^2) dx", "u = x^2", "x dx = 2du"], Some(2));
    assert_page(&["int x e^(x^2) dx", "u = x^2", "x dx = du/2", "= int e^u du"], Some(3));
}

#[test]
fn slips_in_a_substitution_are_red() {
    assert_page(&["int x sqrt(x+1) dx", "u = x+1", "du = dx", "= int (u+1)sqrt(u) du"], Some(3));
    assert_page(&["int_1^e ln(x)/x dx", "u = ln(x)", "du = 1/x dx", "= int_1^e u du"], Some(3));
    assert_page(&["int_0^2 x e^(x^2) dx", "u = x^2", "du = 2x dx", "= 1/2 int_0^2 e^u du"], Some(3));
    // Rounded is not wrong.
    let page = states(&["int_0^2 x e^(x^2) dx", "= 26.799"]);
    assert!(is_grey(&page[1]), "{page:?}");
}

#[test]
fn integration_by_parts_pages() {
    for page in [
        &["int x e^x dx", "u = x", "dv = e^x dx", "du = dx", "v = e^x", "= uv - int v du", "= x e^x - int e^x dx", "= x e^x - e^x + C"][..],
        &["int x ln(x) dx", "u = ln(x)", "dv = x dx", "du = 1/x dx", "v = x^2/2", "= x^2/2 ln(x) - int x/2 dx", "= x^2/2 ln(x) - x^2/4 + C"],
        &["int_0^1 x e^x dx", "= [x e^x]_0^1 - int_0^1 e^x dx", "= e - (e-1)", "= 1"],
        &["int x^2 e^x dx", "= x^2 e^x - 2 int x e^x dx", "= x^2 e^x - 2(x e^x - e^x) + C"],
    ] {
        assert_page(page, None);
    }
    assert_page(&["int x e^x dx", "= x e^x + int e^x dx"], Some(1));
    assert_page(&["int x sin(x) dx", "= -x cos(x) - int cos(x) dx"], Some(1));
}

#[test]
fn critical_points_stay_where_the_function_has_a_value() {
    let states = |page: &[&str]| smartnotes::check::check(page).lines;
    // 2x - 8/x is zero at -2 too, but ln(-2) has no value.
    let top = ["f(x) = x^2 - 8ln(x)", "f'(x) = 2x - 8/x", "2x - 8/x = 0"];
    let after = |line: &str| states(&[top[0], top[1], top[2], line]).pop().unwrap();
    assert_eq!(after("x = 2"), LineState::Proven);
    for line in ["x = 2 or x = -2", "x = -2"] {
        assert_eq!(after(line), LineState::Unsupported(smartnotes::math::StepError::ExtraSolutions), "{line}");
    }
    // The line after the thrown-out root is judged as before.
    assert_eq!(states(&[top[0], top[1], top[2], "x = 2 or x = -2", "x = 2"]).pop().unwrap(), LineState::Proven);
    assert!(matches!(after("x = 3"), LineState::Wrong { .. }));
    // With a value at both, one root is not the whole answer.
    assert_eq!(
        states(&["f(x) = x^3 - 3x", "f'(x) = 3x^2 - 3", "3x^2 - 3 = 0", "x = 1"]).pop().unwrap(),
        LineState::Unsupported(smartnotes::math::StepError::IncompleteSolutions)
    );
}

#[test]
fn one_sided_limits_of_a_defined_function_are_judged() {
    let states = check(&[
        "f(x) = |x-2|/(x-2)",
        "lim_{x->2^+} f(x) = 1",
        "lim_{x->2^-} f(x) = -1",
        "lim_{x->2} f(x) = DNE",
        "lim_{x->2^-} f(x) = 1",
    ])
    .lines;
    assert!(states[1..4].iter().all(|state| matches!(state, LineState::Limit { .. })), "{states:?}");
    assert!(matches!(states[4], LineState::Wrong { .. }), "{states:?}");
}
