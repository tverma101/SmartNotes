//! Implicit differentiation, related rates, differentials and logarithmic
//! differentiation, the way a student writes them line under line.
//!
//! The first line is context. A differentiated line is right exactly when
//! it follows from differentiating that context, modulo the context
//! itself; a wrong line is red only with an exact witness, and anything
//! undecided stays grey.

use smartnotes::check::{check, check_with_cache_and_deps, check_with_deps, CheckCache, LineState};

/// A line the checker follows: proven, or true wherever both sides are
/// defined (the yellow domain-only verdict).
fn proved(s: &LineState) -> bool {
    matches!(s, LineState::Proven | LineState::ImplicitDomainOnly { .. })
}

fn wrong(s: &LineState) -> bool {
    matches!(s, LineState::Wrong { .. })
}

fn states(lines: &[&str]) -> Vec<LineState> {
    check(lines).lines
}

/// Every differentiation line is proved and nothing earlier is red.
fn assert_true(lines: &[&str]) {
    let got = states(lines);
    assert_eq!(got.len(), lines.len(), "{lines:?}");
    assert!(matches!(got[0], LineState::Premise), "{lines:?} -> {got:?}");
    for (i, s) in got.iter().enumerate().skip(1) {
        assert!(!wrong(s), "{lines:?} line {i} wrongly red: {got:?}");
    }
    assert!(proved(got.last().unwrap()), "{lines:?} -> {got:?}");
}

/// The last line is red with a witness, and no earlier line is.
fn assert_wrong_at(lines: &[&str], at: usize) {
    let got = states(lines);
    assert_eq!(got.len(), lines.len(), "{lines:?}");
    for (i, s) in got.iter().enumerate() {
        if i == at {
            assert!(wrong(s), "{lines:?} line {i} should be red: {got:?}");
        } else {
            assert!(!wrong(s), "{lines:?} line {i} should not be red: {got:?}");
        }
    }
}

#[test]
fn implicit_circle_and_product_chains() {
    assert_true(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -x/y"]);
    assert_true(&["x^2 + y^2 = 25", "2x + 2y y' = 0", "y' = -x/y"]);
    // Scaling by a nonzero constant, solved in two steps.
    assert_true(&[
        "x^2 + y^2 = 25",
        "4x + 4y y' = 0",
        "2y y' = -2x",
        "y' = -x/y",
    ]);
    // `-x/y` and `x/(-y)` are the same solved form.
    assert_true(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = x/(-y)"]);
    assert_true(&["x y = 1", "y + x y' = 0", "y' = -y/x"]);
    // On `xy = 1`, `-y/x` and `-1/x^2` agree, using the relation itself.
    assert_true(&["x y = 1", "y + x y' = 0", "y' = -1/x^2"]);
    assert_true(&["x y = 1", "y' = -1/x^2"]);
    assert_true(&[
        "x^3 + y^3 = 6xy",
        "3x^2 + 3y^2 dy/dx = 6y + 6x dy/dx",
        "dy/dx = (6y - 3x^2)/(3y^2 - 6x)",
    ]);
}

#[test]
fn solving_for_the_rate_is_green_where_it_loses_nothing() {
    // `2x + 2y dy/dx = 0` says `10 = 0` at `(5, 0)`: there is no rate
    // there to lose, so dividing by `2y` is true everywhere it can be.
    for lines in [
        ["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -x/y"],
        ["x y = 1", "y + x y' = 0", "y' = -y/x"],
        ["x^3 + y^3 = 9", "3x^2 + 3y^2 y' = 0", "y' = -x^2/y^2"],
        ["x^2 + x y + y^2 = 7", "2x + y + (x + 2y) dy/dx = 0", "dy/dx = -(2x + y)/(x + 2y)"],
        ["x^2 y + y^2 = 5", "2x y + x^2 y' + 2y y' = 0", "y' = -2x y/(x^2 + 2y)"],
    ] {
        let got = states(&lines);
        assert!(matches!(got[2], LineState::Proven), "{lines:?} {got:?}");
    }
    // Where the curve crosses itself the unsolved line still holds and the
    // solved one divides by zero: true only where both sides are defined.
    let got = states(&[
        "x^3 + y^3 = 6xy",
        "3x^2 + 3y^2 dy/dx = 6y + 6x dy/dx",
        "dy/dx = (6y - 3x^2)/(3y^2 - 6x)",
    ]);
    assert!(matches!(got[2], LineState::ImplicitDomainOnly { .. }), "{got:?}");
}

#[test]
fn one_line_may_carry_both_the_rate_and_its_value() {
    assert_true(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "(3, 4)", "dy/dx = -x/y = -3/4"]);
    assert_true(&["x^2 + y^2 = 25", "(3, 4)", "2x + 2y dy/dx = 0", "dy/dx = -x/y", "= -3/4"]);
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "(3, 4)", "dy/dx = -x/y = -4/3"], 3);
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "(3, 4)", "dy/dx = x/y = -3/4"], 3);
    let page = ["V = (4/3) pi r^3", "dV/dt = 4 pi r^2 dr/dt", "r = 3", "dr/dt = 2"];
    let with = |more: &[&'static str]| [&page[..], more].concat();
    assert_true(&with(&["dV/dt = 4 pi (3)^2 (2) = 72 pi"]));
    assert_true(&with(&["dV/dt = 4 pi (3)^2 (2)", "= 72 pi"]));
    assert_wrong_at(&with(&["dV/dt = 4 pi (3)^2 (2)", "= 24 pi"]), 5);
}

#[test]
fn explicit_functions_keep_their_own_lane() {
    for lines in [
        &["y = x^3", "dy/dx = 3x^2", "x = 2", "dy/dx = 12"][..],
        &["y = x^3", "y' = 3x^2", "y'' = 6x"][..],
        &["f(x) = x^2 + 1", "f'(x) = 2x"][..],
    ] {
        let got = states(lines);
        assert!(!got.iter().any(|s| wrong(s) || matches!(s, LineState::Unsupported(_))), "{lines:?} {got:?}");
    }
}

#[test]
fn implicit_operator_line_is_the_relation() {
    assert_true(&["d/dx (x^2 + y^2) = d/dx (25)", "2x + 2y dy/dx = 0"]);
    assert_true(&[
        "x^2 + y^2 = 25",
        "d/dx (x^2 + y^2) = d/dx (25)",
        "2x + 2y dy/dx = 0",
    ]);
    // The operator applied to the wrong sides does not follow.
    assert_wrong_at(&["x^2 + y^2 = 25", "d/dx (x^2 + y^2) = d/dx (16)"], 1);
}

#[test]
fn implicit_value_at_a_point() {
    let got = states(&[
        "x^2 + y^2 = 25",
        "2x + 2y dy/dx = 0",
        "(3, 4)",
        "dy/dx = -3/4",
    ]);
    assert!(matches!(got[2], LineState::Premise), "{got:?}");
    assert!(proved(&got[3]), "{got:?}");
    assert_true(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -3/4 at (3, 4)"]);
    assert_true(&[
        "x^2 + y^2 = 25",
        "2x + 2y dy/dx = 0",
        "x = 3",
        "y = 4",
        "dy/dx = -3/4",
    ]);
    // A wrong value is red with its point as the witness, whether the
    // point is on the line or above it.
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -4/3 at (3, 4)"], 2);
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "(3, 4)", "dy/dx = -4/3"], 3);
    // With a letter still unknown, or a point that is not on the curve, a
    // bare number is data the checker cannot argue with.
    for lines in [
        ["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "x = 3", "dy/dx = -4/3"],
        ["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "(3, 3)", "dy/dx = -4/3"],
    ] {
        let got = states(&lines);
        assert!(!proved(&got[3]) && !wrong(&got[3]), "{got:?}");
    }
}

#[test]
fn related_rates_lines() {
    assert_true(&["x^2 + y^2 = 25", "2x dx/dt + 2y dy/dt = 0"]);
    assert_true(&["V = (4/3) pi r^3", "dV/dt = 4 pi r^2 dr/dt"]);
    assert_true(&["A = pi r^2", "dA/dt = 2 pi r dr/dt"]);
    assert_true(&["s = pi r^2", "ds/dt = 2 pi r dr/dt"]);
    assert_true(&["V = pi r^2 h", "dV/dt = 2 pi r h dr/dt + pi r^2 dh/dt"]);
    // Stated numbers are context; the substituted value is the claim.
    let got = states(&[
        "V = (4/3) pi r^3",
        "dV/dt = 4 pi r^2 dr/dt",
        "r = 3",
        "dr/dt = 2",
        "dV/dt = 72 pi",
    ]);
    assert!(matches!(got[2], LineState::Premise), "{got:?}");
    assert!(matches!(got[3], LineState::Premise), "{got:?}");
    assert!(proved(&got[4]), "{got:?}");
    // A wrong coefficient is red.
    assert_wrong_at(&["A = pi r^2", "dA/dt = pi r dr/dt"], 1);
    // With every other number stated, a wrong value is a wrong answer.
    let page = ["V = (4/3) pi r^3", "dV/dt = 4 pi r^2 dr/dt", "r = 3", "dr/dt = 2", "dV/dt = 36 pi"];
    assert_wrong_at(&page, 4);
    // With one still missing it is a number the question gave.
    let got = states(&[page[0], page[1], page[2], page[4]]);
    assert!(!proved(&got[3]) && !wrong(&got[3]), "{got:?}");
    assert_true(&[page[0], page[1], page[2], page[4], "dr/dt = 1"]);
}

#[test]
fn a_rate_through_another_letter() {
    let curve = ["x = t^2", "y = t^3", "dx/dt = 2t", "dy/dt = 3t^2"];
    let under = |rest: &[&'static str]| [&curve[..], rest].concat();
    assert_true(&under(&["dy/dx = (dy/dt)/(dx/dt)", "dy/dx = 3t^2/(2t)", "dy/dx = 3t/2", "t = 1", "dy/dx = 3/2"]));
    assert_wrong_at(&under(&["dy/dx = 2t/(3t^2)"]), 4);
    assert_wrong_at(&under(&["dy/dx = 3t/2", "t = 1", "dy/dx = 5/2"]), 6);
    assert_true(&["x = cos(t)", "y = sin(t)", "dx/dt = -sin(t)", "dy/dt = cos(t)", "dy/dx = -cos(t)/sin(t)"]);
    let chain = ["y = (x^2+1)^5", "u = x^2+1", "y = u^5", "dy/du = 5u^4", "du/dx = 2x"];
    let under = |rest: &[&'static str]| [&chain[..], rest].concat();
    assert_true(&under(&["dy/dx = dy/du * du/dx", "dy/dx = 5u^4 * 2x", "dy/dx = 10x(x^2+1)^4"]));
    assert_wrong_at(&under(&["dy/dx = 5u^4 * 2"]), 5);
    assert_wrong_at(&under(&["dy/dx = 5u^4 * 2x", "dy/dx = 5(x^2+1)^4"]), 6);
    assert_true(&["A = pi r^2", "r = 2t", "dA/dt = 2pi r * 2", "dA/dt = 8pi t"]);
    // Nothing gives `r` by the time, so its rate cannot be left out.
    assert_wrong_at(&["A = pi r^2", "dA/dt = 2pi r"], 1);
}

#[test]
fn a_curve_under_finished_work_is_the_next_exercise() {
    for page in [
        ["y = x^2 + 1", "dy/dx = 2x", "x = 2t", "y = 5t^2", "dy/dx = 5t"],
        ["y = x^2 + 1", "y' = 2x", "x = 2t", "y = 5t^2", "dy/dx = 5t"],
        ["A = pi r^2", "dA/dt = 2pi r dr/dt", "r = 2t", "dA/dt = 8pi t", "dA/dt = 8pi t"],
    ] {
        let got = states(&page);
        assert!(!got.iter().any(wrong), "{page:?}: {got:?}");
    }
    assert_wrong_at(&["y = x^2 + 1", "dy/dx = 3x", "x = 2t"], 1);
    let got = states(&["x = 2t", "y = t^2", "dy/dx = t", "dy/dx = 5x"]);
    assert!(!proved(&got[3]) && !wrong(&got[3]), "{got:?}");
    let got = states(&["y = u^3", "u = x^2+1", "dy/dx = 3u^2*2x", "V = pi r^3", "dV/dt = 3pi r^2 dr/dt", "dy/dx = 6x"]);
    assert!(proved(&got[2]) && proved(&got[4]) && !wrong(&got[5]), "{got:?}");
    // Numbers under the next relation are its own.
    let curve = ["x = t^2 + 3t", "y = t^3 + 1", "dy/dx = 3t^2/(2t+3)", "t = 1", "dy/dx = 3/5"];
    let next = ["z^2 = x^2 + y^2", "2z dz/dt = 2x dx/dt + 2y dy/dt", "x = 3", "y = 4", "dx/dt = 1", "dy/dt = 2", "z = 5", "dz/dt = 11/5"];
    assert_true(&[&curve[..], &next[..]].concat());
    // A letter given anew under finished work does not clash with the old one.
    let got = states(&["y = u^2", "u = x^2+3", "dy/dx = 2u*2x", "y = u^3", "u = x^2+1", "dy/dx = 3u^2*2x"]);
    assert!(proved(&got[2]) && !got.iter().any(wrong), "{got:?}");
    let got = states(&["A = pi r^2", "r = 2t", "dA/dt = 8pi t", "A = pi r^2", "r = 3t", "dA/dt = 18pi t"]);
    assert!(proved(&got[2]) && !got.iter().any(wrong), "{got:?}");
    for page in [["y = t^2", "x = 2t", "dy/dx = 2t/2", "y = ln(u)"], ["y = e^u", "u = 5x+1", "dy/dx = e^u*5", "y = ln(u)"]] {
        let got = states(&page);
        assert!(!wrong(&got[3]), "{got:?}");
    }
    let got = states(&["u = x^2+2", "y = u^4", "dy/dx = 4u^3*2x", "y = u^5", "u = 4x+5", "dy/dx = 5u^4*4", "dy/dx = 4x", "dy = 4x dx"]);
    assert!(!got.iter().any(wrong), "{got:?}");
    assert_wrong_at(&["A = pi r^2", "dA/dt = 2pi r dr/dt", "dA = 2pi r dt"], 2);
    let got = states(&["y = t^2", "x = 2t", "dy/dx = t", "y = x^4 + 3", "dy/dx = 4x^3", "y = u^3", "u = x^2+5", "dy/dx = 3u^2*2x", "dy/dx = 3(x^2+5)^2*2x"]);
    assert!(!got.iter().any(wrong), "{got:?}");
    let got = states(&["y = sin(u)", "u = 2x+1", "dy/dx = cos(u)*2", "V = x^3", "x = 2t", "dV/dt = 3x^2*2", "dy/dx = 4x"]);
    assert!(proved(&got[2]) && proved(&got[5]) && !wrong(&got[6]), "{got:?}");
    for work in [&["y = e^u", "u = 5x+1", "dy/dx = e^u*5"][..], &["A = pi r^2", "r = 4t", "dA/dt = 32pi t"]] {
        let got = states(&[work, &["dy/dx = 3y", "dy/y = 3dx", "ln(y) = 3x + C"]].concat());
        assert!(proved(&got[2]) && !wrong(&got[4]) && !wrong(&got[5]), "{got:?}");
    }
    let page = ["A = pi r^2", "r = 3t", "dA/dt = 18pi t", "A = pi r^2", "dA/dt = 2pi r dr/dt", "r = 8", "dr/dt = 4", "t = 2", "dA/dt = 64pi"];
    assert!(!states(&page).iter().any(wrong), "{:?}", states(&page));
    assert_wrong_at(&["A = pi r^2", "r = 3t", "dA/dt = 18pi t", "r = 6", "t = 3"], 4);
    let page = ["A = pi r^2", "r = 4t", "dA/dt = 32pi t", "A = pi r^2", "r = 2t", "A = pi(2t)^2", "A = 4pi t^2"];
    assert!(!states(&page).iter().any(wrong), "{:?}", states(&page));
    // The last rate still speaks of the relation it was found from.
    let rates = ["A = pi r^2", "dA/dt = 2pi r dr/dt", "r = 9", "dr/dt = 4"];
    assert_true(&[&rates[..], &["dA/dt = 72pi", "x^2 + y^2 = 16", "2x + 2y dy/dx = 0"]].concat());
    assert_wrong_at(&[&rates[..], &["dA/dt = 71pi", "x^2 + y^2 = 16", "2x + 2y dy/dx = 0"]].concat(), 4);
    // Before anything is differentiated `r = 2t` still belongs to `A`.
    assert_wrong_at(&["A = pi r^2", "r = 2t", "dA/dt = 4pi t"], 2);
}

#[test]
fn rates_given_for_the_next_exercise_are_its_own() {
    for page in [
        &["x=5t^2", "y=5t^3", "dy/dx=15t^2/(10t)", "t=2", "dy/dx=3", "P=2x+2y", "dx/dt=6", "dy/dt=6", "dP/dt=2dx/dt+2dy/dt", "dP/dt=24"][..],
        &["r=3t", "A=pi r^2", "A=9pi t^2", "dA/dt=18pi t", "t=2", "dA/dt=36pi", "V=4/3pi r^3", "dr/dt=5", "r=2", "dV/dt=4pi r^2 dr/dt", "dV/dt=80pi"],
    ] {
        let got = states(page);
        assert!(!got.iter().any(wrong) && proved(&got[page.len() - 1]), "{got:?}");
    }
    // Without a relation in between the number is still this curve's.
    assert_wrong_at(&["x=5t^2", "y=5t^3", "dy/dx=15t^2/(10t)", "t=2", "dy/dx=4"], 4);
}

#[test]
fn a_rate_by_x_is_not_the_rate_by_u() {
    let page = |last| ["y=u^4", "u=2x+1", "dy/du=4u^3", "du/dx=2", "dy/dx=8u^3", "x=2", "u=5", last];
    let got = states(&page("dy/dx=1000"));
    assert!(!got.iter().any(wrong), "{got:?}");
    assert!(!proved(&states(&page("dy/dx=500"))[7]));
}

#[test]
fn a_time_beside_the_numbers_changes_nothing() {
    let page = |last| ["A = pi r^2", "dA/dt = 2pi r dr/dt", "r = 8", "dr/dt = 5", "t = 2", last];
    assert_true(&page("dA/dt = 80pi"));
    assert_wrong_at(&page("dA/dt = 60pi"), 5);
}

#[test]
fn a_number_and_a_probability_have_no_rate_to_take() {
    for page in [&["f(x) = sqrt(x)", "x = 4", "dx = 0.1"][..], &["x = 4", "dx/dt = 3"], &["P(A and B) = 0.15", "P(A') = 0.7"]] {
        assert!(!states(page).iter().any(wrong), "{page:?}");
    }
}

#[test]
fn differentials() {
    assert_true(&["y = x^2", "dy = 2x dx"]);
    assert_true(&["x^2 + y^2 = 25", "2x dx + 2y dy = 0"]);
    assert_wrong_at(&["y = x^2", "dy = x dx"], 1);
    assert_wrong_at(&["y = x^2", "dy = 2x"], 1);
}

#[test]
fn logarithmic_differentiation_chain() {
    let got = states(&[
        "y = x^x",
        "ln(y) = x ln(x)",
        "y'/y = ln(x) + 1",
        "y' = x^x (ln(x) + 1)",
    ]);
    assert!(matches!(got[0], LineState::Premise), "{got:?}");
    // A letter raised to a letter is positive already, so logs lose nothing.
    assert!(matches!(got[1], LineState::Proven), "{got:?}");
    // `x^2` also has points left of zero, where `ln(x)` has none.
    let halves = states(&["y = x^2 e^x", "ln(y) = 2 ln(x) + x", "y'/y = 2/x + 1"]);
    assert!(matches!(halves[1], LineState::ImplicitDomainOnly { .. }), "{halves:?}");
    assert!(matches!(got[2], LineState::Proven), "{got:?}");
    assert!(matches!(got[3], LineState::Proven), "{got:?}");
    // Wrong signs in the log steps are red.
    assert_wrong_at(&["y = x^x", "ln(y) = x ln(x)", "y'/y = ln(x) - 1"], 2);
    assert_wrong_at(&["y = x^x", "ln(y) = x ln(x)", "y'/y = ln(x) + 1", "y' = x^x (ln(x) - 1)"], 3);
}

#[test]
fn implicit_near_misses_are_red() {
    // Sign, inverted fraction, dropped factor, dropped term.
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = x/y"], 2);
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -y/x"], 2);
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y = 0"], 1);
    assert_wrong_at(&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -x/(2y)"], 2);
    // Product rule half done on `xy = 1`.
    assert_wrong_at(&["x y = 1", "y + y' = 0"], 1);
    assert_wrong_at(&["x y = 1", "y + x y' = 0", "y' = 1/x^2"], 2);
    // Wrong sign on the first differentiated line.
    assert_wrong_at(&["x^2 + y^2 = 25", "2x - 2y dy/dx = 0"], 1);
}

#[test]
fn implicit_never_proves_from_a_wrong_line() {
    // The solved form of the wrong line follows from that wrong line, but
    // is carried red, never recovered green.
    let got = states(&["x^2 + y^2 = 25", "2x - 2y dy/dx = 0", "dy/dx = x/y"]);
    assert!(wrong(&got[1]), "{got:?}");
    assert!(matches!(got[2], LineState::Carried { .. }), "{got:?}");
    // A correct line written again after the wrong one recovers.
    let got = states(&["x^2 + y^2 = 25", "2x - 2y dy/dx = 0", "2x + 2y dy/dx = 0"]);
    assert!(wrong(&got[1]), "{got:?}");
    assert!(matches!(got[2], LineState::Recovered), "{got:?}");
}

#[test]
fn a_rate_with_no_relation_above_it_stays_grey() {
    for lines in [
        &["2x + 2y dy/dx = 0"][..],
        &["dy/dx = -x/y"][..],
        &["dy/dx = -x/y", "x^2 + y^2 = 25", "2x + 2y dy/dx = 0"][..],
    ] {
        let got = states(lines);
        assert!(matches!(got[0], LineState::Premise | LineState::Unsupported(_)), "{lines:?} -> {got:?}");
    }
}

#[test]
fn implicit_self_contained_line_between_is_transparent() {
    // A derivative exercise of its own neither supplies nor breaks the
    // implicit context around it.
    let got = states(&[
        "x^2 + y^2 = 25",
        "d/dx (x^2) = 2x",
        "2x + 2y dy/dx = 0",
    ]);
    assert!(matches!(got[1], LineState::Derivative { .. }), "{got:?}");
    assert!(proved(&got[2]), "{got:?}");
}

#[test]
fn implicit_lone_relation_keeps_its_existing_owner() {
    // With no later differentiated line, the relation keeps its existing
    // owner and verdict: nothing here is proved by this lane.
    let got = states(&["A = pi r^2"]);
    assert!(!proved(&got[0]) && !wrong(&got[0]), "{got:?}");
    let got = states(&["x^2 + y^2 = 25"]);
    assert!(!proved(&got[0]) && !wrong(&got[0]), "{got:?}");
}

#[test]
fn implicit_deps_list_the_lines_a_red_verdict_used() {
    let lines = ["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = x/y"];
    let (_, deps) = check_with_deps(&lines);
    let used = deps[2].clone().expect("a red verdict lists its deps");
    assert!(used.contains(&0), "{used:?}");
    assert!(used.contains(&1), "{used:?}");
    // A carried line lists the wrong root too.
    let lines = ["x^2 + y^2 = 25", "2x - 2y dy/dx = 0", "dy/dx = x/y"];
    let (_, deps) = check_with_deps(&lines);
    let used = deps[2].clone().expect("a carried verdict lists its deps");
    assert!(used.contains(&0) && used.contains(&1), "{used:?}");
    // A substituted value lists the lines it was judged against.
    let lines = ["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -4/3 at (3, 4)"];
    let (_, deps) = check_with_deps(&lines);
    let used = deps[2].clone().expect("a red verdict lists its deps");
    assert!(used.contains(&0) && used.contains(&1), "{used:?}");
}

#[test]
fn a_command_right_after_a_raw_derivative_ends_the_read() {
    for line in [r"\frac{dy}{dx}\cdot 2 = 4", r"2x + 2y dy/dx\text{ } = 0"] {
        assert!(matches!(states(&[line])[0], LineState::Unsupported(_)), "{line}");
    }
    assert_true(&["x^2 + y^2 = 25", r"2x + 2y\frac{dy}{dx} = 0"]);
}

#[test]
fn implicit_verdicts_do_not_depend_on_the_cache() {
    // Derivation verdicts here are fresh, never pair-cached: warming the
    // cache on the same pair in another box changes nothing.
    let lines = ["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -x/y"];
    let mut cache = CheckCache::new();
    let (first, _) = check_with_cache_and_deps(&lines, &mut cache);
    let (warm, _) = check_with_cache_and_deps(&["2x + 2y dy/dx = 0", "dy/dx = -x/y"], &mut cache);
    let _ = warm;
    let (second, _) = check_with_cache_and_deps(&lines, &mut cache);
    assert_eq!(first.lines, second.lines);
    assert_eq!(first.lines, check(&lines).lines);
}

#[test]
fn implicit_typed_boxes_take_the_same_lane() {
    let got = smartnotes::words::checks("x^2 + y^2 = 25\n2x + 2y dy/dx = 0\ndy/dx = -x/y");
    assert_eq!(got.len(), 3, "{got:?}");
    assert_eq!(got[0], Some(LineState::Premise));
    assert_eq!(got[1], Some(LineState::Proven));
    assert_eq!(got[2], Some(LineState::Proven));

    let got = smartnotes::words::checks(
        "V = (4/3) pi r^3\ndV/dt = 4 pi r^2 dr/dt\nr = 3\ndr/dt = 2\ndV/dt = 72 pi",
    );
    assert_eq!(got.len(), 5, "{got:?}");
    assert_eq!(got[4], Some(LineState::Proven));
}

#[test]
fn implicit_hostile_lines_stay_grey_without_hanging() {
    // Deep nesting and huge exponents refuse at the parser's own bounds.
    let deep = format!("{}x^2{}", "(".repeat(400), ")".repeat(400));
    let got = states(&["x^2 + y^2 = 25", deep.as_str(), "2x + 2y dy/dx = 0"]);
    assert!(!wrong(&got[1]), "{got:?}");
    let got = states(&["x^2 + y^2 = 25", "dy/dx = x^999999999999"]);
    assert!(!proved(&got[1]) && !wrong(&got[1]), "{got:?}");
    let got = states(&["y = x^x", "ln(y) = x ln(x)", "y'/y = ln(x) + 1", "y' = x^(10^10) (ln(x) + 1)"]);
    assert!(!proved(&got[3]), "{got:?}");
}

/// A relation that factors is zero along more than one curve, and dividing
/// by it in the wrong letter would prove anything.
#[test]
fn a_relation_with_a_common_factor_proves_only_what_follows() {
    let got = states(&["x*y^2 = 4x", "y^2 + 2x y y' = 4"]);
    assert!(proved(&got[1]), "{got:?}");
    let got = states(&["x*y^2 = 4x", "y^2 + 2x y y' = 7"]);
    assert!(wrong(&got[1]), "{got:?}");
    let got = states(&["(x+1)y^2 = 4(x+1)", "y^2 + 2(x+1) y y' = 7"]);
    assert!(wrong(&got[1]), "{got:?}");
    let got = states(&["x^2 y + 3y = 0", "2x y + (x^2 + 3) y' = 2"]);
    assert!(wrong(&got[1]), "{got:?}");
    // Take the axis away and only upright lines are left. On the axis itself
    // the slip `2y` for `-2y` would hold too.
    for (relation, right, slip) in [
        ("4y = -2x y", "4y' = -2y - 2x y'", "4y' = -2y - 2x y' + 1"),
        ("4y = -2x y", "4y' + 2x y' = -2y", "4y' = 2y - 2x y'"),
        ("y sin(x) = x y", "y' sin(x) + y cos(x) = y + x y'", "y' sin(x) + y cos(x) = y + x y' + 1"),
        ("x sin(y) = 3sin(y)", "sin(y) + x cos(y) y' = 3cos(y) y'", "sin(y) + x cos(y) y' = 3cos(y) y' + 1"),
    ] {
        let got = states(&[relation, right]);
        assert!(proved(&got[1]), "{got:?}");
        let got = states(&[relation, slip]);
        assert!(!proved(&got[1]), "{got:?}");
    }
    // Leaving out only the axis `y = 0` is what everyone does.
    let got = states(&["y^3 = x y", "2y y' = 1"]);
    assert!(proved(&got[1]), "{got:?}");
}
