//! Reach of the exact lanes on ordinary Calculus 1 lines: each family
//! proved green where the argument is exact, its near-miss twins
//! never green, and awkward forms (domain edges, a missing `+ C`,
//! other letters, hostile lengths) grey rather than wrong. Every
//! verdict here comes from an exact identity or a checked theorem
//! hypothesis, never from a sampled value.

use smartnotes::check::{check, LineState};
use smartnotes::math::StepError;

fn state(line: &str) -> Option<LineState> {
    check(&[line]).lines.into_iter().next()
}

fn states(lines: &[&str]) -> Vec<LineState> {
    check(lines).lines
}

fn is_green(line: &str) -> bool {
    matches!(
        state(line),
        Some(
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
    )
}

fn is_wrong(line: &str) -> bool {
    matches!(state(line), Some(LineState::Wrong { .. }))
}

fn is_grey(line: &str) -> bool {
    matches!(state(line), Some(LineState::Unsupported(_)))
}

fn green_state(state: &LineState) -> bool {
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

#[test]
fn trig_log_and_chain_derivatives_are_green() {
    for line in [
        "d/dx ln(cos(x)) = -tan(x)",
        "d/dx ln(sin(x)) = cot(x)",
        "d/dx ln(tan(x)) = 1/(sin(x)cos(x))",
        "d/dx ln(sin(x^2)) = 2x cot(x^2)",
        "d/dx e^(sin(x)) = cos(x)e^(sin(x))",
        "d/dx e^(cos(x)) = -sin(x)e^(cos(x))",
        "d/dx sin(x+1) = cos(x+1)",
        "d/dx cos(x/2) = -sin(x/2)/2",
        "d/dx sin(3x-2) = 3cos(3x-2)",
        "d/dx (e^x sin(x)) = e^x(sin(x)+cos(x))",
        "d/dx (x^2 sin(x)) = 2x sin(x) + x^2 cos(x)",
    ] {
        assert!(is_green(line), "true derivative must be green: {line}");
    }
}

#[test]
fn derivative_twins_are_never_green() {
    for line in [
        "d/dx ln(cos(x)) = tan(x)",
        "d/dx e^(sin(x)) = -cos(x)e^(sin(x))",
        "d/dx sin(3x-2) = cos(3x-2)",
        "d/dx (e^x sin(x)) = e^x(sin(x)-cos(x))",
        "d/dx cos(x/2) = -sin(x/2)",
    ] {
        assert!(is_wrong(line), "sign or factor twin must be red: {line}");
    }
    // No exact witness is claimed for this one; it must simply
    // never pass as proved.
    assert!(!is_green("d/dx |x| = 1"), "constant twin of |x| derivative");
}

#[test]
fn absolute_derivative_away_from_zero_is_green() {
    assert!(is_green("d/dx |x| = x/|x|"), "x/|x| away from 0");
    assert!(is_green("d/dx (x|x|) = 2|x|"), "product with |x|");
    assert!(is_green("d/dx (x|x|/2) = |x|"), "antiderivative of |x|");
}

#[test]
fn chain_integrals_by_differentiation_are_green() {
    for line in [
        "int 2x/(x^2+1) dx = ln(x^2+1) + C",
        "int 2x/(x^2+1) dx = ln(x^2+1)",
        "int x cos(x^2) dx = sin(x^2)/2 + C",
        "int x e^(x^2) dx = e^(x^2)/2 + C",
        "int sin(2x+1) dx = -cos(2x+1)/2 + C",
        "int 1/x dx = ln|x| + C",
        "int sec(x)^2 dx = tan(x) + C",
        "int |x| dx = x|x|/2 + C",
    ] {
        assert!(is_green(line), "true integral must be green: {line}");
    }
}

#[test]
fn log_multiple_antiderivatives_need_their_domain() {
    // Without `+ C` the claim is read on the domain the written
    // form itself states, so a positive multiple inside the
    // logarithm is exact there.
    assert!(is_green("int 1/x dx = ln(3x)"), "ln(3x) on its domain");
    assert!(
        is_green("int 1/(2x+3) dx = (1/2)ln(2x+3)"),
        "half log of 2x+3 on its domain"
    );
    // With `+ C` the family claim must hold wherever the integrand
    // does; ln(3x) is undefined on the negative half, so the
    // family is refused rather than judged.
    assert!(is_grey("int 1/x dx = ln(3x) + C"), "family gap at negatives");
    assert!(
        is_grey("int 1/(2x+3) dx = (1/2)ln(2x+3) + C"),
        "family gap left of -3/2"
    );
}

#[test]
fn wrong_antiderivatives_are_red() {
    assert!(is_wrong("int 1/x dx = -1/x^2"), "power rule twin of 1/x");
    assert!(
        is_wrong("by parts int sin(x^2) dx = sin(x^2)*x - int x dx"),
        "the remaining integral is not int x dx"
    );
    assert!(is_wrong("int cos(x^2) dx = sin(x^2)"), "chain factor missing");
    assert!(
        !is_green("int 2x/(x^2+1) dx = -ln(x^2+1) + C"),
        "sign twin of the log chain"
    );
}

#[test]
fn definite_integrals_are_green_and_twins_red() {
    for line in [
        "int_0^(pi/4) sec(x)^2 dx = 1",
        "int_0^4 sqrt(x) dx = 16/3",
        "int_(-1)^2 |x| dx = 5/2",
    ] {
        assert!(is_green(line), "true definite integral: {line}");
    }
    assert!(
        !is_green("int_0^(pi/4) sec(x)^2 dx = 2"),
        "wrong value at pi/4"
    );
    assert!(
        !is_green("int_0^4 sqrt(x) dx = 8/3"),
        "halved value of the root integral"
    );
    assert!(
        !is_green("int_(-1)^2 |x| dx = 3/2"),
        "one-sided value of |x|"
    );
    // A pole inside the interval is never integrated across.
    assert!(
        !is_green("int_0^(pi/2) sec(x)^2 dx = 1"),
        "pole at the endpoint pi/2"
    );
}

#[test]
fn fundamental_theorem_derivatives_are_green() {
    for line in [
        "d/dx (int_1^x 1/t dt) = 1/x",
        "d/dx (int_0^x e^(t^2) dt) = e^(x^2)",
        "d/dx (int_0^(x^2) e^(t^2) dt) = 2x e^(x^4)",
        "d/dx (int_x^1 1/t dt) = -1/x",
        "d/dx (int_0^x sin(t) dt) = sin(x)",
    ] {
        assert!(is_green(line), "fundamental theorem line: {line}");
    }
    assert!(
        !is_green("d/dx (int_1^x 1/t dt) = -1/x"),
        "sign twin of the swapped-limits form"
    );
    assert!(
        !is_green("d/dx (int_0^(x^2) e^(t^2) dt) = e^(x^4)"),
        "chain factor of the upper limit missing"
    );
}

#[test]
fn exponential_and_root_limits_are_green() {
    for line in [
        "lim_{x->0} (1+x)^(1/x) = e",
        "lim_{n->inf} (1+1/n)^n = e",
        "lim_{x->inf} (1+1/x)^x = e",
        "lim_{x->inf} (1+3/x)^x = e^3",
        "lim_{x->inf} x^(1/x) = 1",
        "lim_{x->inf} 2^x/3^x = 0",
        "lim_{x->0+} x^x = 1",
        "lim_{x->inf} (sqrt(x^2+x)-x) = 1/2",
        "lim_{x->0} |x|/x = DNE",
        "lim_{x->0+} |x|/x = 1",
        "lim_{t->1} t = 1",
    ] {
        assert!(is_green(line), "true limit must be green: {line}");
    }
}

#[test]
fn limit_twins_are_never_green() {
    assert!(
        is_wrong("lim_{x->0+} x^(1/x) = 1"),
        "x^(1/x) tends to 0 at 0+, not 1"
    );
    assert!(
        is_wrong("lim_{x->inf} 2^x/3^x = inf"),
        "combined base below 1 tends to 0"
    );
    assert!(
        is_wrong("lim_{x->0} (1+x)^(1/x) = e^2"),
        "wrong power of e"
    );
    assert!(
        !is_green("lim_{x->inf} (sqrt(x^2+x)-x) = 1"),
        "conjugate value off by the denominator growth"
    );
}

#[test]
fn difference_quotients_are_green() {
    for line in [
        "lim_{h->0} (sin(x+h)-sin(x))/h = cos(x)",
        "lim_{h->0} (cos(x+h)-cos(x))/h = -sin(x)",
        "lim_{h->0} (e^(x+h)-e^x)/h = e^x",
        "lim_{h->0} (sqrt(x+h)-sqrt(x))/h = 1/(2sqrt(x))",
    ] {
        assert!(is_green(line), "difference quotient: {line}");
    }
    assert!(
        !is_green("lim_{h->0} (sin(x+h)-sin(x))/h = -cos(x)"),
        "sign twin of the sine quotient"
    );
}

#[test]
fn constant_point_limits_are_judged_by_the_value() {
    assert!(is_green("lim_{x->pi/2} cos(x) = 0"), "cos at pi/2");
    assert!(is_green("lim_{x->e} ln(x) = 1"), "ln at e");
    assert!(
        !is_green("lim_{x->pi/2} cos(x) = 1"),
        "wrong value at pi/2"
    );
    assert!(
        !is_green("lim_{x->pi} x = 0"),
        "the identity limit at pi is pi, not 0"
    );
    // Tangent is undefined at pi/2, so no value is claimed there.
    assert!(is_grey("lim_{x->pi/2} tan(x) = 0"), "undefined at pi/2");
}

#[test]
fn lost_solution_is_never_green() {
    let lines = states(&["(x-1)^2 = 9", "x-1 = 3"]);
    assert!(
        !green_state(&lines[1]),
        "dropping x-1 = -3 must not be green"
    );
    let full = states(&["(x-1)^2 = 9", "x-1 = 3 or x-1 = -3"]);
    assert!(green_state(&full[1]), "both roots stated");
    let cube = states(&["x^3 = 8", "x = 2"]);
    assert!(green_state(&cube[1]), "the real cube root");
    let cube_twin = states(&["x^3 = 8", "x = -2"]);
    assert!(
        matches!(cube_twin[1], LineState::Wrong { .. }),
        "negative cube root twin"
    );
}

#[test]
fn velocity_and_other_letter_lines_stay_grey() {
    // The page does not fix what `v` means, and the parser reads
    // one variable: both lines stay grey rather than judged.
    let lines = states(&["h = 40t - 5t^2", "v = 40 - 10t"]);
    assert!(!green_state(&lines[1]), "v meaning not fixed by the page");
    let radius = states(&["r^3 = 500/pi", "r = (500/pi)^(1/3)"]);
    assert!(
        !green_state(&radius[1]),
        "r is outside the one-variable parser"
    );
}

#[test]
fn second_derivatives_explicit_green_implicit_grey() {
    let lines = states(&["f(x) = x^3", "f''(x) = 6x"]);
    assert!(green_state(&lines[1]), "explicit second derivative");
    // The multivariate implicit lane reads first rates only; a
    // second implicit derivative stays grey, never guessed.
    let circle = states(&["x^2 + y^2 = 25", "d2y/dx2 = -25/y^3"]);
    assert!(
        matches!(circle[1], LineState::Unsupported(_)),
        "second implicit derivative is beyond the lane"
    );
}

#[test]
fn hostile_lengths_do_not_panic_or_pass() {
    // Far past the parser node cap: refused, never judged.
    let long_sum = format!("d/dx {} = 1", "x+".repeat(400) + "x");
    assert!(!is_green(&long_sum), "overlong derivative line");
    let nested = format!("d/dx {}sin(x){} = cos(x)", "(".repeat(200), ")".repeat(200));
    assert!(!is_green(&nested), "overdeep nesting");
    let long_limit = format!("lim_{{x->0}} {} = 0", "x+".repeat(400) + "x");
    assert!(!is_green(&long_limit), "overlong limit body");
}

/// Lines a random search found the checker wrong about, and their like.
#[test]
fn a_minus_sign_is_never_lost() {
    for line in [
        "d/dx ((2x+1)^(3/2)) = -3 sqrt(2x+1)",
        "d/dx (x^(3/2)) = -(3/2) sqrt(x)",
        "int -3 sqrt(2x+1) dx = (2x+1)^(3/2) + C",
        "int -3 sqrt(x) dx = 2x^(3/2) + C",
        "d/dx (1/sqrt(x)) = 1/(2x^(3/2))",
    ] {
        assert!(is_wrong(line), "{line}");
    }
}

#[test]
fn a_true_derivative_is_green_however_it_is_written() {
    for line in [
        // Like terms in any order, and fractions in any form.
        "d/dx (x^2 e^(x^2)) = 2x(x^2+1)e^(x^2)",
        "d/dx ((3x-2)e^(x^2+1)) = (6x^2-4x+3)e^(x^2+1)",
        "d/dx (e^(-2x-1) cos(x/2)) = -e^(-1)e^(-2x)sin(x/2)/2 - 2e^(-1)e^(-2x)cos(x/2)",
        "d/dx (cos(x/2)) = -(1/2)sin((1/2)x)",
        "d/dx (-e^(x^2)/x) = -2e^(x^2) + e^(x^2)/x^2",
        // A sum underneath.
        "d/dx (x/(e^x+1)) = (e^x+1-x e^x)/(e^x+1)^2",
        "d/dx (sin(x)/(1+cos(x))) = 1/(1+cos(x))",
        "d/dx (2/(x ln(x))) = -2/(x^2 ln(x)) - 2/(x^2 ln(x)^2)",
        // Secant and tangent either way.
        "d/dx (tan(x+1)) = tan(x+1)^2 + 1",
        "d/dx (tan(x)^2) = 2tan(x) + 2tan(x)^3",
        "d/dx (cos(1-x)) = sin(1-x)",
        // Roots of every kind, beside other functions.
        "d/dx (x^(3/2) + e^x) = (3/2)sqrt(x) + e^x",
        "d/dx (x^(1/3)) = 1/(3x^(2/3))",
        "d/dx (x^(1/3) + sin(x)) = (1/3)x^(-2/3) + cos(x)",
        "d/dx ((1-x)^(1/3) ln(x^3)) = -ln(x^3)/(3(1-x)^(2/3)) + 3(1-x)^(1/3)/x",
        "d/dx (sqrt(8) e^x) = 2sqrt(2)e^x",
        "d/dx (abs(x)) = abs(x)/x",
        "d/dx (|x|^3) = 3x|x|",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
}

#[test]
fn a_false_derivative_is_red_only_where_that_is_certain() {
    for line in [
        "d/dx (sin(x)/(1+cos(x))) = -1/(1+cos(x))",
        "d/dx (x^(1/3) + sin(x)) = (1/3)x^(-1/3) + cos(x)",
        "d/dx (tan(x)) = sec(x)",
        "d/dx (sin(cos(x))) = cos(cos(x)) sin(x)",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
    // True, but by an identity the checker does not use.
    assert!(is_grey("d/dx (sin(x+1)) = cos(x)cos(1) - sin(x)sin(1)"));
}

#[test]
fn a_wrong_derivative_is_explained_in_maths_not_in_code() {
    let Some(LineState::Wrong { counterexample }) = state("d/dx (e^(sin(x))) = e^(sin(x))") else {
        panic!("not red");
    };
    let said = format!("{counterexample:?}");
    assert!(said.contains("cos(x)"), "{said}");
    assert!(!said.contains("C1;"), "{said}");
}

#[test]
fn a_definite_integral_is_worked_out_exactly() {
    for line in [
        "int_0^(pi/2) x cos(x) dx = pi/2 - 1",
        "int_0^1 x e^x dx = 1",
        "int_1^e ln(x) dx = 1",
        "int_1^e x^2 ln(x) dx = (2e^3+1)/9",
        "int_0^pi sin(x)^2 dx = pi/2",
        "int_0^(pi/2) sin(x)^3 dx = 2/3",
        "int_0^1 1/(1+x^2) dx = pi/4",
        "int_0^1 x/(x^2+1) dx = ln(2)/2",
        "int_0^3 |x-1| dx = 5/2",
        "int_0^1 x(x^2+1)^20 dx = (2^21-1)/42",
        "int_0^(pi/4) sec(x)tan(x) dx = sqrt(2) - 1",
        // Any letter, and the ways a book or a keyboard writes the bounds.
        "int_0^2 t^2 dt = 8/3",
        r"\int_{0}^{1} x^2 dx = 1/3",
        "int_1^0 x^2 dx = -1/3",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    for line in [
        "int_0^(pi/2) x cos(x) dx = pi/2",
        "int_0^1 x e^x dx = e",
        "int_0^pi sin(x)^2 dx = pi",
        "int_0^3 |x-1| dx = 3/2",
        r"\int_{0}^{1} x^2 dx = 1/2",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
}

#[test]
fn areas_and_averages_are_worked_out_too() {
    let area = state("area under sin(x) from 0 to pi = 2");
    assert!(matches!(area, Some(LineState::Area)), "{area:?}");
    for line in [
        "average value of x^2 on [0,3] = 3",
        "average value of sin(x) from 0 to pi = 2/pi",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    for line in [
        "average value of x^2 on [0,3] = 9",
        "average value of sin(x) from 0 to pi = 1/2",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
}

#[test]
fn a_rounded_value_is_not_called_wrong() {
    // Close enough to be the same answer rounded, and not exact either.
    assert!(is_grey("int_0^1 x e^(x^2) dx = 0.859"));
    assert!(is_wrong("int_0^1 x e^(x^2) dx = 0.95"));
}

#[test]
fn an_integral_across_a_pole_has_no_value() {
    for line in ["int_(-1)^1 1/x^2 dx = -2", "int_0^2 1/(x-1)^2 dx = -2"] {
        let Some(LineState::Wrong { counterexample }) = state(line) else {
            panic!("{line}: {:?}", state(line));
        };
        let why = format!("{counterexample:?}");
        assert!(why.contains("Unbounded") || why.contains("Diverges"), "{line}: {why}");
    }
    // The antiderivative jumps; using it blindly would give zero.
    assert!(!is_green("int_0^pi sec(x)^2 dx = 0"));
}

#[test]
fn a_power_stops_at_the_bracket_after_it() {
    for line in [
        "d/dx (x^2(x+1)) = 3x^2 + 2x",
        "d/dx (x^2sin(x)) = 2x sin(x) + x^2cos(x)",
        "d/dx ((2x+1)^100) = 200(2x+1)^99",
        "d/dx (x^20) = 20x^19",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    assert!(is_wrong("d/dx ((2x+1)^100) = 100(2x+1)^99"));
}

#[test]
fn fundamental_theorem_with_braced_and_symbolic_bounds() {
    for line in [
        r"d/dx \int_{0}^{x} t^2 dt = x^2",
        r"d/dx (\int_{0}^{x^2} e^(t^2) dt) = 2x e^(x^4)",
        "int_0^x t^2 dt = x^3/3",
        "int_0^x e^t dt = e^x-1",
        "int_x^(2x) t dt = 3x^2/2",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    for line in [
        r"d/dx \int_{0}^{x} t^2 dt = x^3",
        "int_0^x t^2 dt = x^3",
        "int_0^x t^2 dt = x^3/3 + 1",
        "int_0^x e^t dt = e^x",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
    // A pole at the lower bound is not judged by the symbolic lane.
    assert!(!is_green("int_0^x 1/t dt = ln(x)"));
}

#[test]
fn a_disc_integral_with_a_wrong_value_is_red() {
    assert!(is_green("int_0^3 sqrt(9-x^2) dx = 9pi/4"));
    assert!(is_green("int_(-3)^3 sqrt(9-x^2) dx = 9pi/2"));
    assert!(is_wrong("int_0^3 sqrt(9-x^2) dx = 9pi/2"));
    assert!(is_wrong("int_0^3 sqrt(9-x^2) dx = 9pi/4 + 1"));
    assert!(is_wrong("int_(-3)^3 sqrt(9-x^2) dx = 9pi/4"));
}

#[test]
fn convergent_integrals_with_an_infinite_end_are_exact() {
    for line in [
        "int_0^4 1/sqrt(x) dx = 4",
        "int_0^1 ln(x) dx = -1",
        "int_1^4 1/sqrt(x) dx = 2",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    for line in [
        "int_0^4 1/sqrt(x) dx = 2",
        "int_0^1 ln(x) dx = 1",
        "int_0^1 ln(x) dx = -2",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
    // A pole inside the interval, or a divergent end, is never green.
    assert!(!is_green("int_0^1 1/x dx = 5"));
    assert!(is_wrong("int_0^1 1/x dx = 5"));
    assert!(!is_green("int_(-1)^1 1/sqrt(x) dx = 4"));
}

#[test]
fn a_function_call_can_be_an_exponent_without_brackets() {
    for line in [
        "d/dx 2^sin(x) = 2^sin(x) ln(2) cos(x)",
        "d/dx e^sin(x) = e^sin(x) cos(x)",
        "d/dx 3^sqrt(x) = 3^sqrt(x) ln(3)/(2 sqrt(x))",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    assert!(is_wrong("d/dx 2^sin(x) = 2^sin(x) cos(x)"));
    assert!(is_wrong("d/dx e^sin(x) = e^sin(x) sin(x)"));
    assert!(is_wrong("d/dx 3^sqrt(x) = 3^sqrt(x)/(2 sqrt(x))"));
}

#[test]
fn second_derivative_operator_forms_are_read() {
    for line in [
        "d^2/dx^2 (x^4) = 12x^2",
        "(d^2)/(dx^2) (x^4) = 12x^2",
        "d^2/dx^2 sin(x) = -sin(x)",
        "d^2 sin(x)/dx^2 = -sin(x)",
        "d^2/dx^2 e^x = e^x",
        "d^2/dx^2 ln(x) = -1/x^2",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    for line in [
        "d^2/dx^2 (x^4) = 12x",
        "d^2/dx^2 (x^4) = 4x^3",
        "d^2/dx^2 sin(x) = sin(x)",
        "d^2/dx^2 e^x = 2e^x",
        "d^2/dx^2 ln(x) = 1/x^2",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
    // With a named function on the page, the prime and `d^2y/dx^2`
    // spellings judge the same way.
    let page = ["y = x^4", "y'' = 12x^2"];
    assert!(matches!(states(&page)[1], LineState::Derivative { .. }));
    let page = ["y = x^4", "d^2y/dx^2 = 12x"];
    assert!(matches!(states(&page)[1], LineState::Wrong { .. }));
    let page = ["f(x) = x^4", "f''(x) = 12x^2"];
    assert!(matches!(states(&page)[1], LineState::Derivative { .. }));
}

#[test]
fn partial_fraction_steps_are_judged_as_steps() {
    let page = ["1/(x^2-1)", "= (1/2)/(x-1) - (1/2)/(x+1)"];
    assert!(matches!(states(&page)[1], LineState::Proven));
    // The second sign flipped: the step does not hold.
    let page = ["1/(x^2-1)", "= (1/2)/(x-1) + (1/2)/(x+1)"];
    assert!(matches!(states(&page)[1], LineState::Wrong { .. }));
    // A repeated root, split and recombined.
    let page = ["1/x^2 + 1/x", "= (x+1)/x^2"];
    assert!(matches!(states(&page)[1], LineState::Proven));
    let page = ["1/x^2 + 1/x", "= (x+2)/x^2"];
    assert!(matches!(states(&page)[1], LineState::Wrong { .. }));
}

#[test]
fn exact_constant_claims_compare_canonical_values() {
    for line in [
        "2^(4/3) = 2*2^(1/3)",
        "sqrt(2)sqrt(3) = sqrt(6)",
        "e^(ln(3)) = 3",
        "e^(ln(8)) = 8",
        "ln(8)/ln(2) = 3",
        "pi/2 - pi/3 = pi/6",
        "ln(2) + ln(3) = ln(6)",
        "2^(1/2) = sqrt(2)",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    for line in [
        "2^(4/3) = 2^(5/3)",
        "sqrt(2)sqrt(3) = sqrt(5)",
        "e^(ln(3)) = 4",
        "ln(8)/ln(2) = 2",
        "pi/2 - pi/3 = pi/5",
        "ln(2) + ln(3) = ln(5)",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
    // A value past exact bounds stays grey in neither direction:
    // `e` against a decimal proved by bounds is decided, but an
    // ordering (`pi > 3`) needs a bound this slice does not prove.
    assert!(is_grey("pi > 3"));
    assert!(is_wrong("e = 2.718"));
}

#[test]
fn concavity_claims_refuse_near_misses() {
    for line in [
        "x^3 is concave up on (0, inf)",
        "x^3 is concave up on [0, inf)",
        "x^3 is concave up when x > 0",
        "x^3 is concave down on x < 0",
        "x^4 is concave up on (-inf, inf)",
        "1/x is concave up on (0, inf)",
        "x^3-3x is concave down on (-inf, 0)",
    ] {
        assert!(is_green(line), "true concavity must be green: {line}: {:?}", state(line));
    }
    for line in [
        // Dropped sign, swapped ends, a partial region, a hole inside
        // the claimed interval: each is proved false at an exact point.
        "x^3 is concave up on (-inf, 0)",
        "x^3 is concave down on (0, inf)",
        "x^3 is concave up on (1, inf)",
        "1/x is concave up on (-inf, inf)",
        "x^3+(x^2-1)/(x-1) is concave up on [0, 2]",
        "x is concave down on (-inf, 0)",
    ] {
        assert!(!is_green(line), "false concavity must not be green: {line}");
    }
    for line in [
        "x^3 is concave up on (-inf, 0)",
        "x^3 is concave down on (0, inf)",
        "1/x is concave up on (-inf, inf)",
    ] {
        assert!(is_wrong(line), "provably false concavity must be red: {line}: {:?}", state(line));
    }
    // True, but not the whole answer: neither right nor wrong.
    assert!(is_grey("x^3 is concave up on (1, inf)"));
    // A linear function has no strict concavity either way; the lane
    // refuses rather than naming a sign. An undefined name is grey too.
    assert!(is_grey("x is concave up on (0, inf)"), "{:?}", state("x is concave up on (0, inf)"));
    assert!(!is_green("f is concave up on (0, inf)"));
    assert!(!is_green("sin(x) is concave up on (0, pi)"));
}

#[test]
fn inflection_claims_refuse_near_misses() {
    for line in [
        "x^3+3x has an inflection point at x = 0",
        "x^4/2-3x^2 has inflection points at x = 1, x = -1",
        "x^3-6x^2+12x has an inflection point at x = 2",
    ] {
        assert!(is_green(line), "true inflection must be green: {line}: {:?}", state(line));
    }
    for line in [
        // Second derivative zero without a sign change, a wrong point,
        // an extra point: all proved, never green.
        "x^4 has an inflection point at x = 0",
        "x^3 has an inflection point at x = 1",
        "x^3-6x^2+12x has an inflection point at x = 2, x = 0",
    ] {
        assert!(is_wrong(line), "false inflection must be red: {line}: {:?}", state(line));
    }
    assert!(is_grey("x^4/2-3x^2 has an inflection point at x = 1"));
    // At a point where the function itself is undefined the lane stays
    // grey rather than blame a sign it cannot state.
    assert!(!is_green("1/x has an inflection point at x = 0"));
}

#[test]
fn critical_point_claims_refuse_near_misses() {
    for line in [
        "x^4 has critical points at x = 0",
        "x^3 has critical points at x = 0",
        "x^3-3x has critical points at x = -1, x = 1",
        "x^4-2x^2 has critical points at x = 0, x = 1, x = -1",
    ] {
        assert!(is_green(line), "true critical set must be green: {line}: {:?}", state(line));
    }
    for line in [
        // A hole named as critical, a non-root, an extra point: red.
        "x^2/(x-1) has critical points at x = 1",
        "x^2-1 has critical points at x = 1",
        "x^4 has critical points at x = 0, x = 1",
        "1/x has critical points at x = 0",
        "(x^2-1)/(x-1) has critical points at x = 1",
    ] {
        assert!(is_wrong(line), "false critical point must be red: {line}: {:?}", state(line));
    }
    // Irrational critical points cannot be listed exactly here: grey.
    assert!(!is_green("x^3-2x has critical points at x = 1"));
}

#[test]
fn interval_notation_in_monotonic_claims() {
    for line in [
        "x^3-3x is increasing on (-inf, -1) or (1, inf)",
        "x^2-4x+3 decreases on (-inf, 2]",
        "1/x decreases on (-inf, 0) or (0, inf)",
    ] {
        assert!(is_green(line), "true interval claim must be green: {line}: {:?}", state(line));
    }
    for line in [
        "1/x decreases on (-inf, inf)",
        "x^2-4x+3 decreases on (-inf, 3]",
    ] {
        assert!(is_wrong(line), "false interval claim must be red: {line}: {:?}", state(line));
    }
    assert!(is_grey("x^3-3x is increasing on (-inf, -1)"));
}

#[test]
fn improper_exponential_integrals_are_exact() {
    for line in [
        "int_0^inf e^(-x) dx = 1",
        "int_0^inf e^(-2x) dx = 1/2",
        "int_0^inf 2e^(-x) dx = 2",
        "int_-inf^0 e^x dx = 1",
        "int_inf^0 e^(-x) dx = -1",
        "int_0^inf e^x dx diverges",
    ] {
        assert!(is_green(line), "true improper claim must be green: {line}: {:?}", state(line));
    }
    for line in [
        // Sign dropped, factor dropped, a divergent integral given a
        // finite value, reversed reading: all proved.
        "int_0^inf e^(-x) dx = -1",
        "int_0^inf e^(-2x) dx = 2",
        "int_0^inf e^x dx = 5",
        "int_-inf^0 e^x dx = 2",
        "int_0^inf e^x dx converges",
    ] {
        assert!(is_wrong(line), "false improper claim must be red: {line}: {:?}", state(line));
    }
    // Two infinite ends, an oscillatory primitive and a conditional
    // value past the rational lane stay grey, never green.
    assert!(!is_green("int_-inf^inf e^(-x^2) dx = 1"));
    assert!(!is_green("int_0^inf sin(x)/x dx = 3.14159"));
    assert!(!is_green("int_1^inf sin(x)/x dx = 5"));
}

#[test]
fn mean_value_solve_lines_refuse_endpoints() {
    let page = states(&[
        "f(x) = x^3",
        "f'(c) = (f(2)-f(-1))/(2-(-1))",
        "c = 1, c = -1",
    ]);
    assert!(
        matches!(page[2], LineState::Wrong { .. }),
        "an endpoint among the values must be red: {:?}",
        page[2]
    );
    // A root of the derivative equation outside the interval is not a
    // mean value point, however neat the number.
    let page = states(&[
        "f(x) = x^3",
        "f'(c) = (f(2)-f(-1))/(2-(-1))",
        "c = 3",
    ]);
    assert!(matches!(page[2], LineState::Wrong { .. }), "{:?}", page[2]);
    // A square root is solved the same way, and a wrong point is still red.
    for (answer, right) in [("c = 9/4", true), ("c = 4/9", false)] {
        let page = states(&["f(x) = sqrt(x)", "f'(c) = (f(4)-f(1))/(4-1)", answer]);
        assert_eq!(green_state(&page[2]), right, "{answer}: {:?}", page[2]);
        assert_eq!(matches!(page[2], LineState::Wrong { .. }), !right, "{answer}: {:?}", page[2]);
    }
}

#[test]
fn a_true_derivative_with_an_extra_hole_is_yellow() {
    let yellow = |page: &[&str]| matches!(states(page).last(), Some(LineState::TrigDomainOnly { .. }));
    for page in [
        &["d/dx (x^2) = 2x^2/x"][..],
        &["d/dx (sin(x)^2) = 2tan(x)cos(x)^2"],
        &["d/dx (ln(x)) = ln(x)/(x ln(x))"],
        &["f(x) = x^2", "f'(x) = 2x^2/x"],
        &["f(x) = x^3", "f'(x) = 3x^2", "f''(x) = 6x^2/x"],
    ] {
        assert!(yellow(page), "{page:?}: {:?}", states(page));
    }
    // A hole does not excuse a wrong rule.
    for page in [
        &["d/dx (x^2) = 3x^2/x"][..],
        &["d/dx (ln(x)) = 1/(x ln(x))"],
        &["d/dx (asin(x)) = 1/sqrt(x^2-1)"],
        &["f(x) = x^2", "f'(x) = x^2/x"],
    ] {
        assert!(matches!(states(page).last(), Some(LineState::Wrong { .. })), "{page:?}: {:?}", states(page));
    }
}

#[test]
fn a_rounded_value_is_proven_after_approx_and_never_red_after_equals() {
    let last = |page: &[&str]| states(page).pop();
    let newton = ["f(x) = x^2-2", "x_0 = 1", "x_1 = 1.5"];
    let with = |more: &[&'static str]| [&newton[..], more].concat();
    for page in [
        &["ln(2) ≈ 0.693"][..],
        &["sqrt(2) ≈ 1.414"],
        &["int_1^2 1/x dx ≈ 0.693"],
        &["int_1^2 1/x dx = ln(2) ≈ 0.693"],
        &["lim_{x->0} (2^x-1)/x ≈ 0.693"],
        &with(&["x_2 ≈ 1.4167", "x_3 ≈ 1.4142"]),
        &["f(x) = cos(x)-x", "x_0 = 1", "x_1 ≈ 0.7504", "x_2 ≈ 0.7391"],
    ] {
        assert!(
            matches!(last(page), Some(LineState::Proven | LineState::Definite)),
            "{page:?}: {:?}",
            states(page)
        );
    }
    // Joined by `=` it is not equal, but no mistake either. The next iterate
    // may start from the rounded one.
    for page in [
        &["int_1^2 1/x dx = 0.693"][..],
        &["lim_{x->0} (2^x-1)/x = 0.693"],
        &with(&["x_2 = 1.4167"]),
        &with(&["x_2 = 1.4", "x_3 = 1.4143"]),
    ] {
        assert_eq!(last(page), Some(LineState::Unsupported(StepError::Rounded)), "{page:?}");
    }
    for page in [&["ln(2) ≈ 0.6"][..], &["int_1^2 1/x dx ≈ 0.694"], &with(&["x_2 ≈ 1.4145"])] {
        assert!(matches!(last(page), Some(LineState::Wrong { .. })), "{page:?}: {:?}", states(page));
    }
    // An unknown may round to its solution. One answer out of two is not all.
    for page in [
        &["x^2 = 2", "x ≈ ±1.414"][..],
        &["x^2 = 2", "x ≈ 1.414 or x ≈ -1.414"],
        &["e^(0.05t) = 2", "t ≈ 13.86"],
        &["f(x) = sqrt(x)", "f(4.1) ≈ 2.025"],
        &["f(x) = sqrt(x)", "L(x) = 2 + (x-4)/4", "f(4.1) ≈ L(4.1) = 2.025"],
        &["f(x) = x^2 + 500/x", "f'(x) = 2x - 500/x^2", "f'(x) = 0", "x = 250^(1/3)", "x ≈ 6.3"],
    ] {
        assert_eq!(last(page), Some(LineState::Proven), "{page:?}: {:?}", states(page));
    }
    for page in [&["x^2 = 2", "x ≈ ±1.42"][..], &["e^(0.05t) = 2", "t ≈ 13.87"], &["f(x) = sqrt(x)", "L(x) = 2 + (x-4)/4", "f(4.1) ≈ L(4.1) = 2.026"]] {
        assert!(matches!(last(page), Some(LineState::Wrong { .. })), "{page:?}: {:?}", states(page));
    }
    for page in [
        &["x^2 = 2", "x ≈ 1.414"][..],
        // Near the value along the tangent line, not the value rounded.
        &["f(x) = sqrt(x)", "L(x) = 2 + (x-4)/4", "f(4.5) ≈ 2.125"],
    ] {
        assert!(matches!(last(page), Some(LineState::Unsupported(_))), "{page:?}: {:?}", states(page));
    }
}

#[test]
fn a_whole_number_after_approx_is_proven_or_grey_but_never_red() {
    let last = |page: &[&str]| states(page).pop();
    for page in [
        &["√17 ≈ 4"][..],
        &["5π ≈ 16"],
        &["3x = 50", "x ≈ 17"],
        &["x^2 = 50", "x ≈ ±7"],
        &["1/2 = 0.5", "2.7 ≈ 3"],
        &["1/2 = 0.5", "24.6 × 3 ≈ 74"],
    ] {
        assert_eq!(last(page), Some(LineState::Proven), "{page:?}: {:?}", states(page));
    }
    // To the nearest ten or hundred, or a rough guess.
    for page in [&["347 ≈ 350"][..], &["2.7 ≈ 2"], &["√17 ≈ 5"], &["3x = 50", "x ≈ 20"], &["int_1^2 1/x dx ≈ 2"]] {
        assert_eq!(last(page), Some(LineState::Unsupported(StepError::UnclearPrecision)), "{page:?}: {:?}", states(page));
    }
    // It leaves the work around it alone, and `=` is still exact.
    assert_eq!(last(&["2x = 4", "347 ≈ 350", "x = 2"]), Some(LineState::Proven));
    for page in [&["3x = 50", "x = 17"][..], &["int_1^2 1/x dx = 1"], &["25 × 3 = 74 ≈ 70"]] {
        assert!(matches!(last(page), Some(LineState::Wrong { .. })), "{page:?}: {:?}", states(page));
    }
}
