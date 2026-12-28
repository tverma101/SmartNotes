//! Calculus 1 single-claim lanes: limits, derivatives and integrals
//! written on one line. True claims are green, near misses are red
//! with an exact reason, and look-alikes the lanes cannot prove stay
//! grey. Nothing here decides by floating point.

use smartnotes::check::{check, LineState};
use smartnotes::math::Expr;

fn state(line: &str) -> Option<LineState> {
    check(&[line]).lines.into_iter().next()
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
        )
    )
}

fn is_wrong(line: &str) -> bool {
    matches!(state(line), Some(LineState::Wrong { .. }))
}

fn is_grey(line: &str) -> bool {
    matches!(state(line), Some(LineState::Unsupported(_)))
}

#[test]
fn true_limits_are_green() {
    for line in [
        // Growth at infinity and at finite points.
        "lim_{x->inf} e^(-x) = 0",
        "lim_{x->-inf} e^x = 0",
        "lim_{x->0+} ln(x) = -inf",
        "lim_{x->inf} ln(x)/x = 0",
        "lim_{x->inf} ln(x) = inf",
        "lim_{x->inf} x^2/e^x = 0",
        "lim_{x->inf} e^x/x^2 = inf",
        "lim_{x->inf} 3^x/x = inf",
        "lim_{x->inf} ln(x)/x^2 = 0",
        "lim_{x->inf} x/ln(x) = inf",
        "lim_{x->inf} (1+1/x)^x = e",
        "lim_{x->inf} (1+2/x)^(3x) = e^6",
        "lim_{x->inf} (1-1/x)^x = 1/e",
        "lim_{x->inf} atan(x) = pi/2",
        "lim_{x->inf} sqrt(x)/x = 0",
        "lim_{x->0} e^(1/x) = DNE",
        "lim_{x->0+} e^(1/x) = inf",
        "lim_{x->0} (e^x-1)/x = 1",
        "lim_{x->0} (sin(x)/x) = 1",
        // Squeeze and absolute values.
        "lim_{x->0} x sin(1/x) = 0",
        "lim_{x->0} x^2 sin(1/x) = 0",
        "lim_{x->2} |x-2| = 0",
        "lim_{x->0} |x|/x = DNE",
        "lim_{x->0+} |x|/x = 1",
        "lim_{x->0-} |x|/x = -1",
        "lim_{x->0} sin(1/x) = DNE",
        // Difference quotients with a free letter.
        "lim_{h->0} ((x+h)^2-x^2)/h = 2x",
        "lim_{h->0} ((x+h)^3-x^3)/h = 3x^2",
        "lim_{h->0} ((1/(x+h))-(1/x))/h = -1/x^2",
        "lim_{h->0} (sqrt(x+h)-sqrt(x))/h = 1/(2sqrt(x))",
        // Exact constants and continuity at a point.
        "lim_{x->1} ln(x) = 0",
        "lim_{x->2} ln(x) = ln(2)",
        "lim_{x->0} cos(x) = 1",
        "lim_{x->0+} sqrt(x) = 0",
    ] {
        assert!(is_green(line), "true limit must be green: {line}");
    }
}

#[test]
fn true_derivatives_are_green() {
    for line in [
        "d/dx (sin^2(x)) = 2 sin(x) cos(x)",
        "d/dx (cos^3(2x)) = -6 cos^2(2x) sin(2x)",
        "d/dx (sec^2(x)) = 2 sec^2(x) tan(x)",
        "d/dx (x^(2/3)) = (2/3) x^(-1/3)",
        "d/dx (x^(3/2)) = (3/2) sqrt(x)",
        "d/dx (x^(1/2)) = 1/(2sqrt(x))",
        "d/dx (x^x) = x^x (ln(x)+1)",
        "d/dx (sin x) = cos x",
        "d/dx (ln x) = 1/x",
        "d/dx (sin(x^2)) = 2x cos(x^2)",
        "d/dx (asin(2x)) = 2/sqrt(1-4x^2)",
        "d/dx (atan(3x)) = 3/(1+9x^2)",
        "d/dx (ln|cos(x)|) = -tan(x)",
        "d/dx (int_0^x t^2 dt) = x^2",
        "d/dx (int_0^(x^2) t^2 dt) = 2x^5",
    ] {
        assert!(is_green(line), "true derivative must be green: {line}");
    }
}

#[test]
fn true_integrals_are_green() {
    for line in [
        "int 1/x dx = ln|x| + C",
        "int 1/x dx = ln(|x|)",
        "int 2x cos(x^2) dx = sin(x^2) + C",
        "int sec(x)^2 dx = tan(x) + C",
        "int sqrt(x) dx = (2/3) x^(3/2) + C",
        "int tan(x) dx = -ln|cos(x)| + C",
        "int x e^x dx = (x-1) e^x + C",
        "int ln(x) dx = x ln(x) - x + C",
        "int 1/sqrt(1-x^2) dx = asin(x) + C",
        "int_0^pi sin(x) dx = 2",
        "int_1^e 1/x dx = 1",
        "int_0^1 e^x dx = e - 1",
        "int_0^1 1/(1+x^2) dx = pi/4",
        "int_1^2 1/x dx = ln(2)",
        "1/(2-0) int_0^2 x^2 dx = 4/3",
    ] {
        assert!(is_green(line), "true integral must be green: {line}");
    }
}

#[test]
fn near_miss_limits_are_red() {
    for line in [
        "lim_{x->inf} e^(-x) = 1",
        "lim_{x->inf} e^(-x) = inf",
        "lim_{x->0+} ln(x) = inf",
        "lim_{x->inf} ln(x)/x = inf",
        "lim_{x->inf} ln(x) = 0",
        "lim_{x->inf} x^2/e^x = inf",
        "lim_{x->inf} e^x/x^2 = 0",
        "lim_{x->inf} (1+1/x)^x = 1",
        "lim_{x->inf} (1+2/x)^(3x) = e^5",
        "lim_{x->0} x sin(1/x) = 1",
        "lim_{x->0} |x|/x = 1",
        "lim_{x->0+} |x|/x = -1",
        "lim_{x->0} sin(1/x) = 0",
        "lim_{x->0} e^(1/x) = inf",
        "lim_{x->0} cos(x) = 0",
        "lim_{x->0} (sin(x)/x) = 2",
        "lim_{x->2} ln(x) = ln(3)",
        "lim_{h->0} ((x+h)^2-x^2)/h = 2",
        "lim_{h->0} ((x+h)^2-x^2)/h = 2x^2",
    ] {
        assert!(is_wrong(line), "near-miss limit must be red: {line}");
    }
}

#[test]
fn near_miss_derivatives_and_integrals_are_red() {
    for line in [
        "d/dx (sin^2(x)) = 2 sin(x) cos(2x)",
        "d/dx (cos^3(2x)) = 6 cos^2(2x) sin(2x)",
        "d/dx (x^(2/3)) = (2/3) x^(1/3)",
        "d/dx ((3/2) x^(3/2)) = sqrt(x)",
        "d/dx (x^x) = x^x ln(x)",
        "d/dx (asin(2x)) = 1/sqrt(1-4x^2)",
        "d/dx (sin x) = -cos x",
        "d/dx (ln x) = -1/x",
        "d/dx (ln|cos(x)|) = tan(x)",
        "d/dx (int_0^x t^2 dt) = 2x",
        "d/dx (int_0^(x^2) t^2 dt) = x^5",
        "int sec(x)^2 dx = tan(x) + x",
        "int sqrt(x) dx = (3/2) x^(3/2) + C",
        "int tan(x) dx = ln|cos(x)| + C",
        "int_0^pi sin(x) dx = -2",
        "int_0^pi sin(x) dx = 1",
        "int_0^1 1/(1+x^2) dx = pi/2",
        "int_1^e 1/x dx = 2",
        "int_0^1 e^x dx = e",
        "1/(2-0) int_0^2 x^2 dx = 8/3",
    ] {
        assert!(is_wrong(line), "near miss must be red: {line}");
    }
}

/// The chain rule on a sine, cosine or their like: what stands inside, the
/// power left over and the sign are all part of the answer.
#[test]
fn the_chain_rule_inside_a_trig_function_is_judged_whole() {
    for line in [
        "d/dx (sin(x^2)) = 2x cos(x*x)",
        "d/dx (sin^2(x^2+x)) = 2(2x+1) sin(x^2+x) cos(x^2+x)",
        "int 2(2x+1) sin(x^2+x) cos(x^2+x) dx = sin(x^2+x)^2 + C",
        "d/dx (1/sin(x^2)) = -2x cos(x^2)/sin(x^2)^2",
        "d/dx (x cos(x^2)^3) = cos(x^2)^3 - 6x^2 cos(x^2)^2 sin(x^2)",
        "d/dx (cot(x^2)) = -2x csc(x^2)^2",
        "d/dx (ln|cot(x)|) = -csc(x) sec(x)",
        "d/dx (ln|sin(2x)|) = 2 cot(2x)",
        "d/dx (int_0^(x^2) sin(t) dt) = 2x sin(x^2)",
    ] {
        assert!(is_green(line), "true claim must be green: {line}");
    }
    for line in [
        // The inside dropped, or swapped for its own derivative.
        "d/dx (sin(x^2)) = 2x cos(x)",
        "d/dx (sin(x^2)) = 2x cos(2x)",
        "int 2x cos(x) dx = sin(x^2) + C",
        "d/dx (int_0^(x^2) sin(t) dt) = 2x sin(x)",
        "d/dx (ln|sin(2x)|) = 2 cot(x)",
        // The power brought down, and what it leaves behind forgotten.
        "d/dx (sin(x^2)^2) = 4x cos(x^2)",
        "d/dx (1/sin(x^2)) = -2x cos(x^2)",
        "d/dx (cot(x^2)) = 2x sin(x^2)^2",
        "d/dx (cot(x^2)) = 2x csc(x^2)^2",
    ] {
        assert!(is_wrong(line), "wrong claim must be red: {line}");
    }
}

#[test]
fn definite_integrals_found_by_the_worked_planner_are_judged() {
    for line in [
        "int_0^1 2x * 2^(x^2) dx = 1/ln(2)",
        "int_0^1 3x^2 * 5^(x^3) dx = 4/ln(5)",
        "int_0^1 x * 3^(x^2+1) dx = 3/ln(3)",
    ] {
        assert!(is_green(line), "true definite integral must be green: {line}");
    }
    for line in [
        "int_0^1 2x * 2^(x^2) dx = 2/ln(2)",
        "int_0^1 3x^2 * 5^(x^3) dx = 3/ln(5)",
    ] {
        assert!(is_wrong(line), "wrong definite integral must be red: {line}");
    }
}

#[test]
fn unproved_lookalikes_stay_grey() {
    for line in [
        // One-sided radicals have no two-sided limit to prove.
        "lim_{x->0} sqrt(x) = 0",
        "lim_{x->0-} sqrt(x) = 0",
        "lim_{x->1} sqrt(1-x) = 0",
        // A sum inside the growth lane is not classified factor by factor.
        "lim_{x->inf} (e^x-1)/x = inf",
        // A symbolic answer the rational lane cannot state.
        "lim_{x->1} (x+1) = 2x",
    ] {
        assert!(is_grey(line), "look-alike must stay grey: {line}");
    }
    // Sine at infinity attains separated values on and on, so the
    // limit does not exist: claiming 0 is decidedly wrong.
    assert!(is_wrong("lim_{x->inf} sin(x) = 0"));
    // The same oscillation times a growing factor still has no limit:
    // claiming infinity is decidedly wrong, not merely unproved.
    assert!(is_wrong("lim_{x->inf} x*sin(x) = inf"));
    // The contract's two-interval rule: `ln(x) + C` is not proved an
    // antiderivative of `1/x` on both intervals, so it stays grey
    // while `ln|x|` is green.
    assert!(is_grey("int 1/x dx = ln(x) + C"));
}

#[test]
fn typed_path_and_spellings() {
    // A parenthesised fraction after an `e` bound is an integral, not
    // a call of a given function named `e`.
    let states = smartnotes::words::checks("int_1^e (1)/(x) dx = 1");
    assert!(matches!(states.as_slice(), [Some(LineState::Definite)]));
    // `sin^-1` stays the inverse; bare arguments multiply as usual.
    assert!(matches!(
        smartnotes::math::parse("sin^-1(x)"),
        Ok(Expr::Asin(_))
    ));
    assert!(matches!(
        smartnotes::math::parse("sin x cos x"),
        Ok(Expr::Mul(_, _))
    ));
    assert!(matches!(
        smartnotes::math::parse("ln|x|"),
        Ok(Expr::Log { .. })
    ));
}
