//! Worded and shorthand Calculus 1 lines, as a student writes them
//! under a function definition: the subject left out, short verbs,
//! sign statements, continuity said in words, absolute extrema on a
//! stated interval, and `area =` integral chains. True lines are
//! green, near misses are red or grey but never green, ordinary prose
//! stays unmarked, and a subject left out under two definitions
//! stays grey.

use smartnotes::check::{check, LineState};
use smartnotes::words::checks;

const CUBIC: &str = "f(x) = x^3-3x";

fn last(lines: &[&str]) -> LineState {
    check(lines)
        .lines
        .into_iter()
        .last()
        .expect("a case has lines")
}

fn green(lines: &[&str]) -> bool {
    matches!(
        last(lines),
        LineState::Application
            | LineState::Proven
            | LineState::Definite
            | LineState::Derivative { .. }
            | LineState::Integral { .. }
            | LineState::Improper { .. }
            | LineState::Limit { .. }
    )
}

fn wrong(lines: &[&str]) -> bool {
    matches!(last(lines), LineState::Wrong { .. })
}

fn grey(lines: &[&str]) -> bool {
    matches!(last(lines), LineState::Unsupported(_))
}

#[test]
fn subject_omitted_true_forms_are_green() {
    for line in [
        "critical points at x = 1, -1",
        "critical points: x = 1, -1",
        "critical numbers x = ±1",
        "local max at x = -1",
        "local maximum at (-1, 2)",
        "relative min at x = 1",
        "max at (-1,2)",
        "inflection point at x = 0",
        "inflection point (0,0)",
        "point of inflection at x = 0",
        "increasing on (-inf,-1) and (1,inf)",
        "decreasing on (-1,1)",
        "concave up on (0,inf)",
        "concave down on (-inf, 0)",
        "concave up for x > 0",
        "increasing when x < -1 or x > 1",
        "increasing on (-inf,-1) U (1,inf)",
        "increasing on (-∞,-1) ∪ (1,∞)",
    ] {
        assert!(green(&[CUBIC, line]), "must be green: {line}");
    }
}

#[test]
fn subject_omitted_near_misses_are_not_green() {
    // A missing critical point is true but incomplete: grey, never red.
    assert!(grey(&[CUBIC, "critical points at x = 1"]));
    for line in [
        "critical numbers x = ±2",
        "local max at x = 1",
        "relative min at x = -1",
        "inflection point at x = 1",
        "increasing on (-1,1)",
        "decreasing on (1,inf)",
        "concave up on (-inf, 0)",
        "concave down on (0,inf)",
    ] {
        assert!(!green(&[CUBIC, line]), "must not be green: {line}");
    }
    assert!(wrong(&[CUBIC, "local max at x = 1"]));
    assert!(wrong(&[CUBIC, "increasing on (-1,1)"]));
}

#[test]
fn subject_given_short_verbs_are_read() {
    for line in [
        "f increasing on (-inf,-1) and (1,inf)",
        "f has a local maximum of 2 at x = -1",
        "f(-1) = 2 is a local max",
        "f critical points at x = 1, -1",
    ] {
        assert!(green(&[CUBIC, line]), "must be green: {line}");
    }
    // f is increasing for x > 1 only in part, and decreasing there
    // not at all: the first stays grey, the second is red.
    assert!(!green(&[CUBIC, "f is increasing for x > 2"]));
    assert!(wrong(&[CUBIC, "f is decreasing for x > 2"]));
}

#[test]
fn sign_statements_are_read() {
    assert!(green(&[CUBIC, "f'(x) < 0 on (-1,1)"]));
    assert!(green(&[CUBIC, "f''(x) > 0 on (0,inf)"]));
    // True on the stated part only: the full region is left out.
    assert!(grey(&[CUBIC, "f'(x) > 0 for x > 1"]));
    assert!(grey(&[CUBIC, "f' > 0 on (1,inf)"]));
    assert!(wrong(&[CUBIC, "f''(x) < 0 on (0,inf)"]));
    assert!(wrong(&[CUBIC, "f'(x) > 0 on (-1,1)"]));
}

#[test]
fn continuity_and_differentiability_in_words() {
    assert!(green(&[CUBIC, "f is continuous at x = 1"]));
    assert!(green(&[CUBIC, "f is differentiable at x = 0"]));
    assert!(wrong(&[CUBIC, "f is not continuous at x = 0"]));
    assert!(wrong(&[CUBIC, "not differentiable at x = 0"]));
    let hole = "g(x) = 1/x";
    assert!(green(&[hole, "g is not continuous at x = 0"]));
    assert!(green(&[hole, "not differentiable at x = 0"]));
    assert!(green(&[hole, "g is differentiable at x = 2"]));
    assert!(wrong(&[hole, "g is continuous at x = 0"]));
    assert!(wrong(&[hole, "g is differentiable at x = 0"]));
}

#[test]
fn absolute_extrema_on_a_stated_interval() {
    let dom = "f(x) = x^3-3x on [0,2]";
    for line in [
        "absolute max = 2 at x = 2",
        "absolute minimum is -2 at x = 1",
        "abs max 2 at x = 2",
    ] {
        assert!(green(&[dom, line]), "must be green: {line}");
        assert!(
            green(&[CUBIC, "on [0,2]", line]),
            "own-line domain must be green: {line}"
        );
    }
    assert!(wrong(&[dom, "absolute max = 2 at x = 1"]));
    assert!(wrong(&[dom, "absolute max = -2 at x = 1"]));
    // Without the interval the same words are not an absolute claim.
    assert!(!green(&[CUBIC, "absolute max = 2 at x = -1"]));
}

#[test]
fn tangent_and_linearisation_in_words() {
    let root = "f(x)=sqrt(x)";
    for line in [
        "L(x) = 2 + (x-4)/4 at x = 4",
        "L(x) = f(4) + f'(4)(x-4)",
        "tangent line at x = 4: y = x/4 + 1",
    ] {
        assert!(green(&[root, line]), "must be green: {line}");
    }
    assert!(wrong(&[root, "L(x) = 2 + (x-4)/2 at x = 4"]));
    assert!(wrong(&[root, "L(x) = 3 + (x-4)/4 at x = 4"]));
    assert!(wrong(&[root, "tangent line at x = 4: y = x/2 + 1"]));
}

#[test]
fn worded_lines_take_the_real_minus_and_other_wide_signs() {
    let f = "f(x) = x^3-12x";
    assert!(green(&[f, "critical points at x = 2 and x = −2"]));
    assert!(wrong(&[f, "critical points at x = 2 and x = −3"]));
    assert!(!wrong(&[f, "increasing on x ≥ 2"]));
}

#[test]
fn worded_integral_chains_are_read() {
    for line in [
        "area = int_0^1 x^2 dx = 1/3",
        "A = int_0^1 x^2 dx = 1/3",
        "average value = 1/3 int_0^3 x^2 dx = 3",
    ] {
        assert!(green(&[line]), "must be green: {line}");
    }
    assert!(wrong(&["area = int_0^1 x^2 dx = 1/2"]));
    assert!(wrong(&["average value = 1/3 int_0^3 x^2 dx = 2"]));
}

#[test]
fn plain_calculus_gaps_are_closed() {
    for line in [
        "d/dx (e^-x) = -e^-x",
        "int e^-x dx = -e^-x + C",
        "lim_{x->inf} (2x + x sin(x)) = inf",
        "int_0^1 1/x dx = inf",
        "int_0^1 1/x dx diverges",
        "d/dx int_0^{x^2} sin(t) dt = 2x sin(x^2)",
        "d/dx (tan(x)) = 1/(1-sin(x)^2)",
    ] {
        assert!(green(&[line]), "must be green: {line}");
    }
    // The unbracketed negative power keeps exact values exact.
    assert!(green(&["f(x) = x^-1", "f'(x) = -x^-2"]));
    assert!(!wrong(&["2^-1 = 1/2"]));
    // Near misses: wrong sign, missing chain factor, finite value.
    assert!(wrong(&["d/dx (e^-x) = e^-x"]));
    assert!(wrong(&["d/dx int_0^{x^2} sin(t) dt = sin(x^2)"]));
    assert!(!green(&["lim_{x->inf} (2x + x sin(x)) = 3"]));
    assert!(!green(&["int_0^1 1/x dx = 5"]));
}

#[test]
fn two_functions_without_a_subject_stay_grey() {
    let page = ["f(x) = x^3-3x", "g(x) = x^2"];
    assert!(grey(&[page[0], page[1], "critical points at x = 1, -1"]));
    assert!(grey(&[page[0], page[1], "increasing on (-inf,-1) and (1,inf)"]));
    assert!(green(&[page[0], page[1], "g increasing on (0,inf)"]));
}

#[test]
fn prose_stays_unmarked_in_a_typed_box() {
    for text in [
        "increasing the temperature on Monday",
        "max at home",
        "the minimum wage should increase on Monday",
        "local weather on Monday",
        "critical thinking matters here",
        "concave down on the table",
        "relative to the missing point",
    ] {
        assert_eq!(checks(text), vec![None], "prose must stay unmarked: {text}");
    }
}

#[test]
fn typed_box_reads_worded_lines_with_their_definition() {
    assert_eq!(
        checks("f(x) = x^3-3x\ncritical points at x = 1, -1"),
        vec![None, Some(LineState::Application)]
    );
    // Prose between the definition and the claim does not orphan it.
    let got = checks("f(x) = x^3-3x\nsome prose here\ncritical points at x = 1, -1");
    assert_eq!(got[2], Some(LineState::Application));
    // A domain on its own line is context: unmarked, and the claim
    // under it is judged.
    let got = checks("f(x) = x^3-3x\non [0,2]\nabsolute max = 2 at x = 2");
    assert_eq!(got, vec![None, None, Some(LineState::Application)]);
    // Two definitions and no subject: grey in the typed box too.
    let got = checks("f(x) = x^3-3x\ng(x) = x^2\ncritical points at x = 1, -1");
    assert!(matches!(got[2], Some(LineState::Unsupported(_))));
}

/// Where the derivative's formula has no value the slope itself decides: an
/// absolute value may or may not leave a corner.
#[test]
fn smooth_and_cornered_at_a_point() {
    for (f, claim) in [
        ("f(x) = x|x|", "f is differentiable at x = 0"),
        ("f(x) = |x|^3", "f is differentiable at x = 0"),
        ("f(x) = |x|", "f is not differentiable at x = 0"),
        ("f(x) = |sin(x)|", "f is not differentiable at x = 0"),
        ("f(x) = |x-1| + x^2", "f is not differentiable at x = 1"),
        ("f(x) = (x-2)^(2/3)", "f is differentiable at x = 0"),
        ("f(x) = (x-2)^(2/3)", "f is not differentiable at x = 2"),
        ("f(x) = sqrt(|x|)", "f is continuous at x = 0"),
        ("f(x) = |x|/x", "f is not continuous at x = 0"),
    ] {
        assert!(green(&[f, claim]), "{f} ; {claim}");
    }
    for (f, claim) in [
        ("f(x) = x|x|", "f is not differentiable at x = 0"),
        ("f(x) = |x|", "f is differentiable at x = 0"),
        ("f(x) = sqrt(|x|)", "f is not continuous at x = 0"),
    ] {
        assert!(wrong(&[f, claim]), "{f} ; {claim}");
    }
    // The bend of `e^|x|` is not worked out, so neither answer is marked.
    assert!(grey(&["f(x) = e^(|x|)", "f is differentiable at x = 0"]));
    assert!(grey(&["f(x) = e^(|x|)", "f is not differentiable at x = 0"]));
}

/// A hyperbola that opens up and down has slopes with a root like any other.
#[test]
fn asymptotes_with_a_root_are_read_both_ways_round() {
    for relation in ["y^2/3 - x^2 = 1", "x^2 - y^2/3 = 1"] {
        assert!(green(&[relation, "asymptotes: y = sqrt(3)x, y = -sqrt(3)x"]), "{relation}");
        assert!(wrong(&[relation, "asymptotes: y = 3x, y = -3x"]), "{relation}");
    }
}
