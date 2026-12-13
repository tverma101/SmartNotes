//! The rest of a Calculus 1 integral question: textbook steps the
//! checker proves, all the way to the answer, or nothing at all.

use smartnotes::check::{check, LineState};
use smartnotes::worked::rest;

fn steps(page: &[&str]) -> Vec<(String, String)> {
    rest(page).into_iter().map(|s| (s.line, s.why)).collect()
}

/// Every step shown is one the checker calls right under the page.
fn proved(page: &[&str]) {
    let got = steps(page);
    let mut whole = page.to_vec();
    whole.extend(got.iter().map(|(line, _)| line.as_str()));
    for (i, state) in check(&whole).lines.iter().enumerate().skip(page.len()) {
        assert!(!matches!(state, LineState::Premise | LineState::Wrong { .. } | LineState::Carried { .. } | LineState::Unsupported(_)), "{whole:?} line {i}: {state:?}");
    }
}

type Case = (&'static [&'static str], &'static [(&'static str, &'static str)]);

const INDEFINITE_CASES: &[Case] = &[
    (
        &["int cos(x)^3 dx"],
        &[
            ("= int cos(x) (1 - sin(x)^2) dx", "Use cos(x)^2 = 1-sin(x)^2."),
            ("= sin(x) - sin(x)^3/3 + C", "Let u = sin(x), du = cos(x) dx."),
        ],
    ),
    (
        &["int sin(x)^3 dx"],
        &[
            ("= int sin(x) (1 - cos(x)^2) dx", "Use sin(x)^2 = 1-cos(x)^2."),
            ("= -cos(x) + cos(x)^3/3 + C", "Let u = cos(x), du = -sin(x) dx."),
        ],
    ),
    (
        &["int sin(x)^5 dx"],
        &[
            ("= int sin(x) (1 - cos(x)^2)^2 dx", "Use sin(x)^2 = 1-cos(x)^2."),
            ("= -cos(x) + (2/3) cos(x)^3 - cos(x)^5/5 + C", "Let u = cos(x), du = -sin(x) dx."),
        ],
    ),
    (
        &["int cos(x)^5 dx"],
        &[
            ("= int cos(x) (1 - sin(x)^2)^2 dx", "Use cos(x)^2 = 1-sin(x)^2."),
            ("= sin(x) - (2/3) sin(x)^3 + sin(x)^5/5 + C", "Let u = sin(x), du = cos(x) dx."),
        ],
    ),
    (
        &["int (x^3+x)/x dx"],
        &[("= x^3/3 + x + C", "Divide each term by x.")],
    ),
    (
        &["int 1/(x ln(x)) dx"],
        &[("= ln(|ln(x)|) + C", "Let u = ln(x), du = 1/x dx.")],
    ),
    (
        &["int x sqrt(x+1) dx"],
        &[("= -(2/3)(x + 1) sqrt(x + 1) + (2/5)(x + 1)^(5/2) + C", "Power rule.")],
    ),
    (
        &["int x/(x+1) dx"],
        &[("= x - ln(|1 + x|) + C", "Let u = x, dv = (x + 1)^(-1) dx.")],
    ),
    (
        &["int 1/(x^2-1) dx"],
        &[
            ("= int 1/(2(x - 1)) - 1/(2(x + 1)) dx", "Partial fractions with A = 1/2 and B = -1/2."),
            ("= ln(|x - 1|)/2 - ln(|x + 1|)/2 + C", "Integrate term by term."),
        ],
    ),
    (
        &["int sec(x)tan(x) dx"],
        &[("= sec(x) + C", "Standard antiderivative.")],
    ),
    (
        &["int sec(x) dx"],
        &[("= ln(|sec(x) + tan(x)|) + C", "Standard antiderivative.")],
    ),
    (
        &["int sec(x)^3 dx"],
        &[("= (sec(x) tan(x) + ln(|sec(x) + tan(x)|))/2 + C", "Standard antiderivative.")],
    ),
    (
        &["int atan(x) dx"],
        &[("= x arctan(x) - ln(1 + x^2)/2 + C", "Standard antiderivative.")],
    ),
    (
        &["int 1/(1+e^x) dx"],
        &[
            ("= int (1 - e^x/(1 + e^x)) dx", "Add and take away the same term on top."),
            ("= x - ln(1 + e^x) + C", "The antiderivative of 1/x is ln(|x|)."),
        ],
    ),
];

const DEFINITE_CASES: &[Case] = &[
    (
        &["int_0^3 sqrt(9-x^2) dx"],
        &[("= (9/4) pi", "A quarter of a disc of radius 3.")],
    ),
    (
        &["int_(-2)^2 sqrt(4-x^2) dx"],
        &[("= 2 pi", "Half a disc of radius 2.")],
    ),
    (
        &["int_0^(pi/2) sin(x)^2 dx"],
        &[
            ("= [(x - sin(x) cos(x))/2]_0^{pi/2}", "Find the antiderivative."),
            ("= (pi/2 - sin(pi/2) cos(pi/2))/2 - ((0 - sin(0) cos(0))/2)", "Put in the limits."),
            ("= pi/4", "Subtract."),
        ],
    ),
    (
        &["int_0^(pi/2) sin(x)^3 dx"],
        &[
            ("= int_0^{pi/2} (sin(x) (1 - cos(x)^2)) dx", "Use sin(x)^2 = 1-cos(x)^2."),
            ("= [-cos(x) + cos(x)^3/3]_0^{pi/2}", "Find the antiderivative."),
            ("= -cos(pi/2) + cos(pi/2)^3/3 - (-cos(0) + cos(0)^3/3)", "Put in the limits."),
            ("= 2/3", "Subtract."),
        ],
    ),
    (
        &["int_0^(pi/2) sin(x)^5 dx"],
        &[
            ("= int_0^{pi/2} (sin(x) (1 - cos(x)^2)^2) dx", "Use sin(x)^2 = 1-cos(x)^2."),
            ("= [-cos(x) + (2/3) cos(x)^3 - cos(x)^5/5]_0^{pi/2}", "Find the antiderivative."),
            ("= -cos(pi/2) + (2/3) cos(pi/2)^3 - cos(pi/2)^5/5 - (-cos(0) + (2/3) cos(0)^3 - cos(0)^5/5)", "Put in the limits."),
            ("= 8/15", "Subtract."),
        ],
    ),
    (
        &["int_0^1 x sqrt(1-x^2) dx"],
        &[
            ("= [-(1 - x^2)^(3/2)/3]_0^1", "Find the antiderivative."),
            ("= 0 - (-1/3)", "Put in the limits."),
            ("= 1/3", "Subtract."),
        ],
    ),
    (
        &["int_0^(1/2) sqrt(1-x^2) dx"],
        &[("= pi/12 + sqrt(3)/8", "The exact value.")],
    ),
];

const IMPROPER_AND_WORDS_CASES: &[Case] = &[
    (
        &["int_1^inf 1/x^2 dx"],
        &[
            ("lim_{b->inf} (-1/b - (-1)) = 1", "As a limit: integrate, then take the limit."),
            ("int_1^inf 1/x^2 dx = 1", "So it converges."),
        ],
    ),
    (
        &["int_1^inf 1/x dx"],
        &[
            ("lim_{b->inf} (ln(|b|) - 0) = inf", "As a limit: integrate, then take the limit."),
            ("int_1^inf 1/x dx diverges", "So it diverges."),
        ],
    ),
    (
        &["int_0^inf e^(-x) dx"],
        &[
            ("lim_{b->inf} (-e^(-b) - (-1)) = 1", "As a limit: integrate, then take the limit."),
            ("int_0^inf e^(-x) dx = 1", "So it converges."),
        ],
    ),
    (
        &["int_0^4 1/sqrt(x) dx"],
        &[
            ("lim_{b->0+} (4 - 2 sqrt(b)) = 4", "As a limit: integrate, then take the limit."),
            ("int_0^4 1/sqrt(x) dx = 4", "So it converges."),
        ],
    ),
    (
        &["int_0^1 1/sqrt(1-x) dx"],
        &[
            ("lim_{b->1-} (-2 sqrt(1 - b) - (-2)) = 2", "As a limit: integrate, then take the limit."),
            ("int_0^1 1/sqrt(1-x) dx = 2", "So it converges."),
        ],
    ),
    (
        &["average value of x^2 on [0,3]"],
        &[
            ("1/((3)-(0)) int_0^3 x^2 dx = (1/3)[x^3/3]_0^3", "The average value is the integral divided by the length."),
            ("= (1/3)(9 - 0)", "Put in the limits."),
            ("= 3", "Subtract."),
        ],
    ),
    (
        &["area under sin(x) from 0 to pi"],
        &[
            ("int_0^{pi} sin(x) dx = [-cos(x)]_0^{pi}", "The area under the curve is this integral."),
            ("= -cos(pi) - (-cos(0))", "Put in the limits."),
            ("= 2", "Subtract."),
        ],
    ),
    (
        &["area between x and x^2 from 0 to 1"],
        &[
            ("int_0^1 (x) - (x^2) dx = [x^2/2 - x^3/3]_0^1", "The area between the curves is the integral of the difference."),
            ("= 1/6 - 0", "Put in the limits."),
            ("= 1/6", "Subtract."),
        ],
    ),
    (
        &["area between sin(x) and x from 0 to pi"],
        &[
            ("int_0^{pi} (x) - (sin(x)) dx = [x^2/2 + cos(x)]_0^{pi}", "The area between the curves is the integral of the difference."),
            ("= pi^2/2 + cos(pi) - cos(0)", "Put in the limits."),
            ("= pi^2/2 - 2", "Subtract."),
        ],
    ),
];

const CONTINUATION_CASES: &[Case] = &[
    (
        &["int x e^x dx", "= x e^x - int e^x dx"],
        &[("= x e^x - e^x + C", "Integrate what is left.")],
    ),
    (
        &["u = x^2+1", "int 2x sqrt(x^2+1) dx", "= int sqrt(u) du"],
        &[
            ("= (2/3)u^(3/2) + C", "Power rule."),
            ("= (2/3)(x^2 + 1)^(3/2) + C", "Substitute back."),
        ],
    ),
];

fn run(cases: &[Case]) {
    let mut off = Vec::new();
    for (page, expected) in cases {
        let want: Vec<(String, String)> = expected
            .iter()
            .map(|(line, why)| (line.to_string(), why.to_string()))
            .collect();
        proved(page);
        let got = steps(page);
        if got != want {
            off.push(format!("{page:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn indefinite_integrals_are_worked_out() {
    run(INDEFINITE_CASES);
}

#[test]
fn definite_integrals_are_worked_out() {
    run(DEFINITE_CASES);
}

#[test]
fn improper_and_word_integrals_are_worked_out() {
    run(IMPROPER_AND_WORDS_CASES);
}

#[test]
fn continuations_are_finished_after_a_choice_line() {
    run(CONTINUATION_CASES);
}

/// True steps the checker itself refuses today, so nothing is shown:
/// a root of a quadratic under its own root, a pole at the end of
/// the interval, a shifted logarithm to infinity, an exponential
/// from negative infinity, and an exponential whose value is 1/e.
#[test]
fn checker_refused_questions_show_nothing() {
    for page in [
        &["int sqrt(x^2+1) dx"][..],
        &["int_0^1 1/(x^2-1) dx"][..],
        &["int_(-inf)^0 e^x dx"][..],
        &["int_2^inf 1/(x-1) dx"][..],
        &["int_1^inf e^(-x) dx"][..],
    ] {
        assert!(steps(page).is_empty(), "{page:?}");
    }
}
