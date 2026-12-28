//! MAT 172 (Precalculus Trigonometry) stress audit.
//!
//! Every case runs the real typed-box entry point, `words::checks`, exactly as
//! a student typing their work into the app would. Sections follow the
//! statewide MAT 172 outline (5 units, 25 sections).
//!
//! Two kinds of case:
//!
//! - Pinned: the exact verdict the product gives today for supported work is
//!   written down, so a regression (green turning grey, red turning green)
//!   fails here.
//! - Soundness-only: a topic the product does not support yet. Whatever it
//!   answers, a true claim must never be red and a wrong claim must never be
//!   green or yellow. This lets coverage grow without weakening the audit.
//!
//! The probe prints the whole table; `mat172_stress_probe` checks it.

use smartnotes::check::LineState;
use smartnotes::words::checks;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Green,
    Red,
    Yellow,
    Grey,
}

impl Verdict {
    fn word(self) -> &'static str {
        match self {
            Verdict::Green => "green",
            Verdict::Red => "red",
            Verdict::Yellow => "yellow",
            Verdict::Grey => "grey",
        }
    }
}

struct Case {
    section: &'static str,
    step: &'static str,
    text: String,
    line: usize,
    /// The exact verdict to pin, when the product supports the topic.
    expect: Option<Verdict>,
    /// For soundness-only cases: whether the written claim is true.
    truth: Option<bool>,
}

fn case(
    section: &'static str,
    step: &'static str,
    text: &str,
    line: usize,
    expect: Option<Verdict>,
    truth: Option<bool>,
) -> Case {
    Case {
        section,
        step,
        text: text.to_string(),
        line,
        expect,
        truth,
    }
}

/// A self-contained claim judged on its own line, with a pinned verdict.
fn one(section: &'static str, step: &'static str, expect: Verdict) -> Case {
    case(section, step, step, 0, Some(expect), None)
}

/// A self-contained claim the product does not support yet; only soundness
/// is required. `truth` says whether the claim is mathematically true.
fn gap(section: &'static str, step: &'static str, truth: bool) -> Case {
    case(section, step, step, 0, None, Some(truth))
}

/// A two-line derivation: `premise` is context, `step` is judged.
fn two(section: &'static str, premise: &'static str, step: &'static str, expect: Verdict) -> Case {
    Case {
        section,
        step: Box::leak(format!("{premise} → {step}").into_boxed_str()),
        text: format!("{premise}\n{step}"),
        line: 1,
        expect: Some(expect),
        truth: None,
    }
}

/// A two-line derivation on an unsupported topic, judged for soundness only.
fn two_gap(section: &'static str, premise: &'static str, step: &'static str, truth: bool) -> Case {
    Case {
        section,
        step: Box::leak(format!("{premise} → {step}").into_boxed_str()),
        text: format!("{premise}\n{step}"),
        line: 1,
        expect: None,
        truth: Some(truth),
    }
}

/// A claim judged at `line` of a multi-line box, with a pinned verdict.
fn at(section: &'static str, step: &'static str, text: &str, line: usize, expect: Verdict) -> Case {
    case(section, step, text, line, Some(expect), None)
}

/// A multi-line case on an unsupported topic: soundness only.
fn at_gap(section: &'static str, step: &'static str, text: &str, line: usize, truth: bool) -> Case {
    case(section, step, text, line, None, Some(truth))
}

fn verdict_of(text: &str, line: usize) -> Verdict {
    match checks(text).get(line) {
        Some(Some(
            LineState::Proven
            | LineState::Recovered
            | LineState::Limit { .. }
            | LineState::Derivative { .. }
            | LineState::Trig { .. }
            | LineState::Unit
            | LineState::Application
            | LineState::Integral { .. }
            | LineState::Definite
            | LineState::Improper { .. }
            | LineState::Area
            | LineState::Series { .. }
            | LineState::Discrete
            | LineState::Given
            | LineState::Probability
            | LineState::Stats
            | LineState::LongDivision,
        )) => Verdict::Green,
        Some(Some(LineState::Wrong { .. } | LineState::Carried { .. })) => Verdict::Red,
        Some(Some(LineState::TrigDomainOnly { .. })) => Verdict::Yellow,
        _ => Verdict::Grey,
    }
}

use Verdict::{Green, Grey, Red, Yellow};

fn cases() -> Vec<Case> {
    vec![
        // ----- Unit I: Trigonometric Functions -----
        // I-A Angles and their measure.
        one("I-A angles and measure", "30 deg = pi/6 rad", Green),
        one("I-A angles and measure", "30 deg = pi/4 rad", Red),
        one("I-A angles and measure", "2*pi = 360 deg", Green),
        one("I-A angles and measure", "pi/3 rad = 60 deg", Green),
        one("I-A angles and measure", "210 deg = 7*pi/6", Green),
        one("I-A angles and measure", "210 deg = 7*pi/6 rad", Green),
        // Not coterminal arithmetic: as an equality of numbers this is false.
        one("I-A angles and measure", "9*pi/4 rad = pi/4 rad", Red),
        gap("I-A angles and measure", "arc length r=2, theta=pi/3 -> s=2*pi/3", true),
        gap("I-A angles and measure", "sector area r=2, theta=pi/3 -> A=2*pi/3", true),
        // I-B Right triangle trigonometry.
        one("I-B right triangles", "sin(pi/6) = 1/2", Green),
        one("I-B right triangles", "cos(pi/3) = 1/2", Green),
        one("I-B right triangles", "tan(pi/4) = 1", Green),
        one("I-B right triangles", "csc(pi/6) = 2", Green),
        one("I-B right triangles", "sin(pi/6) = sqrt(3)/2", Red),
        one("I-B right triangles", "cos(pi/3) = sqrt(3)/2", Red),
        // I-C Trigonometric functions of any angle.
        one("I-C any angle", "sin(7*pi/6) = -1/2", Green),
        one("I-C any angle", "cos(5*pi/4) = -sqrt(2)/2", Green),
        one("I-C any angle", "tan(2*pi/3) = -sqrt(3)", Green),
        one("I-C any angle", "sin(7*pi/6) = 1/2", Red),
        one("I-C any angle", "cos(5*pi/4) = sqrt(2)/2", Red),
        gap("I-C any angle", "reference angle of 210 deg = 30 deg", true),
        // I-D Properties of trig functions.
        one("I-D properties", "sin(-x) = -sin(x)", Green),
        one("I-D properties", "cos(-x) = cos(x)", Green),
        one("I-D properties", "sin(x + 2*pi) = sin(x)", Green),
        one("I-D properties", "tan(x + pi) = tan(x)", Green),
        one("I-D properties", "sin(-x) = sin(x)", Red),
        // I-E Graphs of sine and cosine (graph properties are not checked yet).
        gap("I-E sine/cosine graphs", "amplitude of 2*sin(3*x) = 2", true),
        gap("I-E sine/cosine graphs", "period of 2*sin(3*x) = 2*pi/3", true),
        gap("I-E sine/cosine graphs", "midline of 2*sin(3*x) + 1 = 1", true),
        // I-F Graphs of other trig functions.
        gap("I-F other graphs", "period of tan(x) = pi", true),
        gap("I-F other graphs", "vertical asymptote: x = pi/2 for tan(x)", true),
        // I-G Inverse trig functions.
        one("I-G inverse trig", "arcsin(1/2) = pi/6", Green),
        one("I-G inverse trig", "arccos(0) = pi/2", Green),
        one("I-G inverse trig", "arctan(1) = pi/4", Green),
        one("I-G inverse trig", "arcsin(1/2) = pi/3", Red),
        // True where the inverse is defined; the composition is not proven.
        gap("I-G inverse trig", "sin(arcsin(x)) = x", true),

        // ----- Unit II: Analytic Trigonometry -----
        // II-A Fundamental identities.
        one("II-A fundamental identities", "sin(x)^2 + cos(x)^2 = 1", Green),
        one("II-A fundamental identities", "1 + tan(x)^2 = sec(x)^2", Green),
        one("II-A fundamental identities", "sin(x)/cos(x) = tan(x)", Green),
        one("II-A fundamental identities", "sin(x)^2 - cos(x)^2 = 1", Red),
        one("II-A fundamental identities", "csc(x) = 1/sin(x)", Green),
        // II-B Verifying identities. The equation form is checked; a bare
        // expression chain is not judged in the typed box.
        at(
            "II-B verifying identities",
            "1 - cos(x)^2 = sin(x)^2",
            "1 - cos(x)^2 = sin(x)^2",
            0,
            Green,
        ),
        at(
            "II-B verifying identities",
            "sin(x)^2 + cos(x)^2 = 1",
            "sin(x)^2 + cos(x)^2 = 1",
            0,
            Green,
        ),
        two_gap(
            "II-B verifying identities",
            "1 - cos(x)^2",
            "sin(x)^2",
            true,
        ),
        two_gap(
            "II-B verifying identities",
            "sin(x)^2 + cos(x)^2",
            "1",
            true,
        ),
        // II-C Solving trig equations. The bounded solver reads linear
        // sin/cos/tan equations; squared and double-angle ones stay grey.
        at(
            "II-C trig equations",
            "sin(x) = 1/2 for 0 <= x <= 2pi → full solution set",
            "sin(x) = 1/2 for 0 <= x <= 2pi\nx = pi/6 or x = 5pi/6",
            1,
            Green,
        ),
        at(
            "II-C trig equations",
            "sin(x) = 1/2 for 0 <= x <= 2pi → half solution set",
            "sin(x) = 1/2 for 0 <= x <= 2pi\nx = pi/6",
            1,
            Grey,
        ),
        at(
            "II-C trig equations",
            "tan(x) = 1 for 0 <= x < 2pi → full solution set",
            "tan(x) = 1 for 0 <= x < 2pi\nx = pi/4 or x = 5pi/4",
            1,
            Green,
        ),
        at_gap(
            "II-C trig equations",
            "2*sin(x)^2 - 1 = 0 for 0 <= x <= 2pi → solution set",
            "2*sin(x)^2 - 1 = 0 for 0 <= x <= 2pi\nx = pi/4 or x = 3pi/4 or x = 5pi/4 or x = 7pi/4",
            1,
            true,
        ),
        at_gap(
            "II-C trig equations",
            "sin(x)^2 = 1/4 for 0 <= x <= 2pi → solution set",
            "sin(x)^2 = 1/4 for 0 <= x <= 2pi\nx = pi/6 or x = 5pi/6 or x = 7pi/6 or x = 11pi/6",
            1,
            true,
        ),
        at_gap(
            "II-C trig equations",
            "sin(2x) = 1/2 for 0 <= x <= 2pi → solution set",
            "sin(2x) = 1/2 for 0 <= x <= 2pi\nx = pi/12 or x = 5pi/12 or x = 13pi/12 or x = 17pi/12",
            1,
            true,
        ),
        // II-D Sum and difference formulas. The two-angle lane reads x and y;
        // other letters and numeric angle sums stay grey.
        one("II-D sum/difference", "sin(pi/2 - x) = cos(x)", Green),
        one(
            "II-D sum/difference",
            "sin(x + y) = sin(x)*cos(y) + cos(x)*sin(y)",
            Green,
        ),
        one(
            "II-D sum/difference",
            "cos(x + y) = cos(x)*cos(y) - sin(x)*sin(y)",
            Green,
        ),
        one(
            "II-D sum/difference",
            "sin(x - y) = sin(x)*cos(y) - cos(x)*sin(y)",
            Green,
        ),
        one(
            "II-D sum/difference",
            "sin(x + y) = sin(x)*cos(y) - cos(x)*sin(y)",
            Red,
        ),
        gap(
            "II-D sum/difference",
            "sin(a + b) = sin(a)*cos(b) + cos(a)*sin(b)",
            true,
        ),
        gap(
            "II-D sum/difference",
            "sin(a + b) = sin(a)*cos(b) - cos(a)*sin(b)",
            false,
        ),
        gap("II-D sum/difference", "sin(75 deg) = (sqrt(6) + sqrt(2))/4", true),
        gap(
            "II-D sum/difference",
            "sin(pi/3 + pi/4) = sin(pi/3)*cos(pi/4) + cos(pi/3)*sin(pi/4)",
            true,
        ),
        // II-E Double-angle and half-angle formulas.
        one("II-E double/half angle", "sin(2*x) = 2*sin(x)*cos(x)", Green),
        one("II-E double/half angle", "cos(2*x) = cos(x)^2 - sin(x)^2", Green),
        one("II-E double/half angle", "cos(2*x) = 1 - 2*sin(x)^2", Green),
        // True wherever both written sides are defined, but the right side is
        // undefined where the left is defined (x = pi/2): yellow, not green.
        one("II-E double/half angle", "tan(2*x) = 2*tan(x)/(1 - tan(x)^2)", Yellow),
        one("II-E double/half angle", "sin(2*x) = sin(x)*cos(x)", Red),
        gap(
            "II-E double/half angle",
            "sin(pi/8) = sqrt(2 - sqrt(2))/2",
            true,
        ),

        // ----- Unit III: Applications of Trigonometric Functions -----
        // III-A Law of sines.
        one(
            "III-A law of sines",
            "law of sines a=4, A=pi/6, B=pi/2 -> b=8",
            Green,
        ),
        one(
            "III-A law of sines",
            "law of sines a=6, A=30 deg, B=90 deg -> b=12",
            Green,
        ),
        one(
            "III-A law of sines",
            "law of sines a=4, A=pi/6, B=pi/2 -> b=6",
            Red,
        ),
        // III-B Law of cosines.
        one(
            "III-B law of cosines",
            "law of cosines a=3, b=4, C=pi/3 -> c=sqrt(13)",
            Green,
        ),
        one(
            "III-B law of cosines",
            "law of cosines a=5, b=6, c=7 -> cos(C)=1/5",
            Green,
        ),
        one(
            "III-B law of cosines",
            "law of cosines a=3, b=4, C=pi/3 -> c=5",
            Red,
        ),
        one(
            "III-B law of cosines",
            "triangle area a=6, b=8, C=pi/6 -> 12",
            Green,
        ),
        one(
            "III-B law of cosines",
            "triangle area a=6, b=8, C=pi/6 -> 24",
            Red,
        ),
        one("III-B law of cosines", "heron a=3, b=4, c=5 -> 6", Green),
        one("III-B law of cosines", "heron a=3, b=4, c=5 -> 7", Red),

        // ----- Unit IV: Polar Coordinates; Vectors -----
        // IV-A Polar coordinates.
        one("IV-A polar coordinates", "polar (2, pi/3) = (1, sqrt(3))", Green),
        one("IV-A polar coordinates", "polar (2, pi/3) = (sqrt(3), 1)", Red),
        one("IV-A polar coordinates", "rectangular (1, 1) = (sqrt(2), pi/4)", Green),
        one("IV-A polar coordinates", "rectangular (1, 1) = (2, pi/4)", Red),
        // IV-B Polar equations and graphs.
        two("IV-B polar equations", "r = 2cos(theta)", "x^2 + y^2 = 2x", Green),
        two("IV-B polar equations", "r = 2cos(theta)", "x^2 + y^2 = 2y", Red),
        two("IV-B polar equations", "theta = pi/4", "y = x", Green),
        // IV-C Complex numbers in polar form.
        one(
            "IV-C complex polar",
            "polar form of 1 + i = sqrt(2) cis(pi/4)",
            Green,
        ),
        one(
            "IV-C complex polar",
            "polar form of 1 + i = sqrt(2)(cos(pi/4) + i*sin(pi/4))",
            Green,
        ),
        one("IV-C complex polar", "polar form of 1 + i = 2 cis(pi/4)", Red),
        one(
            "IV-C complex polar",
            "demoivre (2*cis(pi/6))^3 = 8*cis(pi/2)",
            Green,
        ),
        one(
            "IV-C complex polar",
            "demoivre (2*(cos(pi/6) + i*sin(pi/6)))^3 = 8i",
            Green,
        ),
        one(
            "IV-C complex polar",
            "demoivre (2*cis(pi/6))^3 = 6*cis(pi/2)",
            Red,
        ),
        // IV-D Vectors.
        one("IV-D vectors", "[1, 2] + [3, 4] = [4, 6]", Green),
        one("IV-D vectors", "[1, 2] + [3, 4] = [3, 6]", Red),
        one("IV-D vectors", "3*[1, 2] = [3, 6]", Green),
        one("IV-D vectors", "|[3, 4]| = 5", Green),
        // An irrational magnitude is not an exact rational claim.
        one("IV-D vectors", "|[1, 2]| = 2", Grey),
        // IV-E Dot products.
        one("IV-E dot products", "[1, 2] . [3, 4] = 11", Green),
        one("IV-E dot products", "[1, 2] . [3, 4] = 10", Red),
        one("IV-E dot products", "unit([3, 4]) = [3/5, 4/5]", Green),
        one("IV-E dot products", "unit([3, 4]) = [4/5, 3/5]", Red),
        one("IV-E dot products", "proj([3, 4], [1, 0]) = [3, 0]", Green),
        one("IV-E dot products", "proj([3, 4], [1, 0]) = [4, 0]", Red),
        one("IV-E dot products", "orthogonal([1, 2], [-2, 1])", Green),
        one("IV-E dot products", "orthogonal([1, 2], [3, 4])", Red),
        one("IV-E dot products", "parallel([1, 2], [3, 6])", Green),
        one("IV-E dot products", "parallel([1, 2], [1, 3])", Red),
        one("IV-E dot products", "angle between [1, 0] and [0, 1] = pi/2", Green),
        one("IV-E dot products", "angle between [1, 0] and [0, 1] = pi/3", Red),

        // ----- Unit V: Analytic Geometry -----
        // V-A Parabolas.
        one("V-A parabolas", "vertex of y = (x - 2)^2 - 1 = (2, -1)", Green),
        one("V-A parabolas", "vertex of y = (x - 2)^2 - 1 = (2, 1)", Red),
        one(
            "V-A parabolas",
            "conic y = (x - 2)^2 - 1 -> y = x^2 - 4x + 3",
            Green,
        ),
        one(
            "V-A parabolas",
            "conic y = (x - 2)^2 - 1 -> y = x^2 + 4x + 3",
            Red,
        ),
        gap("V-A parabolas", "focus of y = x^2 = (0, 1/4)", true),
        // V-B Ellipses.
        one(
            "V-B ellipses",
            "conic x^2/9 + y^2/4 = 1 -> 4x^2 + 9y^2 = 36",
            Green,
        ),
        one(
            "V-B ellipses",
            "conic x^2/9 + y^2/4 = 1 -> 9x^2 + 4y^2 = 36",
            Red,
        ),
        one(
            "V-B ellipses",
            "center of (x - 2)^2/9 + (y + 1)^2/4 = 1 = (2, -1)",
            Green,
        ),
        one(
            "V-B ellipses",
            "center of (x - 2)^2/9 + (y + 1)^2/4 = 1 = (-2, 1)",
            Red,
        ),
        gap(
            "V-B ellipses",
            "vertices of x^2/9 + y^2/4 = 1 = (3, 0) and (-3, 0)",
            true,
        ),
        // V-C Hyperbolas.
        one(
            "V-C hyperbolas",
            "conic x^2/4 - y^2/9 = 1 -> 9x^2 - 4y^2 = 36",
            Green,
        ),
        one(
            "V-C hyperbolas",
            "conic x^2/4 - y^2/9 = 1 -> 4x^2 - 9y^2 = 36",
            Red,
        ),
        one("V-C hyperbolas", "center of x^2/4 - y^2/9 = 1 = (0, 0)", Green),
        // V-D General conics and rotation of axes.
        one(
            "V-D general conics",
            "conic x^2 + 4xy + y^2 = 1 -> x^2 + 4xy + y^2 = 1",
            Green,
        ),
        gap(
            "V-D general conics",
            "angle of rotation for x^2 + 4xy + y^2 = 1 = pi/4",
            true,
        ),
        // V-E Parametric equations.
        one(
            "V-E parametric",
            "parametric x = t + 1, y = t^2 -> y = (x - 1)^2",
            Green,
        ),
        one(
            "V-E parametric",
            "parametric x = 2*cos(t), y = 3*sin(t) -> x^2/4 + y^2/9 = 1",
            Green,
        ),
        one(
            "V-E parametric",
            "parametric x = t + 1, y = t^2 -> y = x^2 + 1",
            Red,
        ),
        // V-F Plane curves.
        one(
            "V-F plane curves",
            "parametric x = sec(t), y = tan(t) -> x^2 - y^2 = 1",
            Green,
        ),
        one(
            "V-F plane curves",
            "parametric x = cos(t), y = sin(t) -> x^2 + y^2 = 1",
            Green,
        ),
    ]
}

/// One line's state as the coarse class the audit pins.
fn class(state: &Option<LineState>) -> &'static str {
    match state {
        None => "none",
        Some(LineState::Premise) => "premise",
        Some(LineState::Proven | LineState::Recovered) => "green",
        Some(LineState::Wrong { .. } | LineState::Carried { .. }) => "red",
        Some(LineState::Unsupported(_)) => "grey",
        Some(_) => "green",
    }
}

#[test]
fn mat172_grouping_probe() {
    // A derivation is grouped line by line: each step is judged against the
    // latest proved line, a wrong step carries forward, and a later agreeing
    // line recovers. Prose or a blank line ends the group.
    let groups: &[(&str, &str, &str)] = &[
        ("linear correct", "2x + 6 = 14\n2x = 8\nx = 4", "premise green green"),
        (
            "linear wrong middle",
            "2x + 6 = 14\n2x = 20\nx = 10\nx = 4",
            "premise red red green",
        ),
        ("linear prose break", "2x + 6 = 14\nNext divide by 2:\nx = 4", "none none none"),
        ("linear blank break", "2x + 6 = 14\n\nx = 4", "none none none"),
        (
            "trig equation chain",
            "sin(x) = 1/2 for 0 <= x <= 2pi\nx = pi/6\nx = pi/6 or x = 5pi/6",
            "premise grey green",
        ),
        (
            "polar conversion chain",
            "r = 2cos(theta)\nx^2 + y^2 = 2x\nx^2 + y^2 = 2y",
            "premise green red",
        ),
        (
            "parametric chain",
            "parametric x = cos(t), y = sin(t) -> x^2 + y^2 = 1\nx^2 + y^2 = 4",
            "green premise",
        ),
        (
            "triangle chain",
            "law of sines a=4, A=pi/6, B=pi/2 -> b=8\nlaw of cosines a=4, b=8, C=pi/3 -> c=sqrt(48)",
            "green green",
        ),
    ];
    for (name, text, want) in groups {
        let states = checks(text);
        let got: Vec<&str> = states.iter().map(class).collect();
        assert_eq!(
            got.join(" "),
            *want,
            "{name} (box: {:?})",
            text.replace('\n', " / ")
        );
    }
}

#[test]
fn mat172_stress_probe() {
    let mut pinned = 0;
    let mut gaps = 0;
    let mut lines = Vec::new();
    for case in cases() {
        let got = verdict_of(&case.text, case.line);
        if let Some(want) = case.expect {
            pinned += 1;
            assert_eq!(
                got,
                want,
                "{}: {} (box: {:?})",
                case.section,
                case.step,
                case.text.replace('\n', " / ")
            );
        } else if let Some(truth) = case.truth {
            gaps += 1;
            if truth {
                assert!(
                    matches!(got, Green | Yellow | Grey),
                    "a true claim must never be red: {} (box: {:?})",
                    case.step,
                    case.text.replace('\n', " / ")
                );
            } else {
                assert!(
                    matches!(got, Red | Grey),
                    "a wrong claim must never be green or yellow: {} (box: {:?})",
                    case.step,
                    case.text.replace('\n', " / ")
                );
            }
        }
        lines.push(format!(
            "{:5} {:28} {}",
            got.word(),
            case.section,
            case.step
        ));
    }
    for line in &lines {
        println!("{line}");
    }
    println!("{pinned} pinned cases, {gaps} soundness-only (unsupported) cases");
}
