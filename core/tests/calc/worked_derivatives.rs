//! Derivatives, implicit differentiation and related rates worked out:
//! every step the checker proves, to a finished answer, or nothing.

use smartnotes::check::{check, LineState};
use smartnotes::worked::{instead, rest, Step};

fn lines(page: &[&str]) -> Vec<String> {
    rest(page).into_iter().map(|s| s.line).collect()
}

fn plainly_right(state: &LineState) -> bool {
    !matches!(
        state,
        LineState::Premise
            | LineState::Wrong { .. }
            | LineState::Carried { .. }
            | LineState::Unsupported(_)
            | LineState::TrigDomainOnly { .. }
            | LineState::ImplicitDomainOnly { .. }
    )
}

/// Every step is one the checker proves under the whole page. One that
/// divides by something that can be 0 is right only elsewhere, and has to
/// say so in its own words.
fn all_proved(page: &[&str], steps: &[Step]) {
    let mut whole = page.to_vec();
    whole.extend(steps.iter().map(|s| s.line.as_str()));
    let states = check(&whole).lines;
    assert_eq!(states.len(), whole.len());
    for (state, step) in states[page.len()..].iter().zip(steps) {
        let said = matches!(state, LineState::ImplicitDomainOnly { .. }) && step.why.ends_with(", where that is not 0.");
        assert!(plainly_right(state) || said, "{whole:?} {step:?}: {state:?}");
    }
}

fn proved(page: &[&str]) {
    all_proved(page, &rest(page));
    for step in rest(page) {
        assert!(!step.why.is_empty() && step.why.ends_with('.') && !step.why.contains('!'), "why: {:?}", step.why);
    }
}

#[test]
fn derivatives_are_worked_out_step_by_step() {
    let cases: &[(&[&str], &[&str])] = &[
        (&["d/dx (x^3 + 2x)"], &["d/dx (x^3 + 2x) = d/dx (x^3) + d/dx (2x)", "d/dx (x^3 + 2x) = 3x^2 + 2"]),
        (&["d/dx (x^3 + 2x) ="], &["d/dx (x^3 + 2x) = d/dx (x^3) + d/dx (2x)", "d/dx (x^3 + 2x) = 3x^2 + 2"]),
        (&["d/dx (x^3 - 4)"], &["d/dx (x^3 - 4) = d/dx (x^3) - d/dx (4)", "d/dx (x^3 - 4) = 3x^2"]),
        (&["d/dx (x^4)"], &["d/dx (x^4) = 4x^3"]),
        (&["d/dx (5x^2 - 3x + 7)"], &["d/dx (5x^2 - 3x + 7) = d/dx (5x^2) - d/dx (3x) + d/dx (7)", "d/dx (5x^2 - 3x + 7) = 10x - 3"]),
        (&["d/dx (x^5 - x)"], &["d/dx (x^5 - x) = d/dx (x^5) - d/dx (x)", "d/dx (x^5 - x) = 5x^4 - 1"]),
        (&["d/dx (x^2 sin(x))"], &["d/dx (x^2 sin(x)) = 2x sin(x) + x^2 cos(x)"]),
        (&["d/dx (sin(cos(x)))"], &["d/dx (sin(cos(x))) = cos(cos(x)) * (-sin(x))", "d/dx (sin(cos(x))) = -cos(cos(x)) sin(x)"]),
        (&["d/dx (e^(-x^2))"], &["d/dx (e^(-x^2)) = e^(-x^2) * (-2x)", "d/dx (e^(-x^2)) = -2x e^(-x^2)"]),
        (&["d/dx (e^x sin(x))"], &["d/dx (e^x sin(x)) = e^x sin(x) + e^x cos(x)", "d/dx (e^x sin(x)) = e^x (sin(x) + cos(x))"]),
        (&["d/dx (x/(e^x+1))"], &["d/dx (x/(e^x+1)) = (e^x + 1 - x e^x)/(e^x + 1)^2"]),
        (&["d/dx (x^(1/3))"], &["d/dx (x^(1/3)) = (1/3)x^(-2/3)"]),
        (&["d/dx (x^2 sin(x)) ="], &["d/dx (x^2 sin(x)) = 2x sin(x) + x^2 cos(x)"]),
        (&["d/dx (sin(x)/x)"], &["d/dx (sin(x)/x) = (x cos(x) - sin(x))/x^2"]),
        (&["d/dx (x^2 / (x+1))"], &["d/dx (x^2 / (x+1)) = (2x*(x + 1) - x^2)/(x + 1)^2", "d/dx (x^2 / (x+1)) = (x^2 + 2x)/(x + 1)^2"]),
        (&["d/dx (3x^2)"], &["d/dx (3x^2) = 3 * d/dx (x^2)", "d/dx (3x^2) = 6x"]),
        (&["d/dx (2x)"], &["d/dx (2x) = 2 * d/dx (x)", "d/dx (2x) = 2"]),
        (&["d/dx (7)"], &["d/dx (7) = 0"]),
        (&["d/dx (e^(3x))"], &["d/dx (e^(3x)) = e^(3x) * 3", "d/dx (e^(3x)) = 3e^(3x)"]),
        (&["d/dx (2^x)"], &["d/dx (2^x) = 2^x ln(2)"]),
        (&["d/dx ((x^2+1)^5)"], &["d/dx ((x^2+1)^5) = 5(x^2 + 1)^4 * 2x", "d/dx ((x^2+1)^5) = 10x (x^2 + 1)^4"]),
        (&["d/dx ((x^2+1)^-1)"], &["d/dx ((x^2+1)^-1) = -(x^2 + 1)^(-2) * 2x", "d/dx ((x^2+1)^-1) = -2x/(x^2 + 1)^2"]),
        (&["d/dx (sqrt(x))"], &["d/dx (sqrt(x)) = d/dx (x^(1/2))", "d/dx (sqrt(x)) = 1/(2 sqrt(x))"]),
        (&["d/dx (sqrt(x^2 + 1))"], &["d/dx (sqrt(x^2 + 1)) = d/dx ((x^2 + 1)^(1/2))", "d/dx (sqrt(x^2 + 1)) = 2x/(2 sqrt(x^2 + 1))", "d/dx (sqrt(x^2 + 1)) = x/sqrt(x^2 + 1)"]),
        (&["d/dx (x^(2/3))"], &["d/dx (x^(2/3)) = (2/3)x^(-1/3)"]),
        (&["d/dx (x^(1/2))"], &["d/dx (x^(1/2)) = (1/2)x^(-1/2)"]),
        (&["d/dx (ln(x^2))"], &["d/dx (ln(x^2)) = 2x/x^2", "d/dx (ln(x^2)) = 2/x"]),
        (&["d/dx (ln(x))"], &["d/dx (ln(x)) = 1/x"]),
        (&["d/dx (sin(x^2))"], &["d/dx (sin(x^2)) = cos(x^2) * 2x", "d/dx (sin(x^2)) = 2x cos(x^2)"]),
        (&["d/dx (cos(2x))"], &["d/dx (cos(2x)) = -sin(2x) * 2", "d/dx (cos(2x)) = -2 sin(2x)"]),
        (&["d/dx (cos(x))"], &["d/dx (cos(x)) = -sin(x)"]),
        (&["d/dx (tan(x))"], &["d/dx (tan(x)) = sec(x)^2"]),
        (&["d/dx (tan(2x))"], &["d/dx (tan(2x)) = sec(2x)^2 * 2", "d/dx (tan(2x)) = 2 sec(2x)^2"]),
        (&["d/dx (sec(x))"], &["d/dx (sec(x)) = sec(x) tan(x)"]),
        (&["d/dx (asin(x))"], &["d/dx (asin(x)) = 1/sqrt(1 - x^2)"]),
        (&["d/dx (atan(x))"], &["d/dx (atan(x)) = 1/(1 + x^2)"]),
        (&["d/dx (x^x)"], &["d/dx (x^x) = x^x (ln(x) + 1)"]),
        (&["d/dx (x ln(x))"], &["d/dx (x ln(x)) = ln(x) + x/x", "d/dx (x ln(x)) = ln(x) + 1"]),
        (&["d/dx (x^2 e^x)"], &["d/dx (x^2 e^x) = 2x e^x + x^2 e^x", "d/dx (x^2 e^x) = x e^x (2 + x)"]),
        (&["d/dx (1/x^3)"], &["d/dx (1/x^3) = -3/x^4"]),
        (&["d/dx (x^(5/2))"], &["d/dx (x^(5/2)) = (5/2)x^(3/2)"]),
        (&["d/dx (1/x)"], &["d/dx (1/x) = -1/x^2"]),
        (&["d/dx (3/(x-1))"], &["d/dx (3/(x-1)) = -3/(x - 1)^2"]),
        (&["d/dx (x^2 + sin(x))"], &["d/dx (x^2 + sin(x)) = d/dx (x^2) + d/dx (sin(x))", "d/dx (x^2 + sin(x)) = 2x + cos(x)"]),
    ];
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(from);
        let got = lines(from);
        if got != *want {
            off.push(format!("{from:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn named_derivatives_keep_the_writers_notation() {
    let cases: &[(&[&str], &[&str])] = &[
        (&["f(x) = x^3", "f'(x) ="], &["f'(x) = 3x^2"]),
        (&["f(x) = x^4", "f'(x) ="], &["f'(x) = 4x^3"]),
        (&["g(x) = sin(x)", "g'(x) ="], &["g'(x) = cos(x)"]),
        (&["f(x) = cos(x)", "f'(x) ="], &["f'(x) = -sin(x)"]),
        (&["y = x^2", "dy/dx ="], &["dy/dx = 2x"]),
        (&["y = sin(x)", "y' ="], &["y' = cos(x)"]),
        (&["y = e^(2x)", "y' ="], &["y' = e^(2x) * 2", "y' = 2e^(2x)"]),
        (&["y = x^2 + 1", "dy/dx ="], &["dy/dx = 2x"]),
        (&["f(t) = t^2", "f'(t) ="], &["f'(t) = 2t"]),
        (&["y = x^3", "y'' ="], &["y' = 3x^2", "y'' = 6x"]),
        (&["f(x) = x^3", "f''(x) ="], &["f'(x) = 3x^2", "f''(x) = 6x"]),
        (&["f(x) = x^2", "f'(2) ="], &["f'(x) = 2x", "f'(2) = 2(2)", "f'(2) = 4"]),
        (&["f(x) = 2x^3", "f'(1) ="], &["f'(x) = 6x^2", "f'(1) = 6(1)^2", "f'(1) = 6"]),
        (&["f(x) = x^(2/3)", "f'(x) ="], &["f'(x) = (2/3)x^(-1/3)"]),
        (&["y = e^x sin(x)", "dy/dx ="], &["dy/dx = e^x sin(x) + e^x cos(x)", "dy/dx = e^x (sin(x) + cos(x))"]),
        (&["f(x) = x^2", "tangent at x = 3: y ="], &["f'(3) = 6", "tangent at x = 3: y - 9 = 6(x - 3)", "tangent at x = 3: y = 6x - 9"]),
    ];
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(from);
        let got = lines(from);
        if got != *want {
            off.push(format!("{from:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn implicit_and_related_rates_are_worked_out() {
    let cases: &[(&[&str], &[&str])] = &[
        (&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0"], &["2y dy/dx = -2x", "dy/dx = -x/y"]),
        (&["x^2 + y^2 = 25", "dy/dx ="], &["2x + 2y dy/dx = 0", "2y dy/dx = -2x", "dy/dx = -x/y"]),
        (&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx ="], &["2y dy/dx = -2x", "dy/dx = -x/y"]),
        (&["xy + y = 4", "dy/dx ="], &["y + x dy/dx + dy/dx = 0", "(x + 1) dy/dx = -y", "dy/dx = -y/(x + 1)"]),
        (&["sin(y) = x", "dy/dx ="], &["cos(y) dy/dx = 1", "dy/dx = 1/cos(y)"]),
        (&["x^2 + y^2 = 25", "(3, 4)", "dy/dx ="], &["2x + 2y dy/dx = 0", "6 + 8 dy/dx = 0", "dy/dx = -3/4"]),
        (&["xy = 6", "dy/dx ="], &["y + x dy/dx = 0", "x dy/dx = -y", "dy/dx = -y/x"]),
        (&["x^2 y + y = 4", "dy/dx ="], &["2x y + x^2 dy/dx + dy/dx = 0", "(x^2 + 1) dy/dx = -2x y", "dy/dx = -2x y/(x^2 + 1)"]),
        (&["e^y = x", "dy/dx ="], &["e^y dy/dx = 1", "dy/dx = 1/e^y"]),
        (&["x^3 + y^3 = 6xy", "dy/dx ="], &[
            "3x^2 + 3y^2 dy/dx = 6y + 6x dy/dx",
            "(3y^2 - 6x) dy/dx = 6y - 3x^2",
            "dy/dx = (6y - 3x^2)/(3y^2 - 6x)",
            "dy/dx = (2y - x^2)/(y^2 - 2x)",
        ]),
        (&["y^2 = x", "dy/dx ="], &["2y dy/dx = 1", "dy/dx = 1/(2y)"]),
        (&["x^2 y^2 = 9", "dy/dx ="], &["2x y^2 + 2x^2 y dy/dx = 0", "2x^2 y dy/dx = -2x y^2", "dy/dx = -y/x"]),
        (&["x^2 + y^2 = 4x", "dy/dx ="], &["2x + 2y dy/dx = 4", "2y dy/dx = 4 - 2x", "dy/dx = (4 - 2x)/(2y)", "dy/dx = (2 - x)/y"]),
        (&["sqrt(x) + sqrt(y) = 1", "dy/dx ="], &[
            "1/(2 sqrt(x)) + (1/(2 sqrt(y))) dy/dx = 0",
            "1/(2 sqrt(y)) dy/dx = -1/(2 sqrt(x))",
            "dy/dx = -sqrt(y)/sqrt(x)",
        ]),
        (&["sin(x y) = x", "dy/dx ="], &[
            "cos(x y) (y + x dy/dx) = 1",
            "cos(x y) y + cos(x y) x dy/dx = 1",
            "cos(x y) x dy/dx = 1 - cos(x y) y",
            "dy/dx = (1 - cos(x y) y)/(cos(x y) x)",
        ]),
        (&["cos(x+y) = y", "dy/dx ="], &[
            "-sin(x + y) (1 + dy/dx) = dy/dx",
            "-sin(x + y) - sin(x + y) dy/dx = dy/dx",
            "(sin(x + y) + 1) dy/dx = -sin(x + y)",
            "dy/dx = -sin(x + y)/(sin(x + y) + 1)",
        ]),
        (&["V = (4/3) pi r^3", "dV/dt = 100", "r = 5"], &["dV/dt = 4 pi r^2 dr/dt", "100 = 100 pi dr/dt", "dr/dt = 1/pi"]),
        (&["V = (4/3) pi r^3", "dV/dt = 100", "r = 5", "dV/dt = 4 pi r^2 dr/dt"], &["100 = 100 pi dr/dt", "dr/dt = 1/pi"]),
        (&["V = (4/3) pi r^3", "dV/dt = 100", "r = 5", "100 = 4 pi r^2 dr/dt"], &["100 = 100 pi dr/dt", "dr/dt = 1/pi"]),
        (&["V = (4/3) pi r^3", "dV/dt = 72 pi", "r = 3"], &["dV/dt = 4 pi r^2 dr/dt", "72 pi = 36 pi dr/dt", "dr/dt = 2"]),
        (&["A = pi r^2", "dA/dt = 12 pi", "r = 6"], &["dA/dt = 2 pi r dr/dt", "12 pi = 12 pi dr/dt", "dr/dt = 1"]),
    ];
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(from);
        let got = lines(from);
        if got != *want {
            off.push(format!("{from:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn each_step_says_what_was_done() {
    let whys = |page: &[&str]| -> Vec<String> { rest(page).into_iter().map(|s| s.why).collect() };
    assert_eq!(whys(&["d/dx (x^2 sin(x))"]), ["Product rule with parts x^2 and sin(x)."]);
    assert_eq!(whys(&["d/dx (e^(-x^2))"]), ["Let u = -x^2, du/dx = -2x.", "Put the factors in order."]);
    assert_eq!(whys(&["d/dx ((x+1)/(x^2+1))"])[0], "Quotient rule.");
    assert_eq!(whys(&["d/dx (x^3 + 2x)"]), ["Split the sum.", "Differentiate each part."]);
    assert_eq!(whys(&["d/dx (3x^2)"]), ["Take the constant out.", "Power rule."]);
    assert_eq!(whys(&["d/dx (sqrt(x))"]), ["Write the root as a power.", "Power rule."]);
    assert_eq!(
        whys(&["x^2 + y^2 = 25", "dy/dx ="]),
        ["Differentiate both sides.", "Collect the dy/dx terms.", "Divide both sides by 2y."]
    );
    assert_eq!(
        whys(&["sin(x y) = x", "dy/dx ="]),
        ["Differentiate both sides.", "Multiply out the brackets.", "Collect the dy/dx terms.", "Divide both sides by cos(x y) x, where that is not 0."]
    );
    assert_eq!(
        whys(&["V = (4/3) pi r^3", "dV/dt = 100", "r = 5"])[0],
        "Differentiate both sides with respect to t."
    );
}

#[test]
fn pages_that_ask_nothing_or_cannot_be_proved_give_nothing() {
    let pages: &[&[&str]] = &[
        &["f(x) = x^3"],
        &["y = x^2"],
        &["x^2 + y^2 = 25"],
        &["e^y = x"],
        &["x^3 + y^3 = 6xy"],
        &[""],
        &["hello"],
        &["f(x) = x^2", "tangent at x = 3: y = 6x - 9"],
        &["d/dx (x^3)", "3x^2"],
        &["f(x) = x^2", "f'(x) = 2x"],
        &["d/dx (x^2 + y^2)"],
        &["d/dx (x^2)", "d^2y/dx^2 ="],
    ];
    for page in pages {
        assert!(lines(page).is_empty(), "{page:?}: {:?}", lines(page));
    }
}

#[test]
fn a_wrong_step_is_worked_out_instead() {
    let cases: &[(&[&str], &str, &[&str])] = &[
        (&["f(x) = x^2"], "f'(x) = 2x + 1", &["f'(x) = 2x"]),
        (&["y = x^3"], "dy/dx = 2x^2", &["dy/dx = 3x^2"]),
        (&["d/dx (x^2)"], "d/dx (x^2) = x", &["d/dx (x^2) = 2x"]),
        (&["y = x^2"], "dy/dx = 3x", &["dy/dx = 2x"]),
        (&["f(x) = x^3"], "f'(x) = 3x", &["f'(x) = 3x^2"]),
        (&["d/dx (sin(x))"], "d/dx (sin(x)) = sin(x)", &["d/dx (sin(x)) = cos(x)"]),
        (&["f(x) = x^2", "tangent at x = 3:"], "y = 3x - 1", &["f'(3) = 6", "tangent at x = 3: y - 9 = 6(x - 3)", "tangent at x = 3: y = 6x - 9"]),
        (&["x^2 + y^2 = 25"], "dy/dx = 2x", &["2x + 2y dy/dx = 0", "2y dy/dx = -2x", "dy/dx = -x/y"]),
        (&["x^2 + y^2 = 25"], "2x + 2y = 0", &["2x + 2y dy/dx = 0", "2y dy/dx = -2x", "dy/dx = -x/y"]),
        (&["x^2 + y^2 = 25", "2x + 2y dy/dx = 0"], "dy/dx = x/y", &["2y dy/dx = -2x", "dy/dx = -x/y"]),
        (&["V = (4/3) pi r^3", "dV/dt = 100", "r = 5"], "dr/dt = 24", &["dV/dt = 4 pi r^2 dr/dt", "100 = 100 pi dr/dt", "dr/dt = 1/pi"]),
    ];
    for (page, wrong, want) in cases {
        let steps = instead(page, wrong);
        let got: Vec<&str> = steps.iter().map(|s| s.line.as_str()).collect();
        assert_eq!(&got, want, "{page:?} wrong={wrong:?}");
        all_proved(page, &steps);
    }
    assert!(instead(&["x^2 + y^2 = 25"], "x + y = 5").is_empty(), "no derivative was attempted");
}

#[test]
fn odd_input_never_panics() {
    let brackets = "(".repeat(400);
    let huge = "170141183460469231731687303715884105727";
    let large = "70000000000000000000000000000000000001";
    let indefinite = format!("int 1/(x^2 + {huge}) dx");
    let definite = format!("int_0^1 1/(x^2 + {huge}) dx = 0");
    let curve = format!("f(x) = ({large}/4)x^2 + ({large}/3)x");
    let _ = check(&[definite.as_str()]);
    let pages: Vec<Vec<&str>> = vec![
        vec![brackets.as_str()],
        vec!["d/dx ("],
        vec!["π² + θ³ = √2"],
        vec!["d/dx (x^999999999999999999999)"],
        vec!["\u{1f600} = \u{1f600}"],
        vec!["x^2 + y^2 = 25", "dy/dx ="],
        vec![indefinite.as_str()],
        vec![curve.as_str(), "f'(x) = 0"],
    ];
    for page in &pages {
        let _ = rest(page);
        let _ = instead(page, "dy/dx = 0");
    }
    assert!(lines(&["\u{1f600} = \u{1f600}"]).is_empty());
}

/// The string literals in a slice of source, in order, each with
/// whether a `, true` or `, false` follows it: in `one.rs` that
/// marks a case's topic word.
fn string_literals(region: &str) -> Vec<(String, bool)> {
    let chars: Vec<char> = region.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '"' {
            let mut text = String::new();
            i += 1;
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    text.push(chars[i + 1]);
                    i += 2;
                } else {
                    text.push(chars[i]);
                    i += 1;
                }
            }
            i += 1;
            let tail: String = chars[i..].iter().take(8).collect();
            let is_topic = tail.trim_start().starts_with(", true") || tail.trim_start().starts_with(", false");
            out.push((text, is_topic));
        } else {
            i += 1;
        }
    }
    out
}

/// From a marker to the end of its table.
fn table_region<'a>(source: &'a str, marker: &str) -> &'a str {
    let start = source.find(marker).unwrap_or_else(|| panic!("{marker} not found"));
    let rest = &source[start..];
    let end = rest.find("\n];").unwrap_or_else(|| panic!("{marker} never ends"));
    &rest[..end]
}

fn source_of(name: &str) -> String {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/calc/");
    std::fs::read_to_string(format!("{path}{name}")).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// Every derivative, implicit and related-rates page in `one.rs` and
/// `pages.rs`, cut after each line: whatever is shown must be proved.
#[test]
fn every_cut_of_the_calculus_pages_shows_only_proved_steps() {
    let mut pages: Vec<Vec<String>> = Vec::new();
    let one = source_of("one.rs");
    let mut topic = String::new();
    let mut current: Vec<String> = Vec::new();
    for (literal, is_topic) in string_literals(table_region(&one, "const CASES")) {
        if is_topic {
            if matches!(topic.as_str(), "der" | "impl" | "diff") && !current.is_empty() {
                pages.push(std::mem::take(&mut current));
            } else {
                current.clear();
            }
            topic = literal;
        } else if matches!(topic.as_str(), "der" | "impl" | "diff") {
            current.push(literal);
        }
    }
    if matches!(topic.as_str(), "der" | "impl" | "diff") && !current.is_empty() {
        pages.push(current);
    }
    let pages_src = source_of("pages.rs");
    let literals = string_literals(table_region(&pages_src, "const PAGES"));
    assert!(literals.len() >= 100, "pages.rs table not read: {} literals", literals.len());
    for pair in literals.chunks(2) {
        if pair.len() < 2 {
            break;
        }
        let page: Vec<String> = pair[1].0.split(';').map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
        let asks = page.iter().any(|line| {
            line.contains("d/d")
                || line.to_ascii_lowercase().contains("tangent")
                || line.contains("f'(")
                || line.contains("y'")
                || line.contains("g'(")
                || line.contains("h'(")
        });
        if asks && !page.is_empty() {
            pages.push(page);
        }
    }
    assert!(!pages.is_empty(), "the sweep found no calculus pages");
    let mut cuts = 0usize;
    let mut finished = 0usize;
    let mut unfinished: Vec<String> = Vec::new();
    for page in &pages {
        let refs: Vec<&str> = page.iter().map(String::as_str).collect();
        for cut in 1..=refs.len() {
            let head = &refs[..cut];
            let steps = rest(head);
            cuts += 1;
            if steps.is_empty() {
                if cut == refs.len() {
                    unfinished.push(format!("{head:?}"));
                }
                continue;
            }
            finished += 1;
            all_proved(head, &steps);
        }
    }
    println!("sweep: {finished} of {cuts} cuts finished across {} pages", pages.len());
    for page in &unfinished {
        println!("sweep cannot finish: {page}");
    }
    assert!(finished >= 25, "only {finished} of {cuts} cuts could be finished");
}

#[test]
fn textbook_pages_unfold_into_steps() {
    let cases: &[(&[&str], &[&str])] = &[
        (&["d/dx |x|"], &["d/dx |x| = x/|x|"]),
        (&["d/dx int_0^x t^2 dt"], &["d/dx int_0^x t^2 dt = x^2"]),
        (&["d/dx int_0^(x^2) sin(t) dt"], &[
            "d/dx int_0^(x^2) sin(t) dt = sin(x^2) * 2x",
            "d/dx int_0^(x^2) sin(t) dt = 2x sin(x^2)",
        ]),
        (&["d^2/dx^2 x^4"], &["d/dx (x^4) = 4x^3", "d/dx (4x^3) = 12x^2"]),
        (&["d^2/dx^2 sin(x)"], &["d/dx (sin(x)) = cos(x)", "d/dx (cos(x)) = -sin(x)"]),
        (&["f(x) = x^2+1", "f(3)"], &["f(3) = 3^2 + 1", "f(3) = 10"]),
        (&["f(x) = x^3-3x", "f'(x) = 0"], &[
            "3x^2 - 3 = 0",
            "x^2 - 1 = 0",
            "(x - 1)(x + 1) = 0",
            "x = 1 or x = -1",
            "f(1) = -2",
            "f(-1) = 2",
        ]),
        (&["f(x) = x^3-3x", "f'(x) = 0", "second derivative test"], &[
            "f'(x) = 3x^2 - 3",
            "3x^2 - 3 = 0",
            "x^2 - 1 = 0",
            "(x - 1)(x + 1) = 0",
            "x = 1 or x = -1",
            "f(1) = -2",
            "f''(1) = 6",
            "f(-1) = 2",
            "f''(-1) = -6",
        ]),
        (&["f(x) = x^2", "x = 1"], &["f'(1) = 2", "y - 1 = 2(x - 1)", "y = 2x - 1"]),
        (&["d/dx sin(x)^2"], &["d/dx sin(x)^2 = 2 sin(x) cos(x)"]),
        (&["d/dx sin(3x + 1)"], &[
            "d/dx sin(3x + 1) = cos(3x + 1) * 3",
            "d/dx sin(3x + 1) = 3 cos(3x + 1)",
        ]),
        (&["d/dx (cos(x)/(sin(x)))"], &[
            "d/dx (cos(x)/(sin(x))) = (-sin(x)*sin(x) - cos(x)*cos(x))/sin(x)^2",
            "d/dx (cos(x)/(sin(x))) = -1/sin(x)^2",
        ]),
    ];
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(from);
        let got = lines(from);
        if got != *want {
            off.push(format!("{from:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn applied_derivative_questions_are_worked_out() {
    let cases: &[(&[&str], &[&str])] = &[
        // Related rates with a bare ask, with and without values.
        (&["V = (4/3) pi r^3", "dV/dt"], &["dV/dt = 4 pi r^2 dr/dt"]),
        (
            &["V = (4/3) pi r^3", "r = 3", "dr/dt = 2", "dV/dt"],
            &["dV/dt = 4 pi r^2 dr/dt", "dV/dt = 72 pi"],
        ),
        (&["A = pi r^2", "dA/dt"], &["dA/dt = 2 pi r dr/dt"]),
        (
            &["x^2 + y^2 = 25", "x = 3", "y = 4", "dx/dt = 2", "dy/dt"],
            &["2x dx/dt + 2y dy/dt = 0", "12 + 8 dy/dt = 0", "8 dy/dt = -12", "dy/dt = -3/2"],
        ),
        (&["V = (1/3) pi r^2 h", "dV/dt"], &["dV/dt = 2/3 pi r dr/dt h + 1/3 pi r^2 dh/dt"]),
        (
            &["x^2 + y^2 = 100", "y = 6", "x = 8", "dx/dt = -2", "dy/dt"],
            &["2x dx/dt + 2y dy/dt = 0", "-32 + 12 dy/dt = 0", "12 dy/dt = 32", "dy/dt = 8/3"],
        ),
        (&["S = 4 pi r^2", "dS/dt"], &["dS/dt = 8 pi r dr/dt"]),
        // The derivative at a point.
        (&["f(x) = ln(x)", "f'(1)"], &["f'(x) = 1/x", "f'(1) = 1/1", "f'(1) = 1"]),
        (&["f(x) = sqrt(x)", "f'(4)"], &["f'(x) = 1/(2 sqrt(x))", "f'(4) = 1/(2 sqrt(4))", "f'(4) = 1/4"]),
        (&["y = x^2", "x = 3", "dy/dx"], &["dy/dx = 2(3)", "dy/dx = 6"]),
        (&["f(x) = 1/x", "f'(2)"], &["f'(x) = -1/x^2", "f'(2) = -1/2^2", "f'(2) = -1/4"]),
        (&["f(x) = sin(x)", "f'(0)"], &["f'(x) = cos(x)", "f'(0) = cos(0)", "f'(0) = 1"]),
        (&["f(x) = x e^x", "f'(0)"], &["f'(x) = e^x (1 + x)", "f'(0) = e^(0) (1 + 0)", "f'(0) = 1"]),
        // Critical points beyond cubics, and extremes on a closed interval.
        (
            &["f(x) = x^4 - 2x^2", "f'(x) = 0"],
            &["4x^3 - 4x = 0", "x^3 - x = 0", "(x - 1) x (x + 1) = 0", "x = 1 or x = 0 or x = -1", "f(1) = -1", "f(0) = 0", "f(-1) = -1"],
        ),
        (
            &["f(x) = x + 1/x", "f'(x) = 0"],
            &["1 - 1/x^2 = 0", "(x^2 - 1)/x^2 = 0", "(x - 1) (x + 1)/x^2 = 0", "x = 1 or x = -1", "f(1) = 2", "f(-1) = -2"],
        ),
        (&["f(x) = x e^(-x)", "f'(x) = 0"], &["e^(-x) (1 - x) = 0", "x = 1"]),
        (
            &["f(x) = x^3 - 3x", "[0, 3]"],
            &[
                "f'(x) = 3x^2 - 3",
                "3x^2 - 3 = 0",
                "x^2 - 1 = 0",
                "(x - 1)(x + 1) = 0",
                "x = 1 or x = -1",
                "f(1) = -2",
                "f(0) = 0",
                "f(3) = 18",
                "x^3 - 3x on [0, 3] has maximum 18 at x = 3",
                "x^3 - 3x on [0, 3] has minimum -2 at x = 1",
            ],
        ),
        (
            &["f(x) = x^2 - 4x", "on [-1, 5]"],
            &[
                "f'(x) = 2x - 4",
                "2x - 4 = 0",
                "x - 2 = 0",
                "x = 2",
                "f(2) = -4",
                "f(-1) = 5",
                "f(5) = 5",
                "x^2 - 4x on [-1, 5] has maximum 5 at x = -1",
                "x^2 - 4x on [-1, 5] has minimum -4 at x = 2",
            ],
        ),
        // Inflection points.
        (
            &["f(x) = x^3 - 3x^2", "f''(x) = 0"],
            &["f'(x) = 3x^2 - 6x", "f''(x) = 6x - 6", "6x - 6 = 0", "x - 1 = 0", "x = 1", "f(1) = -2"],
        ),
        (
            &["f(x) = x^4 - 6x^2", "f''(x) = 0"],
            &["f'(x) = 4x^3 - 12x", "f''(x) = 12x^2 - 12", "12x^2 - 12 = 0", "x^2 - 1 = 0", "(x - 1)(x + 1) = 0", "x = 1 or x = -1", "f(1) = -5", "f(-1) = -5"],
        ),
        // Optimisation.
        (
            &["A = x (20 - x)", "dA/dx = 0"],
            &["-2x + 20 = 0", "-x + 10 = 0", "x = 10", "A(10) = 100"],
        ),
        (
            &["x + y = 20", "A = x y"],
            &["y = 20 - x", "A = x (20 - x)", "dA/dx = 20 - 2x", "20 - 2x = 0", "x = 10", "A(10) = 100"],
        ),
        (&["s + t = 12", "B = s t"], &["t = 12 - s", "B = s (12 - s)", "dB/ds = 12 - 2s"]),
        (&["P = 2x + 2y", "A = x y"], &[]),
        // Linear approximation and the mean value theorem.
        (
            &["f(x) = sqrt(x)", "a = 4", "L(x)"],
            &["f(4) = 2", "f'(x) = 1/(2 sqrt(x))", "f'(4) = 1/4", "L(x) = 2 + (1/4)(x - 4)"],
        ),
        (
            &["f(x) = 1/x", "a = 1", "L(x)"],
            &["f(1) = 1", "f'(x) = -1/x^2", "f'(1) = -1", "L(x) = 1 - 1(x - 1)"],
        ),
        (
            &["f(x) = x^2", "[0, 2]", "f'(c)"],
            &["f(2) = 4", "f(0) = 0", "(f(2) - f(0))/(2 - 0) = 2", "f'(c) = (f(2) - f(0))/(2 - 0)", "2c = 2", "c = 1"],
        ),
        // Logarithmic differentiation.
        (&["d/dx (x^x)"], &["d/dx (x^x) = x^x (ln(x) + 1)"]),
        (
            &["y = x^sin(x)", "dy/dx ="],
            &["ln(y) = sin(x) ln(x)", "y'/y = cos(x) ln(x) + sin(x)/x", "dy/dx = x^(sin(x)) (cos(x) ln(x) + sin(x)/x)"],
        ),
        (&["d/dx ((x^2 + 1)^x)"], &["d/dx ((x^2 + 1)^x) = (x^2 + 1)^x (ln(x^2 + 1) + 2x^2/(x^2 + 1))"]),
        (&["d/dx (x^sin(x))"], &[]),
        // Implicit differentiation, with and without a point.
        (
            &["xy = 1", "dy/dx ="],
            &["y + x dy/dx = 0", "x dy/dx = -y", "dy/dx = -y/x"],
        ),
        (
            &["x^2 + xy + y^2 = 7", "dy/dx ="],
            &["2x + y + x dy/dx + 2y dy/dx = 0", "(x + 2y) dy/dx = -(2x + y)", "dy/dx = -(2x + y)/(x + 2y)"],
        ),
        (&["sin(y) = x", "dy/dx ="], &["cos(y) dy/dx = 1", "dy/dx = 1/cos(y)"]),
        (
            &["x^3 + y^3 = 6xy", "dy/dx ="],
            &[
                "3x^2 + 3y^2 dy/dx = 6y + 6x dy/dx",
                "(3y^2 - 6x) dy/dx = 6y - 3x^2",
                "dy/dx = (6y - 3x^2)/(3y^2 - 6x)",
                "dy/dx = (2y - x^2)/(y^2 - 2x)",
            ],
        ),
        (
            &["e^y = xy", "dy/dx ="],
            &["e^y dy/dx = y + x dy/dx", "(e^y - x) dy/dx = y", "dy/dx = y/(e^y - x)"],
        ),
        (
            &["x^2 + y^2 = 25", "x = 3", "y = 4", "dy/dx ="],
            &["2x + 2y dy/dx = 0", "6 + 8 dy/dx = 0", "dy/dx = -3/4"],
        ),
        (
            &["x^2 - y^2 = 1", "dy/dx ="],
            &["2x - 2y dy/dx = 0", "2y dy/dx = 2x", "dy/dx = x/y"],
        ),
        (
            &["sin(x + y) = 1", "dy/dx ="],
            &["cos(x + y) (1 + dy/dx) = 0", "cos(x + y) + cos(x + y) dy/dx = 0", "cos(x + y) dy/dx = -cos(x + y)", "dy/dx = -1"],
        ),
        // Finals written the textbook way.
        (
            &["d/dx (x/(x^2 + 1))"],
            &["d/dx (x/(x^2 + 1)) = (x^2 + 1 - 2x*x)/(x^2 + 1)^2", "d/dx (x/(x^2 + 1)) = (1 - x^2)/(x^2 + 1)^2"],
        ),
        (&["d/dx (sin(x)/x^2)"], &["d/dx (sin(x)/x^2) = (x cos(x) - 2 sin(x))/x^3"]),
        (
            &["d/dx (e^x/(x + 1))"],
            &["d/dx (e^x/(x + 1)) = (e^x*(x + 1) - e^x)/(x + 1)^2", "d/dx (e^x/(x + 1)) = x e^x/(x + 1)^2"],
        ),
        (
            &["d/dx ((2x + 1)^3 (x - 1)^2)"],
            &[
                "d/dx ((2x + 1)^3 (x - 1)^2) = 6(2x + 1)^2 (x - 1)^2 + 2(2x + 1)^3 (x - 1)",
                "d/dx ((2x + 1)^3 (x - 1)^2) = 2(2x + 1)^2 (x - 1) (5x - 2)",
            ],
        ),
        // More related rates with other letters.
        (
            &["V = (4/3) pi r^3", "dV/dt = 100 pi", "r = 5", "dr/dt"],
            &["dV/dt = 4 pi r^2 dr/dt", "100 pi = 100 pi dr/dt", "dr/dt = 1"],
        ),
        (
            &["V = l w h", "dl/dt = 1", "dw/dt = 2", "dh/dt = 3", "l = 2", "w = 3", "h = 4", "dV/dt"],
            &["dV/dt = (dl/dt w + l dw/dt) h + l w dh/dt", "dV/dt = 46"],
        ),
        (
            &["h^2 + s^2 = 25", "dh/dt = 1", "h = 3", "s = 4", "ds/dt"],
            &["2h dh/dt + 2s ds/dt = 0", "6 + 8 ds/dt = 0", "8 ds/dt = -6", "ds/dt = -3/4"],
        ),
    ];
    let mut off = Vec::new();
    for (from, want) in cases {
        proved(from);
        let got = lines(from);
        if got != *want {
            off.push(format!("{from:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}
