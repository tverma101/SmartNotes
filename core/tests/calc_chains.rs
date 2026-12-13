//! One value carried down a page by equals signs: bare question lines
//! with `= ...` continuations, several equals signs in one line,
//! operators on both sides, evaluation brackets, L'Hôpital steps and
//! worked u-substitution. The question line is context, never marked
//! right; each continuation is judged against the question, so a wrong
//! line does not turn later correct lines red.

use smartnotes::check::{check, check_with_deps, LineState};
use smartnotes::words::checks as typed_checks;

fn states(lines: &[&str]) -> Vec<LineState> {
    check(lines).lines
}

fn proven(state: &LineState) -> bool {
    matches!(state, LineState::Proven)
}

fn wrong(state: &LineState) -> bool {
    matches!(state, LineState::Wrong { .. })
}

fn grey(state: &LineState) -> bool {
    matches!(state, LineState::Unsupported(_))
}

fn premise(state: &LineState) -> bool {
    matches!(state, LineState::Premise)
}

/// The handwritten derivation and the typed box judge chain lines the
/// same (a typed premise may come back as no claim at all).
fn typed_agrees(lines: &[&str]) {
    let handwritten = states(lines);
    let typed = typed_checks(&lines.join("\n"));
    assert_eq!(typed.len(), lines.len(), "{lines:?}");
    for (line, (_, (written, typed))) in lines.iter().zip(handwritten.iter().zip(typed.iter())).enumerate() {
        let same = matches!(
            (written, typed),
            (LineState::Premise, None | Some(LineState::Premise))
                | (LineState::Proven, Some(LineState::Proven))
                | (LineState::Wrong { .. }, Some(LineState::Wrong { .. }))
                | (LineState::Recovered, Some(LineState::Recovered))
                | (LineState::Carried { .. }, Some(LineState::Carried { .. }))
                | (LineState::Unsupported(_), Some(LineState::Unsupported(_)))
        );
        assert!(same, "typed line {line} disagrees: {written:?} vs {typed:?} in {lines:?}");
    }
}

#[test]
fn a_limit_question_carries_down_the_page() {
    let lines = states(&[
        "lim_{x->3} (x^2-9)/(x-3)",
        "= lim_{x->3} (x+3)",
        "= 6",
    ]);
    assert!(premise(&lines[0]), "{lines:?}");
    assert!(proven(&lines[1]) && proven(&lines[2]), "{lines:?}");
    // The functions differ at 3; the limits still agree.
    let lines = states(&["lim_{x->3} (x^2-9)/(x-3)", "= lim_{x->3} (x+4)"]);
    assert!(wrong(&lines[1]), "{lines:?}");
    let lines = states(&["lim_{x->3} (x^2-9)/(x-3)", "= 7"]);
    assert!(wrong(&lines[1]), "{lines:?}");
    typed_agrees(&["lim_{x->3} (x^2-9)/(x-3)", "= lim_{x->3} (x+3)", "= 6"]);
}

#[test]
fn a_derivative_question_carries_down_the_page() {
    assert!(proven(&states(&["d/dx (x^2 + 3x)", "= 2x + 3"])[1]));
    assert!(wrong(&states(&["d/dx (x^2 + 3x)", "= 2x + 4"])[1]));
    // A wrong continuation does not poison the next correct one.
    let lines = states(&["d/dx (x^2 + 3x)", "= 2x + 4", "= 2x + 3"]);
    assert!(wrong(&lines[1]) && matches!(lines[2], LineState::Recovered), "{lines:?}");
    // A second wrong continuation is carried by the first wrong root.
    let lines = states(&["d/dx (x^2 + 3x)", "= 2x + 4", "= 2x + 5"]);
    assert!(
        wrong(&lines[1]) && matches!(lines[2], LineState::Carried { root: 1, .. }),
        "{lines:?}"
    );
    typed_agrees(&["d/dx (x^2 + 3x)", "= 2x + 4", "= 2x + 3"]);
}

#[test]
fn an_integral_question_carries_down_the_page() {
    let lines = states(&["int (x^2 + 1) dx", "= x^3/3 + x + C"]);
    assert!(premise(&lines[0]) && proven(&lines[1]), "{lines:?}");
    assert!(wrong(&states(&["int (x^2 + 1) dx", "= x^3/3 + 2x + C"])[1]));
    // The continuation verdict matches the single claim's verdict: the
    // lane proves a named antiderivative (family: false) exactly as it
    // proves the `+ C` family.
    assert!(matches!(
        states(&["int (x^2 + 1) dx = x^3/3 + x"])[0],
        LineState::Integral { family: false, .. }
    ));
    assert!(matches!(
        states(&["int (x^2 + 1) dx = x^3/3 + x + C"])[0],
        LineState::Integral { family: true, .. }
    ));
    typed_agrees(&["int (x^2 + 1) dx", "= x^3/3 + x + C"]);
}

#[test]
fn a_definite_integral_evaluates_its_brackets() {
    for eval in ["[x^3/3]_0^2", "x^3/3|_0^2", "[(x^3)/(3)]_0^2", "(x^3)/(3)|_0^2"] {
        let cont = format!("= {eval}");
        let lines = states(&["int_0^2 x^2 dx", &cont, "= 8/3"]);
        assert!(proven(&lines[1]) && proven(&lines[2]), "{eval}: {lines:?}");
    }
    // Wrong bounds, and a wrong antiderivative inside the brackets.
    assert!(wrong(&states(&["int_0^2 x^2 dx", "= [x^3/3]_0^3"])[1]));
    assert!(wrong(&states(&["int_0^2 x^2 dx", "= x^2|_0^2"])[1]));
    assert!(wrong(&states(&["int_0^2 x^2 dx", "= [x^3/3 + x]_0^2"])[1]));
    let lines = states(&[
        "int_0^2 x^2 dx",
        "= [x^3/3]_0^2",
        "= 8/3 - 0",
        "= 8/3",
    ]);
    assert!(lines[1..].iter().all(proven), "{lines:?}");
    typed_agrees(&["int_0^2 x^2 dx", "= [x^3/3]_0^2", "= 8/3"]);
}

#[test]
fn plain_algebra_and_arithmetic_carry_too() {
    let lines = states(&["(x+1)^2 - 1", "= x^2 + 2x + 1 - 1", "= x^2 + 2x"]);
    assert!(premise(&lines[0]) && proven(&lines[1]) && proven(&lines[2]), "{lines:?}");
    assert!(wrong(&states(&["(x+1)^2 - 1", "= x^2 + 2x + 2"])[1]));
    let lines = states(&["3 + 4*2", "= 11"]);
    assert!(premise(&lines[0]) && proven(&lines[1]), "{lines:?}");
    assert!(wrong(&states(&["3 + 4*2", "= 12"])[1]));
}

#[test]
fn several_equals_signs_in_one_line_judge_every_link() {
    assert!(proven(&states(&["lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1"])[0]));
    assert!(proven(&states(&["int_0^2 x^2 dx = 8/3 - 0 = 8/3"])[0]));
    // One false link is red, even when the ends agree.
    assert!(wrong(&states(&["int_0^2 x^2 dx = 8/3 - 1 = 5/3"])[0]));
    assert!(wrong(&states(&["lim_{x->0} sin(x)/x = lim_{x->0} sin(x)/1 = 1"])[0]));
    // An unprovable link is grey, never green, when nothing is proved false.
    assert!(grey(&states(&["lim_{x->0} x sin(1/x) = 0 = 0"])[0]));
    typed_agrees(&["lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1"]);
}

#[test]
fn operators_on_both_sides_split_and_pull_out() {
    let lines = states(&[
        "d/dx (x^2 + 3x) = d/dx (x^2) + d/dx (3x)",
        "= 2x + 3",
    ]);
    assert!(proven(&lines[0]) && proven(&lines[1]), "{lines:?}");
    // The split is judged against the whole left side, not its neighbour.
    let lines = states(&[
        "d/dx (x^2 + 3x) = d/dx (x^2) + d/dx (x)",
        "= 2x + 3",
    ]);
    assert!(wrong(&lines[0]) && matches!(lines[1], LineState::Recovered), "{lines:?}");
    // A constant multiple pulls out of a derivative.
    assert!(proven(&states(&["d/dx (3x^2) = 3 d/dx (x^2)", "= 6x"])[0]));
    assert!(proven(&states(&["d/dx (3x^2) = 3 d/dx (x^2)", "= 6x"])[1]));
    // Integral against integral with the same bounds.
    assert!(proven(&states(&["int_0^2 x^2 dx = int_0^2 (x^2 + 0) dx"])[0]));
    assert!(wrong(&states(&["int_0^2 x^2 dx = int_0^3 x^2 dx"])[0]));
}

#[test]
fn lhopital_steps_need_both_limits_exactly_known() {
    assert!(proven(&states(&["lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1"])[0]));
    assert!(proven(&states(&["lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1"])[0]));
    // Either limit beyond the lane leaves the step grey.
    assert!(grey(&states(&["lim_{x->inf} ln(x)/x = lim_{x->inf} (1/x)/1 = 0"])[0]));
    assert!(grey(&states(&["lim_{x->0} x sin(1/x)", "= 0"])[1]));
}

#[test]
fn worked_u_substitution_is_judged_line_by_line() {
    let lines = states(&[
        "u = x^2 + 1",
        "du = 2x dx",
        "int 2x (x^2+1)^3 dx = int u^3 du",
        "= u^4/4 + C",
        "= (x^2+1)^4/4 + C",
    ]);
    assert!(premise(&lines[0]), "{lines:?}");
    assert!(lines[1..].iter().all(proven), "{lines:?}");
    typed_agrees(&[
        "u = x^2 + 1",
        "du = 2x dx",
        "int 2x (x^2+1)^3 dx = int u^3 du",
        "= u^4/4 + C",
    ]);
}

#[test]
fn u_substitution_judges_du_against_u_and_tracks_bounds() {
    // `du` is judged against its definition.
    let lines = states(&["u = x^2 + 1", "du = 3x dx"]);
    assert!(wrong(&lines[1]), "{lines:?}");
    // A wrong integrand under the substitution is red.
    let lines = states(&[
        "u = x^2 + 1",
        "du = 2x dx",
        "int 2x (x^2+1)^3 dx = int u^2 du",
    ]);
    assert!(wrong(&lines[2]), "{lines:?}");
    // Definite bounds change with the substitution.
    let lines = states(&[
        "u = x^2",
        "du = 2x dx",
        "int_0^2 2x (x^2)^3 dx = int_0^4 u^3 du",
        "= 64",
    ]);
    assert!(lines[2..].iter().all(proven), "{lines:?}");
    let lines = states(&[
        "u = x^2",
        "du = 2x dx",
        "int_0^2 2x (x^2)^3 dx = int_0^2 u^3 du",
    ]);
    assert!(wrong(&lines[2]), "{lines:?}");
    // A constant pulls out of the substituted integral.
    let lines = states(&[
        "u = x^2 + 1",
        "du = 2x dx",
        "int x (x^2+1)^3 dx = (1/2) int u^3 du",
        "= (1/8)(x^2+1)^4 + C",
    ]);
    assert!(lines[2..].iter().all(proven), "{lines:?}");
}

#[test]
fn a_wrong_definition_is_not_hidden_by_the_cache() {
    // The same written step under two definitions in one process: the
    // verdict must follow the definition standing in its own box.
    let right = states(&[
        "u = x^2 + 1",
        "du = 2x dx",
        "int 2x (x^2+1)^3 dx = int u^3 du",
    ]);
    let wrong_def = states(&[
        "u = x^2 + 2",
        "du = 2x dx",
        "int 2x (x^2+1)^3 dx = int u^3 du",
    ]);
    assert!(proven(&right[2]) && wrong(&wrong_def[2]), "{right:?} / {wrong_def:?}");
    // And the first box still reads green afterwards.
    assert!(proven(&states(&[
        "u = x^2 + 1",
        "du = 2x dx",
        "int 2x (x^2+1)^3 dx = int u^3 du",
    ])[2]));
}

#[test]
fn a_continuation_without_a_question_stays_grey() {
    assert!(grey(&states(&["= 6"])[0]));
    // An unrelated line in between ends the chain.
    let lines = states(&["d/dx (x^2 + 3x)", "2x+6=14", "= 2x + 3"]);
    assert!(grey(&lines[2]), "{lines:?}");
}

#[test]
fn chain_verdicts_list_the_lines_they_depend_on() {
    let (_, deps) = check_with_deps(&["d/dx (x^2 + 3x)", "= 2x + 4"]);
    assert_eq!(deps[1], Some(vec![0]));
    let (_, deps) = check_with_deps(&["u = x^2 + 1", "du = 3x dx"]);
    assert_eq!(deps[1], Some(vec![0]));
    let (_, deps) = check_with_deps(&["d/dx (x^2 + 3x)", "= 2x + 4", "= 2x + 5"]);
    assert_eq!(deps[2], Some(vec![0, 1]));
    // Green lines record no dependency set.
    let (_, deps) = check_with_deps(&["d/dx (x^2 + 3x)", "= 2x + 3"]);
    assert_eq!(deps, vec![None, None]);
}

#[test]
fn hostile_chain_lines_stay_bounded_and_grey() {
    // Very deep nesting: never proven or disproven, never a hang.
    let deep = format!("d/dx {}x{}", "(".repeat(300), ")".repeat(300));
    let lines = states(&[&deep]);
    assert!(!proven(&lines[0]) && !wrong(&lines[0]), "{lines:?}");
    // Very many equals signs in one line.
    let many = vec!["1"; 120].join(" = ");
    let line = format!("d/dx (x^2) = {many}");
    let lines = states(&[&line]);
    assert!(grey(&lines[0]), "{lines:?}");
}
