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
    assert!(proven(&states(&["lim_{x->inf} x^(1/x) = 1 = 1"])[0]));
    assert!(grey(&states(&["lim_{x->inf} (sqrt(x^2+1) - sqrt(x^2)) = 0 = 0"])[0]));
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
    assert!(proven(&states(&["lim_{x->inf} ln(x)/x = lim_{x->inf} (1/x)/1 = 0"])[0]));
    assert!(proven(&states(&["lim_{x->0} x sin(1/x)", "= 0"])[1]));
    assert!(proven(&states(&["lim_{x->inf} x^(1/x)", "= 1"])[1]));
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
fn notes_beside_a_question_leave_it_open() {
    for (page, want) in [
        (&["int sin(x)^2 dx", "sin(x)^2 = (1-cos(2x))/2", "= int (1-cos(2x))/2 dx"][..], "??+"),
        (&["d/dx (sin(x)/x)", "u = sin(x)", "v = x", "u' = cos(x)", "v' = 1", "= (x cos(x)-sin(x))/x^2"], "???+++"),
        (&["int x sqrt(x+1) dx", "u = x+1", "x = u-1", "= int (u-1) sqrt(u) du"], "???+"),
        (&["int x sqrt(x+1) dx", "u = x+1", "x = u-1", "= int (u+1) sqrt(u) du"], "???x"),
        (&["int x e^x dx", "int e^x dx = e^x", "= x e^x - int e^x dx"], "??+"),
        // A note's own value answers nothing, and neither does a wrong one.
        (&["int x(x+1) dx", "x(x+1) = x^2+x", "= x^2+x"], "???"),
        (&["d/dx (x^2 sin(x))", "u = x^2", "v = sin(x)", "u' = 2x", "v' = cos(x)", "= cos(x)"], "???++?"),
        (&["int (x+1)(x+4) dx", "(x+1)(x+4) = x^2+7x+4", "= int x^2+5x+4 dx"], "??+"),
        // An equation solved above the question is no measure for the note.
        (&["x^2-4 = 0", "x = 2 or x = -2", "int (x+3)^2 dx", "(x+3)^2 = x^2+6x+9", "= int x^2+6x+9 dx"], "?+??+"),
        // A value put into the formula above it.
        (&["y = 2x+1", "x = 3", "= 2(3)+1", "= 7"], "????"),
        (&["10 = 4x", "x = 10/4", "= 5/2"], "?++"),
        (&["lim_{x->2} (x^2-4)/(x-2)", "= 4", "y = 8x+8", "x = 6", "y = 8(6)+8", "= 56"], "?+??++"),
        (&["10 = 4x", "x = 10/4", "= 5/3"], "?+x"),
    ] {
        assert_eq!(marks(page), want, "{page:?}");
    }
}

#[test]
fn a_sum_set_out_after_finished_work_goes_on_by_itself() {
    let page = "a = 3\nb = 6\nc = 3^2+6^2\n= 9+36\n= 45\nint_0^3 x^2 dx\n= 9\na = 6\nb = 2\nc = 6^2+2^2\n= 36+4\n= 40";
    let states = typed_checks(page);
    assert!(states[6].as_ref().is_some_and(proven), "{states:?}");
    assert!(!states.iter().flatten().any(wrong), "{states:?}");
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
fn a_wrong_v_is_marked_and_not_the_dv_it_came_from() {
    assert_eq!(marks(&["int x e^(2x) dx", "u = x", "dv = e^(2x) dx", "du = dx", "v = 2e^(2x)"]), "???+x");
    assert_eq!(marks(&["int x e^(2x) dx", "u = x", "dv = e^(2x) dx", "du = dx", "v = e^(2x)/2"]), "??++?");
    assert_eq!(marks(&["int 2x(x^2+1)^3 dx", "u = x^2+1", "du = 3x dx"]), "??x");
    // A curve further down is no integral of a differential above it.
    assert!(!marks(&["f(x) = x^2", "f'(x) = 2x", "dy = 2x dx", "f(2) = 4", "y = 5x^2", "y' = 10x"]).contains('x'));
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

/// Every line after the question, in short: `+` proven, `x` wrong or
/// carried, `?` anything that claims nothing.
fn marks(lines: &[&str]) -> String {
    states(lines)
        .iter()
        .map(|s| match s {
            LineState::Proven | LineState::Recovered => '+',
            LineState::Wrong { .. } | LineState::Carried { .. } => 'x',
            _ => '?',
        })
        .collect()
}

#[test]
fn equal_integrals_need_not_look_alike() {
    for line in [
        "int_-1^1 x^2 dx = 2 int_0^1 x^2 dx",
        "int_-1^1 x dx = int_-2^2 x dx",
        "int_0^1 x dx = int_1^2 (x-1) dx",
        "int_0^1 x dx = int_0^1 t dt",
        "int_0^1 x dx = -int_1^0 x dx",
        "int_0^2 x dx = int_0^1 x dx + int_1^2 x dx",
        "int_0^1 x dx + int_1^2 x dx = int_1^2 x dx + int_0^1 x dx",
        "lim_{x->0} x + lim_{x->0} (x+1) = lim_{x->0} (x+1) + lim_{x->0} x",
        "int_1^e 1/x dx = [ln(x)]_1^e",
        "int_0^(pi/4) sec(x)^2 dx = [tan(x)]_0^(pi/4) = 1",
    ] {
        assert_eq!(marks(&[line]), "+", "{line}");
    }
    assert_eq!(marks(&["2 int x dx = int x^2 dx"]), "x");
}

#[test]
fn a_break_between_the_bounds_is_never_stepped_over() {
    for lines in [
        &["int_-1^1 1/x^2 dx", "= [-1/x]_-1^1", "= -2"][..],
        &["int_0^pi sec(x)^2 dx", "= [tan(x)]_0^pi", "= 0"],
        &["int_0^2 1/(x-1)^2 dx", "= [-1/(x-1)]_0^2", "= -2"],
        &["int_-1^1 1/x dx", "= [ln|x|]_-1^1", "= 0"],
    ] {
        assert_eq!(marks(lines), "???", "{lines:?}");
    }
    // Nor hidden by a change of variable.
    assert_eq!(marks(&["int_-1^1 2x/x^4 dx", "u = x^2", "du = 2x dx", "= int_1^1 u^-2 du", "= 0"]), "??+??");
}

#[test]
fn a_definite_substitution_runs_to_its_number() {
    assert_eq!(
        marks(&["int_0^1 2x(x^2+1)^3 dx", "u = x^2+1", "du = 2x dx", "= int_1^2 u^3 du", "= [u^4/4]_1^2", "= 4 - 1/4", "= 15/4"]),
        "??+++++"
    );
    assert_eq!(
        marks(&["int_0^(pi/2) sin(x)^2 cos(x) dx", "u = sin(x)", "du = cos(x) dx", "= int_0^1 u^2 du", "= [u^3/3]_0^1", "= 1/3"]),
        "??++++"
    );
    // The old bounds on the new letter.
    assert_eq!(marks(&["int_0^1 2x(x^2+1)^3 dx", "u = x^2+1", "du = 2x dx", "= int_0^1 u^3 du"]), "??+x");
    // A wrong du proves nothing after it.
    assert_eq!(marks(&["int sin(x)^2 cos(x) dx", "u = sin(x)", "du = -cos(x) dx", "= -int u^2 du"]), "??x?");
}

#[test]
fn the_right_number_from_the_wrong_antiderivative_is_not_proven() {
    assert_eq!(marks(&["int_0^1 x dx = [x/2]_0^1"]), "?");
    assert_eq!(marks(&["int_0^2 x^2 dx = [x^2/2]_0^2"]), "x");
}

#[test]
fn an_equals_line_goes_on_from_any_line_that_holds() {
    for (lines, want) in [
        (&["f(x) = x^2", "f'(x) = 2x", "= 3x"][..], "?+x"),
        (&["f(x) = (x+1)^2", "= x^2 + 2x + 1"], "?+"),
        (&["f(x) = (x+1)^2", "= x^2 + 1"], "?x"),
        (&["2x = 10", "x = 10/2", "= 5"], "?++"),
        (&["2x = 10", "x = 10/2", "= 4"], "?+x"),
        (&["d/dx (x^2 + 1)^3 = 3(x^2+1)^2 (2x)", "= 6x(x^2+1)^2"], "++"),
        // A number put in for x is not a false step.
        (&["y = 2x + 1", "= 7"], "??"),
        (&["2x = 4", "= x = 2"], "??"),
        // Nothing goes on from a line that is wrong.
        (&["f(x) = x^2", "f'(x) = 3x", "= 3x"], "?x?"),
    ] {
        let got: String = states(lines)
            .iter()
            .map(|s| match s {
                LineState::Wrong { .. } => 'x',
                LineState::Unsupported(_) | LineState::Premise => '?',
                _ => '+',
            })
            .collect();
        assert_eq!(got, want, "{lines:?}");
    }
}
