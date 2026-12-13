//! The rest of a limit or integral question: steps the checker proves,
//! all the way to the answer, or nothing at all.

use smartnotes::check::{check, LineState};
use smartnotes::worked::{instead, rest};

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

const LIM_CASES: &[Case] = &[
    (&["lim_{x->2} (x^2+1)"], &[("= 5", "Put in x = 2.")]),
    (&["lim_{x->3} (x^2-9)/(x-3)"], &[
        ("= lim_{x->3} (x - 3)(x + 3)/(x - 3)", "Factor."),
        ("= lim_{x->3} (x + 3)", "Cancel x - 3."),
        ("= 6", "Put in x = 3."),
    ]),
    (&["lim_{x->3} (x^2-9)/(x-3) ="], &[
        ("lim_{x->3} (x^2-9)/(x-3) = lim_{x->3} (x - 3)(x + 3)/(x - 3)", "Factor."),
        ("= lim_{x->3} (x + 3)", "Cancel x - 3."),
        ("= 6", "Put in x = 3."),
    ]),
    (&["lim_{x->3} (x^2-9)/(x-3)", "= lim_{x->3} (x+3)"], &[("= 6", "Put in x = 3.")]),
    (&["lim_{x->0} sin(x)/x"], &[("= 1", "The limit of sin(u)/u is 1.")]),
    (&["lim_{x->0} sin(3x)/x"], &[
        ("= lim_{x->0} 3(sin(3x)/(3x))", "Let u = 3x."),
        ("= 3", "The limit of sin(u)/u is 1."),
    ]),
    (&["lim_{x->0} (1-cos(x))/x^2"], &[
        ("= lim_{x->0} sin(x)/(2x)", "L'Hôpital's rule."),
        ("= lim_{x->0} (1/2)(sin(x)/x)", "Pull the constant out."),
        ("= 1/2", "The limit of sin(u)/u is 1."),
    ]),
    (&["lim_{x->0} (e^x-1)/x"], &[("= 1", "The limit of (e^x - 1)/x is 1.")]),
    (&["lim_{x->0} tan(x)/x"], &[
        ("= lim_{x->0} 1/cos(x)^2", "L'Hôpital's rule."),
        ("= 1", "Put in x = 0."),
    ]),
    (&["lim_{x->0} sin(x)/(2x)"], &[
        ("= lim_{x->0} (1/2)(sin(x)/x)", "Pull the constant out."),
        ("= 1/2", "The limit of sin(u)/u is 1."),
    ]),
    (&["lim_{x->inf} (3x^2+1)/(x^2-5)"], &[
        ("= lim_{x->inf} (3 + 1/x^2)/(1 - 5/x^2)", "Divide top and bottom by x^2."),
        ("= 3", "The fraction terms go to 0."),
    ]),
    (&["lim_{x->inf} (2x+1)/(x+3)"], &[
        ("= lim_{x->inf} (2 + 1/x)/(1 + 3/x)", "Divide top and bottom by x."),
        ("= 2", "The fraction terms go to 0."),
    ]),
    (&["lim_{x->inf} x^2/(x^3+1)"], &[
        ("= lim_{x->inf} 1/(x (1 + 1/x^3))", "Divide top and bottom by x^3."),
        ("= 0", "The fraction terms go to 0."),
    ]),
    (&["lim_{x->inf} e^(-x)"], &[("= 0", "e^(-x) goes to 0 as x grows.")]),
    (&["lim_{x->0+} 1/x"], &[("lim_{x->0+} 1/x = inf", "It grows without bound from the right.")]),
    (&["lim_{x->0-} 1/x"], &[("lim_{x->0-} 1/x = -inf", "It goes to -inf from the left.")]),
    (&["lim_{x->0} 1/x"], &[("lim_{x->0} 1/x = DNE", "Left side is -inf and right side is inf.")]),
    (&["lim_{x->0} 1/x^2"], &[("lim_{x->0} 1/x^2 = inf", "It grows without bound on both sides.")]),
    (&["lim_{x->0+} ln(x)"], &[("lim_{x->0+} ln(x) = -inf", "ln(x) goes to -inf from the right.")]),
    (&["lim_{x->inf} ln(x)/x"], &[
        ("= lim_{x->inf} 1/x", "L'Hôpital's rule."),
        ("= 0", "The bottom grows faster."),
    ]),
    (&["lim_{x->inf} (1+1/x)^x"], &[("= e", "The limit that defines e.")]),
    (&["lim_{x->0} (1+x)^(1/x)"], &[("= e", "The limit that defines e.")]),
    (&["lim_{h->0} (sin(x+h)-sin(x))/h"], &[("lim_{h->0} (sin(x+h)-sin(x))/h = cos(x)", "Use sin(x+h) = sin(x)cos(h) + cos(x)sin(h).")]),
    (&["lim_{h->0} (cos(x+h)-cos(x))/h"], &[("lim_{h->0} (cos(x+h)-cos(x))/h = -sin(x)", "Use cos(x+h) = cos(x)cos(h) - sin(x)sin(h).")]),
    (&["lim_{h->0} ((x+h)^2-x^2)/h"], &[("= lim_{h->0} (2x h + h^2)/h", "Expand."), ("= lim_{h->0} (2x + h)", "Cancel h."), ("= 2x", "Put in h = 0.")]),
    (&["lim_{h->0} ((x+h)^3-x^3)/h"], &[("= lim_{h->0} (3x^2 h + 3x h^2 + h^3)/h", "Expand."), ("= lim_{h->0} (3x^2 + 3x h + h^2)", "Cancel h."), ("= 3x^2", "Put in h = 0.")]),
    (&["lim_{x->0+} x^x"], &[("= 1", "Take logs: x ln(x) goes to 0.")]),
    (&["lim_{x->inf} (sqrt(x^2+x)-x)"], &[("= 1/2", "Multiply by the conjugate, then divide by x.")]),
    (&["lim_{x->0} x sin(1/x)"], &[("= 0", "sin(1/x) stays between -1 and 1, and x goes to 0.")]),
    (&["lim_{x->2} |x-2|"], &[("= 0", "Put in x = 2.")]),
    (&["lim_{x->0+} x/|x|"], &[
        ("= lim_{x->0+} x/x", "For x > 0, |x| = x."),
        ("= lim_{x->0+} 1", "Cancel x."),
        ("= 1", "Put in x = 0."),
    ]),
    (&["lim_{x->0-} x/|x|"], &[
        ("= lim_{x->0-} -x/x", "For x < 0, |x| = -x."),
        ("= lim_{x->0-} -1", "Cancel x."),
        ("= -1", "Put in x = 0."),
    ]),
    (&["lim_{x->0} x/|x|"], &[("lim_{x->0} x/|x| = DNE", "Left side is -1 and right side is 1.")]),
    (&["lim_{x->3} (x-3)/(x^2-9)"], &[
        ("= lim_{x->3} (x - 3)/((x - 3)(x + 3))", "Factor."),
        ("= lim_{x->3} 1/(x + 3)", "Cancel x - 3."),
        ("= 1/6", "Put in x = 3."),
    ]),
    (&["lim_{x->1} (x^2-1)/(x-1)"], &[
        ("= lim_{x->1} (x - 1)(x + 1)/(x - 1)", "Factor."),
        ("= lim_{x->1} (x + 1)", "Cancel x - 1."),
        ("= 2", "Put in x = 1."),
    ]),
    (&["lim_{x->0} (sqrt(x+1)-1)/x"], &[
        ("= lim_{x->0} (sqrt(x + 1) - 1)(sqrt(x + 1) + 1)/(x (sqrt(x + 1) + 1))", "Multiply top and bottom by the conjugate."),
        ("= lim_{x->0} 1/(sqrt(x + 1) + 1)", "Cancel x."),
        ("= 1/2", "Put in x = 0."),
    ]),
    (&["lim_{x->0} (1-cos(x))/x"], &[
        ("= lim_{x->0} sin(x)", "L'Hôpital's rule."),
        ("= 0", "Put in x = 0."),
    ]),
    (&["lim_{x->0} sin(x)/x^2"], &[
        ("= lim_{x->0} cos(x)/(2x)", "L'Hôpital's rule."),
        ("lim_{x->0} sin(x)/x^2 = DNE", "Left side is -inf and right side is inf."),
    ]),
    (&["lim_{x->-inf} (3x^2+1)/(x^2+2)"], &[
        ("= lim_{x->-inf} (3 + 1/x^2)/(1 + 2/x^2)", "Divide top and bottom by x^2."),
        ("= 3", "The fraction terms go to 0."),
    ]),
    (&["lim_{x->4} (sqrt(x)-2)/(x-4)"], &[
        ("= lim_{x->4} (sqrt(x) - 2)(sqrt(x) + 2)/((x - 4)(sqrt(x) + 2))", "Multiply top and bottom by the conjugate."),
        ("= lim_{x->4} 1/(sqrt(x) + 2)", "Cancel x - 4."),
        ("= 1/4", "Put in x = 4."),
    ]),
    (&["lim_{x->0} (x^2)/(x)"], &[
        ("= lim_{x->0} x", "Cancel x."),
        ("= 0", "Put in x = 0."),
    ]),
    (&["lim x->2 (x^2-4)/(x-2)"], &[
        ("= lim_{x->2} (x - 2)(x + 2)/(x - 2)", "Factor."),
        ("= lim_{x->2} (x + 2)", "Cancel x - 2."),
        ("= 4", "Put in x = 2."),
    ]),
    (&["lim_{x->0} (x^2+2x)/(x^2-3x)"], &[
        ("= lim_{x->0} x (x + 2)/(x (x - 3))", "Factor."),
        ("= lim_{x->0} (x + 2)/(x - 3)", "Cancel x."),
        ("= -2/3", "Put in x = 0."),
    ]),
    (&["lim_{x->2} (2x^2-8)/(x-2)"], &[
        ("= lim_{x->2} 2(x - 2)(x + 2)/(x - 2)", "Factor."),
        ("= lim_{x->2} (2x + 4)", "Cancel x - 2."),
        ("= 8", "Put in x = 2."),
    ]),
    (&["lim_{x->1} (1/x-1)/(x-1)"], &[
        ("= lim_{x->1} -(x - 1)/(x (x - 1))", "Put over a common denominator."),
        ("= lim_{x->1} -1/x", "Cancel x - 1."),
        ("= -1", "Put in x = 1."),
    ]),
    (&["lim_{x->0+} x ln(x)"], &[
        ("= lim_{x->0+} ln(x)/(1/x)", "Put x underneath."),
        ("= lim_{x->0+} -x", "L'Hôpital's rule, then simplify."),
        ("= 0", "Put in x = 0."),
    ]),
    (&["lim_{x->0} sin(1/x)"], &[("lim_{x->0} sin(1/x) = DNE", "sin(1/x) keeps swinging between -1 and 1.")]),
    (&["lim_{x->inf} sin(x)/x"], &[("= 0", "sin(x) stays between -1 and 1, and 1/x goes to 0.")]),
    (&["lim_{x->inf} arctan(x)"], &[("= pi/2", "arctan(x) goes to pi/2 as x grows.")]),
    (&["lim_{x->inf} x^2/e^x"], &[
        ("= lim_{x->inf} 2x/e^x", "L'Hôpital's rule."),
        ("= lim_{x->inf} 2/e^x", "L'Hôpital's rule."),
        ("= 0", "The bottom grows without bound."),
    ]),
    (&["lim_{x->inf} x e^(-x)"], &[
        ("= lim_{x->inf} x/e^x", "Write e^(-x) underneath."),
        ("= lim_{x->inf} 1/e^x", "L'Hôpital's rule."),
        ("= 0", "The bottom grows without bound."),
    ]),
    (&["lim_{x->inf} 3x/e^(2x)"], &[
        ("= lim_{x->inf} 3/(2e^(2x))", "L'Hôpital's rule."),
        ("= 0", "The bottom grows without bound."),
    ]),
    (&["lim_{x->inf} (3x-1)/sqrt(x^2+5)"], &[
        ("= lim_{x->inf} (3 - 1/x)/sqrt(1 + 5/x^2)", "Divide top and bottom by x."),
        ("= 3", "The fraction terms go to 0."),
    ]),
    (&["lim_{x->-inf} sqrt(4x^2+x)/(x+1)"], &[
        ("= lim_{x->-inf} -sqrt(4 + 1/x)/(1 + 1/x)", "Divide top and bottom by x. For x < 0, sqrt(x^2) = -x."),
        ("= -2", "The fraction terms go to 0."),
    ]),
    (&["lim_{x->inf} x^3/(x^2+1)"], &[
        ("= lim_{x->inf} x/(1 + 1/x^2)", "Divide top and bottom by x^2."),
        ("lim_{x->inf} x/(1 + 1/x^2) = inf", "It grows without bound."),
    ]),
    (&["lim_{h->0} (sqrt(x+h)-sqrt(x))/h"], &[("lim_{h->0} (sqrt(x+h)-sqrt(x))/h = 1/(2 sqrt(x))", "Multiply by the conjugate, cancel h, then put h = 0.")]),
    (&["lim_{h->0} (1/(x+h)-1/x)/h"], &[("lim_{h->0} (1/(x+h)-1/x)/h = -1/x^2", "Put over a common denominator, cancel h, then put h = 0.")]),
    (&["lim_{x->5} (x^2-25)/(x-5)", "= lim_{x->5} (x+5)"], &[("= 10", "Put in x = 5.")]),
];

#[test]
fn limits_are_worked_one_move_to_a_line() {
    let mut off = Vec::new();
    for (page, want) in LIM_CASES {
        proved(page);
        let got = steps(page);
        let want: Vec<(String, String)> = want.iter().map(|(l, w)| (l.to_string(), w.to_string())).collect();
        if got != want {
            off.push(format!("{page:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

#[test]
fn a_question_that_cannot_be_finished_shows_nothing() {
    // `x^x` has no two-sided limit at 0, and `e^(x^2)` no antiderivative
    // that can be written down.
    for page in [
        "",
        "hello",
        "x^2",
        "sin(x)",
        "lim_{x->0} x^x",
        "int e^(x^2) dx",
    ] {
        assert!(steps(&[page]).is_empty(), "{page}: {:?}", steps(&[page]));
    }
    let brackets = "(".repeat(400);
    assert!(steps(&[&brackets]).is_empty(), "a wall of brackets shows nothing");
}

#[test]
fn the_wrong_line_is_replaced_by_the_right_steps() {
    type InsteadCase = (&'static [&'static str], &'static str, &'static [(&'static str, &'static str)]);
    let cases: &[InsteadCase] = &[
        (&["lim_{x->3} (x^2-9)/(x-3)"], "= 0", &[
            ("= lim_{x->3} (x - 3)(x + 3)/(x - 3)", "Factor."),
            ("= lim_{x->3} (x + 3)", "Cancel x - 3."),
            ("= 6", "Put in x = 3."),
        ]),
        (&["lim_{x->0} sin(x)/x"], "= 0", &[("= 1", "The limit of sin(u)/u is 1.")]),
        (&["int x^2 dx"], "= 2x + C", &[("= x^3/3 + C", "Power rule.")]),
        (&["int_0^2 x^2 dx"], "= 4", &[
            ("= [x^3/3]_0^2", "Find the antiderivative."),
            ("= 8/3 - 0", "Put in the limits."),
            ("= 8/3", "Subtract."),
        ]),
    ];
    let mut off = Vec::new();
    for (page, wrong, want) in cases {
        let got: Vec<(String, String)> = instead(page, wrong).into_iter().map(|s| (s.line, s.why)).collect();
        let want: Vec<(String, String)> = want.iter().map(|(l, w)| (l.to_string(), w.to_string())).collect();
        if got != want {
            off.push(format!("{page:?} wrong {wrong:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}

/// The limit and integral pages of `one.rs`, cut after each line. The
/// pages of `pages.rs` hold no limit or integral page to cut.
const SWEEP: &[&[&str]] = &[
    &["lim_{x->3} (x^2-9)/(x-3)", "= lim_{x->3} (x+3)", "= 6"],
    &["lim_{x->3} (x^2-9)/(x-3) = lim_{x->3} (x+3)"],
    &["lim_{x->3} (x^2-9)/(x-3) = 6"],
    &["lim_{x->3} (x^2-9)/(x-3) = 0"],
    &["lim_{x->0} sin(3x)/x = 3"],
    &["lim_{x->0} (1-cos(x))/x^2 = 1/2"],
    &["lim_{x->inf} (3x^2+1)/(x^2-5) = 3"],
    &["lim_{x->inf} e^(-x) = 0"],
    &["lim_{x->0+} 1/x = inf"],
    &["lim_{x->0+} ln(x) = -inf"],
    &["lim_{x->0} 1/x^2 = inf"],
    &["lim_{x->0} 1/x = DNE"],
    &["lim_{x->0} (e^x-1)/x = 1"],
    &["lim_{x->inf} (1+1/x)^x = e"],
    &["lim_{h->0} ((x+h)^2-x^2)/h = 2x"],
    &["lim_{h->0} ((x+h)^2-x^2)/h = 2"],
    &["lim_{x->0} x sin(1/x) = 0"],
    &["lim_{x->2} |x-2| = 0"],
    &["lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1"],
    &["lim_{x->inf} ln(x)/x = 0"],
    &["int x^2 dx = x^3/3 + C"],
    &["int x^2 dx = x^3/3"],
    &["int x^2 dx = 2x + C"],
    &["int 1/x dx = ln|x| + C"],
    &["int 1/x dx = ln(|x|) + C"],
    &["int cos(x) dx = sin(x) + C"],
    &["int e^(2x) dx = e^(2x)/2 + C"],
    &["int 2x (x^2+1)^3 dx = (x^2+1)^4/4 + C"],
    &["int 2x cos(x^2) dx = sin(x^2) + C"],
    &["int sec(x)^2 dx = tan(x) + C"],
    &["int 1/(1+x^2) dx = arctan(x) + C"],
    &["int sqrt(x) dx = (2/3) x^(3/2) + C"],
    &["int (x^2 + 1) dx", "= x^3/3 + x + C"],
    &["u = x^2 + 1", "du = 2x dx", "int 2x (x^2+1)^3 dx = int u^3 du", "= u^4/4 + C", "= (x^2+1)^4/4 + C"],
    &["int_0^2 x^2 dx", "= [x^3/3]_0^2", "= 8/3"],
    &["int_0^2 x^2 dx = 8/3"],
    &["int_0^2 x^2 dx = 8/3 - 0 = 8/3"],
    &["int_0^pi sin(x) dx = 2"],
    &["int_1^e 1/x dx = 1"],
    &["int_0^1 e^x dx = e - 1"],
    &["d/dx (int_0^x t^2 dt) = x^2"],
    &["F(x) = int_0^x t^2 dt", "F'(x) = x^2"],
    &["1/(2-0) int_0^2 x^2 dx = 4/3"],
    &["int_0^1 (x - x^2) dx = 1/6"],
];

#[test]
fn every_cut_of_a_known_page_is_finished_only_with_proved_steps() {
    let (mut finishable, mut total) = (0usize, 0usize);
    let mut unfinishable: Vec<String> = Vec::new();
    let mut unproved: Vec<String> = Vec::new();
    for page in SWEEP {
        for cut in 1..=page.len() {
            total += 1;
            let prefix = &page[..cut];
            let got = steps(prefix);
            if got.is_empty() {
                unfinishable.push(prefix.join("  ;  "));
                continue;
            }
            finishable += 1;
            let mut whole = prefix.to_vec();
            whole.extend(got.iter().map(|(line, _)| line.as_str()));
            for (i, state) in check(&whole).lines.iter().enumerate().skip(prefix.len()) {
                let right = !matches!(
                    state,
                    LineState::Premise
                        | LineState::Wrong { .. }
                        | LineState::Carried { .. }
                        | LineState::Unsupported(_)
                        | LineState::ImplicitDomainOnly { .. }
                        | LineState::TrigDomainOnly { .. }
                );
                if !right {
                    unproved.push(format!("{whole:?} line {i}: {state:?}"));
                }
            }
        }
    }
    println!("{finishable} of {total} cut pages finished");
    for page in &unfinishable {
        println!("unfinished  {page}");
    }
    assert!(unproved.is_empty(), "steps not proved:\n{}", unproved.join("\n"));
    assert!(finishable > 0, "some cut page should finish");
}

const INT_CASES: &[Case] = &[
    (&["int x^2 dx"], &[("= x^3/3 + C", "Power rule.")]),
    (&["int (x^2+3x) dx"], &[
        ("= int x^2 dx + int 3x dx", "Integrate term by term."),
        ("= x^3/3 + (3/2)x^2 + C", "Power rule on each term."),
    ]),
    (&["int 3x^2 dx"], &[
        ("= 3 int x^2 dx", "Take the constant out."),
        ("= x^3 + C", "Power rule."),
    ]),
    (&["int sqrt(x) dx"], &[
        ("= int x^(1/2) dx", "Write roots and reciprocals as powers."),
        ("= (2/3)x^(3/2) + C", "Power rule."),
    ]),
    (&["int 1/x dx"], &[("= ln(|x|) + C", "The antiderivative of 1/x is ln(|x|).")]),
    (&["int 1/x^2 dx"], &[
        ("= int x^(-2) dx", "Write roots and reciprocals as powers."),
        ("= -1/x + C", "Power rule."),
    ]),
    (&["int cos(x) dx"], &[("= sin(x) + C", "Standard antiderivative.")]),
    (&["int sin(x) dx"], &[("= -cos(x) + C", "Standard antiderivative.")]),
    (&["int e^x dx"], &[("= e^x + C", "Standard antiderivative.")]),
    (&["int e^(2x) dx"], &[("= e^(2x)/2 + C", "Let u = 2x, du = 2 dx.")]),
    (&["int 2^x dx"], &[("= 2^x/ln(2) + C", "Standard antiderivative.")]),
    (&["int sec(x)^2 dx"], &[("= tan(x) + C", "Standard antiderivative.")]),
    (&["int 1/(1+x^2) dx"], &[("= arctan(x) + C", "Standard antiderivative.")]),
    (&["int 2x cos(x^2) dx"], &[("= sin(x^2) + C", "Let u = x^2, du = 2x dx.")]),
    (&["int 2x (x^2+1)^3 dx"], &[
        ("= 2 int x (x^2 + 1)^3 dx", "Take the constant out."),
        ("= (x^2 + 1)^4/4 + C", "Let u = x^2 + 1, du = 2x dx."),
    ]),
    (&["int x e^x dx"], &[("= x e^x - e^x + C", "Let u = x, dv = e^x dx.")]),
    (&["int x sin(x) dx"], &[("= -x cos(x) + sin(x) + C", "Let u = x, dv = sin(x) dx.")]),
    (&["int 2x/(x^2+1) dx"], &[("= ln(|x^2 + 1|) + C", "Let u = x^2 + 1, du = 2x dx.")]),
    (&["int 5 dx"], &[("= 5x + C", "Power rule.")]),
    (&["int (2x+1)^3 dx"], &[("= (2x + 1)^4/8 + C", "Let u = 2x + 1, du = 2 dx.")]),
    (&["int x^3 dx"], &[("= x^4/4 + C", "Power rule.")]),
    (&["int sin(3x) dx"], &[("= -cos(3x)/3 + C", "Let u = 3x, du = 3 dx.")]),
    (&["int t^2 dt"], &[("= t^3/3 + C", "Power rule.")]),
    (&["∫ x^2 dx"], &[("= x^3/3 + C", "Power rule.")]),
    (&["int_0^2 x^2 dx"], &[
        ("= [x^3/3]_0^2", "Find the antiderivative."),
        ("= 8/3 - 0", "Put in the limits."),
        ("= 8/3", "Subtract."),
    ]),
    (&["int_0^pi sin(x) dx"], &[
        ("= [-cos(x)]_0^{pi}", "Find the antiderivative."),
        ("= -cos(pi) - (-cos(0))", "Put in the limits."),
        ("= 2", "Subtract."),
    ]),
    (&["int_1^e 1/x dx"], &[
        ("= [ln(x)]_1^e", "Find the antiderivative."),
        ("= ln(e) - ln(1)", "Put in the limits."),
        ("= 1", "Subtract."),
    ]),
    (&["int_0^1 e^x dx"], &[
        ("= [e^x]_0^1", "Find the antiderivative."),
        ("= e^1 - e^0", "Put in the limits."),
        ("= e - 1", "Subtract."),
    ]),
    (&["int_0^1 (x-x^2) dx"], &[
        ("= [x^2/2 - x^3/3]_0^1", "Find the antiderivative."),
        ("= 1/2 - 1/3 - (0 - 0)", "Put in the limits."),
        ("= 1/6", "Subtract."),
    ]),
    (&["int_0^1 (3x^2+2x+1) dx"], &[
        ("= [x^3 + x^2 + x]_0^1", "Find the antiderivative."),
        ("= 1 + 1 + 1 - (0 + 0 + 0)", "Put in the limits."),
        ("= 3", "Subtract."),
    ]),
    (&["int_0^2 x^2 dx", "= [x^3/3]_0^2"], &[
        ("= 8/3 - 0", "Put in the limits."),
        ("= 8/3", "Subtract."),
    ]),
    (&["int x^2 dx", "= x^3/3"], &[("= x^3/3 + C", "Add the constant.")]),
    (&["int_0^2 x^2 dx ="], &[
        ("int_0^2 x^2 dx = [x^3/3]_0^2", "Find the antiderivative."),
        ("= 8/3 - 0", "Put in the limits."),
        ("= 8/3", "Subtract."),
    ]),
    (&["1/(2-0) int_0^2 x^2 dx"], &[
        ("= (1/2)[x^3/3]_0^2", "Find the antiderivative."),
        ("= (1/2)(8/3 - 0)", "Put in the limits."),
        ("= 4/3", "Subtract."),
    ]),
    (&["int (x+1)^2 dx"], &[
        ("= int (x^2 + 2x + 1) dx", "Multiply out."),
        ("= x^3/3 + x^2 + x + C", "Power rule on each term."),
    ]),
    (&["int x (x-3) dx"], &[
        ("= int (x^2 - 3x) dx", "Multiply out."),
        ("= x^3/3 - (3/2)x^2 + C", "Power rule on each term."),
    ]),
    (&["int 1/sqrt(x) dx"], &[
        ("= int x^(-1/2) dx", "Write roots and reciprocals as powers."),
        ("= 2 sqrt(x) + C", "Power rule."),
    ]),
    (&["int ln(x) dx"], &[("= x ln(x) - x + C", "Let u = ln(x), dv = dx.")]),
    (&["int ln(x)/x dx"], &[("= ln(x)^2/2 + C", "Let u = ln(x), du = 1/x dx.")]),
    (&["int x^2 ln(x) dx"], &[("= x^3 ln(x)/3 - x^3/9 + C", "Let u = ln(x), dv = x^2 dx.")]),
    (&["int sin(x) cos(x) dx"], &[("= sin(x)^2/2 + C", "Let u = sin(x), du = cos(x) dx.")]),
    (&["int sin(x)^2 dx"], &[
        ("= int (1 - cos(2x))/2 dx", "Use sin(x)^2 = (1-cos(2x))/2."),
        ("= x/2 - sin(2x)/4 + C", "Integrate term by term."),
    ]),
    (&["int cos(x)^2 dx"], &[
        ("= int (1 + cos(2x))/2 dx", "Use cos(x)^2 = (1+cos(2x))/2."),
        ("= x/2 + sin(2x)/4 + C", "Integrate term by term."),
    ]),
    (&["int tan(x)^2 dx"], &[
        ("= int sec(x)^2 - 1 dx", "Use tan(x)^2 = sec(x)^2 - 1."),
        ("= tan(x) - x + C", "Integrate term by term."),
    ]),
    (&["int 1/(x^2+4) dx"], &[("= arctan(x/2)/2 + C", "Let u = x/2, du = 1/2 dx.")]),
    (&["int x/sqrt(x^2+1) dx"], &[("= sqrt(x^2 + 1) + C", "Let u = x^2 + 1, du = 2x dx.")]),
    (&["int e^x sin(x) dx"], &[("= e^x (sin(x) - cos(x))/2 + C", "Let u = e^x, dv = sin(x) dx.")]),
    (&["int e^x cos(x) dx"], &[("= e^x (sin(x) + cos(x))/2 + C", "Let u = e^x, dv = cos(x) dx.")]),
    (&["int_1^2 (x^2-1)/x^2 dx"], &[
        ("= int_1^2 (1 - 1/x^2) dx", "Divide each term by x^2."),
        ("= [x + 1/x]_1^2", "Find the antiderivative."),
        ("= 2 + 1/2 - (1 + 1)", "Put in the limits."),
        ("= 1/2", "Subtract."),
    ]),
    (&["int_0^(pi/2) cos(x) dx"], &[
        ("= [sin(x)]_0^{pi/2}", "Find the antiderivative."),
        ("= sin(pi/2) - sin(0)", "Put in the limits."),
        ("= 1", "Subtract."),
    ]),
    (&["int_0^1 1/(x^2+1) dx"], &[
        ("= [arctan(x)]_0^1", "Find the antiderivative."),
        ("= arctan(1) - arctan(0)", "Put in the limits."),
        ("= pi/4", "Subtract."),
    ]),
    (&["int tan(x) dx"], &[("= -ln(|cos(x)|) + C", "Standard antiderivative.")]),
    (&["int x^2 dx ="], &[("int x^2 dx = x^3/3 + C", "Power rule.")]),
];

#[test]
fn numeric_difference_quotients_expand_cancel_and_put_in() {
    let cases: &[Case] = &[
        (&["lim_{h->0} ((2+h)^2-4)/h"], &[
            ("= lim_{h->0} (h^2 + 4h)/h", "Expand."),
            ("= lim_{h->0} (h + 4)", "Cancel h."),
            ("= 4", "Put in h = 0."),
        ]),
        (&["lim_{h->0} ((2+h)^3-8)/h"], &[
            ("= lim_{h->0} (h^3 + 6h^2 + 12h)/h", "Expand."),
            ("= lim_{h->0} (h^2 + 6h + 12)", "Cancel h."),
            ("= 12", "Put in h = 0."),
        ]),
    ];
    for (page, want) in cases {
        proved(page);
        let want: Vec<(String, String)> = want.iter().map(|(l, w)| (l.to_string(), w.to_string())).collect();
        assert_eq!(steps(page), want, "{page:?}");
    }
}

#[test]
fn integrals_are_worked_one_move_to_a_line() {
    let mut off = Vec::new();
    for (page, want) in INT_CASES {
        proved(page);
        let got = steps(page);
        let want: Vec<(String, String)> = want.iter().map(|(l, w)| (l.to_string(), w.to_string())).collect();
        if got != want {
            off.push(format!("{page:?}: {got:?}"));
        }
    }
    assert!(off.is_empty(), "{}", off.join("\n"));
}
