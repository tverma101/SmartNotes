//! Calculus 1 working the way a student writes it, line under line.
//!
//! Each case is a short derivation, true all the way through or wrong in its
//! last line. Grey is allowed and counted; a wrong colour never is. Run with
//! `-- --nocapture` to see which cases are still grey.

use smartnotes::check::{check, LineState};

/// Topic, whether the last line is true, and the lines as a reader or a
/// typed box would give them.
type Case = (&'static str, bool, &'static [&'static str]);

const CASES: &[Case] = &[
    ("lim", true, &["lim_{x->3} (x^2-9)/(x-3)", "= lim_{x->3} (x+3)", "= 6"]),
    ("lim", true, &["lim_{x->3} (x^2-9)/(x-3) = lim_{x->3} (x+3)"]),
    ("lim", true, &["lim_{x->3} (x^2-9)/(x-3) = 6"]),
    ("lim", false, &["lim_{x->3} (x^2-9)/(x-3) = 0"]),
    ("lim", true, &["lim_{x->0} sin(3x)/x = 3"]),
    ("lim", true, &["lim_{x->0} (1-cos(x))/x^2 = 1/2"]),
    ("lim", true, &["lim_{x->inf} (3x^2+1)/(x^2-5) = 3"]),
    ("lim", true, &["lim_{x->inf} e^(-x) = 0"]),
    ("lim", true, &["lim_{x->0+} 1/x = inf"]),
    ("lim", true, &["lim_{x->0+} ln(x) = -inf"]),
    ("lim", true, &["lim_{x->0} 1/x^2 = inf"]),
    ("lim", true, &["lim_{x->0} 1/x = DNE"]),
    ("lim", true, &["lim_{x->0} (e^x-1)/x = 1"]),
    ("lim", true, &["lim_{x->inf} (1+1/x)^x = e"]),
    ("lim", true, &["lim_{h->0} ((x+h)^2-x^2)/h = 2x"]),
    ("lim", false, &["lim_{h->0} ((x+h)^2-x^2)/h = 2"]),
    ("lim", true, &["lim_{x->0} x sin(1/x) = 0"]),
    ("lim", true, &["lim_{x->2} |x-2| = 0"]),
    ("lhop", true, &["lim_{x->0} sin(x)/x = lim_{x->0} cos(x)/1 = 1"]),
    ("lhop", true, &["lim_{x->inf} ln(x)/x = 0"]),
    ("der", true, &["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4"]),
    ("der", false, &["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4x"]),
    ("der", true, &["y = x^3 - 4x", "dy/dx = 3x^2 - 4"]),
    ("der", true, &["y = x^3 - 4x", "y' = 3x^2 - 4"]),
    ("der", true, &["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4", "f''(x) = 6x"]),
    ("der", true, &["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4", "f'(2) = 8"]),
    ("der", false, &["f(x) = x^3 - 4x", "f'(x) = 3x^2 - 4", "f'(2) = 9"]),
    ("der", true, &["d/dx (x^2 sin(x)) = 2x sin(x) + x^2 cos(x)"]),
    ("der", true, &["d/dx (sin(x)/x) = (x cos(x) - sin(x))/x^2"]),
    ("der", true, &["d/dx ((x^2+1)^5) = 10x(x^2+1)^4"]),
    ("der", false, &["d/dx ((x^2+1)^5) = 5(x^2+1)^4"]),
    ("der", true, &["d/dx (ln(x)) = 1/x"]),
    ("der", true, &["d/dx (ln(x^2+1)) = 2x/(x^2+1)"]),
    ("der", true, &["d/dx (e^(3x)) = 3e^(3x)"]),
    ("der", true, &["d/dx (sqrt(x)) = 1/(2sqrt(x))"]),
    ("der", true, &["d/dx (tan(x)) = sec(x)^2"]),
    ("der", true, &["d/dx (tan(x)) = sec^2(x)"]),
    ("der", true, &["d/dx (sin^2(x)) = 2 sin(x) cos(x)"]),
    ("der", true, &["d/dx (arctan(x)) = 1/(1+x^2)"]),
    ("der", true, &["d/dx (2^x) = 2^x ln(2)"]),
    ("der", true, &["d/dx (x^x) = x^x (ln(x)+1)"]),
    ("der", true, &["d/dx (x^(2/3)) = (2/3) x^(-1/3)"]),
    ("der", true, &["d/dx (x^2 + 3x) = d/dx (x^2) + d/dx (3x)", "= 2x + 3"]),
    ("der", true, &["d/dx (x^2 + 3x)", "= 2x + 3"]),
    ("impl", true, &["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = -x/y"]),
    ("impl", false, &["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "dy/dx = x/y"]),
    ("impl", true, &["x^2 + y^2 = 25", "2x + 2y y' = 0", "y' = -x/y"]),
    ("impl", true, &["xy = 1", "y + x y' = 0", "y' = -y/x"]),
    ("tan", true, &["f(x) = x^2", "f'(3) = 6", "y - 9 = 6(x - 3)", "y = 6x - 9"]),
    ("tan", true, &["f(x) = x^2", "tangent at x = 3: y = 6x - 9"]),
    ("opt", true, &["f(x) = x^3 - 3x", "f'(x) = 3x^2 - 3", "3x^2 - 3 = 0", "x = 1 or x = -1"]),
    ("opt", true, &["f(x) = x^3 - 3x", "f'(x) = 3x^2 - 3", "f'(x) = 0", "x = 1 or x = -1"]),
    ("opt", true, &["f(x) = x^3 - 3x", "f(1) = -2", "f(-1) = 2"]),
    ("opt", true, &["A = x(20 - x)", "A = 20x - x^2", "A' = 20 - 2x", "20 - 2x = 0", "x = 10"]),
    ("opt", true, &["A = x(20 - x)", "dA/dx = 20 - 2x", "x = 10"]),
    ("int", true, &["int x^2 dx = x^3/3 + C"]),
    ("int", true, &["int x^2 dx = x^3/3"]),
    ("int", false, &["int x^2 dx = 2x + C"]),
    ("int", true, &["int 1/x dx = ln|x| + C"]),
    ("int", true, &["int 1/x dx = ln(|x|) + C"]),
    ("int", true, &["int cos(x) dx = sin(x) + C"]),
    ("int", true, &["int e^(2x) dx = e^(2x)/2 + C"]),
    ("int", true, &["int 2x (x^2+1)^3 dx = (x^2+1)^4/4 + C"]),
    ("int", true, &["int 2x cos(x^2) dx = sin(x^2) + C"]),
    ("int", true, &["int sec(x)^2 dx = tan(x) + C"]),
    ("int", true, &["int 1/(1+x^2) dx = arctan(x) + C"]),
    ("int", true, &["int sqrt(x) dx = (2/3) x^(3/2) + C"]),
    ("int", true, &["int (x^2 + 1) dx", "= x^3/3 + x + C"]),
    ("int", true, &["u = x^2 + 1", "du = 2x dx", "int 2x (x^2+1)^3 dx = int u^3 du", "= u^4/4 + C", "= (x^2+1)^4/4 + C"]),
    ("int", true, &["int_0^2 x^2 dx", "= [x^3/3]_0^2", "= 8/3"]),
    ("int", true, &["int_0^2 x^2 dx = 8/3"]),
    ("int", true, &["int_0^2 x^2 dx = 8/3 - 0 = 8/3"]),
    ("int", true, &["int_0^pi sin(x) dx = 2"]),
    ("int", true, &["int_1^e 1/x dx = 1"]),
    ("int", true, &["int_0^1 e^x dx = e - 1"]),
    ("ftc", true, &["d/dx (int_0^x t^2 dt) = x^2"]),
    ("ftc", true, &["F(x) = int_0^x t^2 dt", "F'(x) = x^2"]),
    ("ode", true, &["f'(x) = 2x", "f(0) = 3", "f(x) = x^2 + 3"]),
    ("rel", true, &["V = (4/3) pi r^3", "dV/dt = 4 pi r^2 dr/dt"]),
    ("rel", true, &["x^2 + y^2 = 25", "2x dx/dt + 2y dy/dt = 0"]),
    ("avg", true, &["1/(2-0) int_0^2 x^2 dx = 4/3"]),
    ("mvt", true, &["f(x) = x^2", "(f(3) - f(1))/(3 - 1) = 4"]),
    ("area", true, &["int_0^1 (x - x^2) dx = 1/6"]),
    ("riem", true, &["sum_{i=1}^4 i^2 = 30"]),
    ("lin", true, &["f(x) = sqrt(x)", "f'(x) = 1/(2sqrt(x))", "f'(4) = 1/4", "L(x) = 2 + (1/4)(x - 4)"]),
    ("cont", true, &["f(x) = x^2 + 1", "lim_{x->2} f(x) = 5", "f(2) = 5"]),
    ("diff", true, &["y = x^2", "dy = 2x dx"]),
    ("log", true, &["y = x^x", "ln(y) = x ln(x)", "y'/y = ln(x) + 1"]),
];

/// How many cases get their right colour. Raise it as lanes are added; it
/// must never come down.
const JUDGED: usize = 30;

fn proved(s: &LineState) -> bool {
    !matches!(s, LineState::Unsupported(_) | LineState::Premise | LineState::Wrong { .. } | LineState::Carried { .. })
}

#[test]
fn calculus_one_working_is_judged_or_left_grey() {
    let (mut judged, mut false_colour) = (0, Vec::new());
    for (topic, holds, lines) in CASES {
        let got = check(lines).lines;
        let (last, before) = got.split_last().expect("a case has lines");
        let early = before.iter().any(|s| matches!(s, LineState::Wrong { .. }));
        let wrong = matches!(last, LineState::Wrong { .. });
        // Every line has to earn its place: setting up is context, but a
        // line the checker could not follow is a gap.
        let followed = before.iter().all(|s| !matches!(s, LineState::Unsupported(_)));
        if early || (*holds && wrong) || (!holds && proved(last)) {
            false_colour.push(lines.join("  ;  "));
        } else if followed && (if *holds { proved(last) } else { wrong }) {
            judged += 1;
        } else {
            println!("grey  {topic:5} {}", lines.join("  ;  "));
        }
    }
    println!("{judged} of {} judged", CASES.len());
    assert!(false_colour.is_empty(), "coloured wrongly: {false_colour:#?}");
    assert!(judged >= JUDGED, "{judged} judged, {JUDGED} before");
}
