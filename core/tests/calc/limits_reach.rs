//! Limits that used to stay grey: plain continuity at untidy values,
//! growth of sums at infinity, one-sided signs deciding DNE, a
//! vanishing factor times a bounded one, wider spellings, and the
//! standard special limits. Every true line is green and its false
//! twin is red; nothing here is decided by a float.

use smartnotes::check::{check, check_with_deps, LineState};

fn state(line: &str) -> Option<LineState> {
    check(&[line]).lines.into_iter().next()
}

fn states(lines: &[&str]) -> Vec<LineState> {
    check(lines).lines
}

fn is_green(line: &str) -> bool {
    matches!(state(line), Some(LineState::Limit { .. }))
}

fn is_wrong(line: &str) -> bool {
    matches!(state(line), Some(LineState::Wrong { .. }))
}

#[test]
fn continuity_at_untidy_values_is_decided() {
    for line in [
        "lim_{x->2/3} cos(x-1) = cos(1/3)",
        "lim_{x->-1} e^(3x-2)+cos(x-2) = cos(3)+e^(-5)",
        "lim_{x->2} x^(4/3) = 2*2^(1/3)",
        "lim_{x->pi} x^2 e^(x-2) = pi^2 e^(pi-2)",
        "lim_{x->0-} tan(x-1)/(1-x) = -tan(1)",
        "lim_{x->pi-} ln(x^2+1) = ln(1+pi^2)",
    ] {
        assert!(is_green(line), "true continuity limit must be green: {line}");
    }
    for line in [
        "lim_{x->2/3} cos(x-1) = cos(1/2)",
        "lim_{x->-1} e^(3x-2)+cos(x-2) = cos(3)+1",
        "lim_{x->2} x^(4/3) = 2",
        "lim_{x->pi} x^2 e^(x-2) = pi^2 e^(pi-1)",
        "lim_{x->0-} tan(x-1)/(1-x) = tan(1)",
        "lim_{x->pi-} ln(x^2+1) = ln(2)",
    ] {
        assert!(is_wrong(line), "false continuity twin must be red: {line}");
    }
}

#[test]
fn sums_by_growth_at_infinity_are_decided() {
    for line in [
        "lim_{x->inf} x^2-|x-2| = inf",
        "lim_{x->inf} sqrt(x-1)-sin(x) = inf",
        "lim_{x->inf} -x+(2x+1)^(3/2)+1 = inf",
        "lim_{x->inf} x^(1/3)+1/(1-x) = inf",
    ] {
        assert!(is_green(line), "dominant sum must be green: {line}");
    }
    for line in [
        "lim_{x->inf} x^2-|x-2| = -inf",
        "lim_{x->inf} sqrt(x-1)-sin(x) = 0",
        "lim_{x->inf} -x+(2x+1)^(3/2)+1 = -inf",
        "lim_{x->inf} x^(1/3)+1/(1-x) = 0",
    ] {
        assert!(is_wrong(line), "wrong growth twin must be red: {line}");
    }
}

#[test]
fn one_sided_signs_decide_dne() {
    for line in [
        "lim_{x->0} -cos(x-2)/x = DNE",
        "lim_{x->0} 1/x = DNE",
        "lim_{x->2} |x-2|/(x-2) = DNE",
        "lim_{x->inf} sin(x) = DNE",
    ] {
        assert!(is_green(line), "DNE verdict must be green: {line}");
    }
    for line in [
        "lim_{x->0} -cos(x-2)/x = inf",
        "lim_{x->0} 1/x = inf",
        "lim_{x->2} |x-2|/(x-2) = 1",
        "lim_{x->inf} sin(x) = 0",
    ] {
        assert!(is_wrong(line), "finite or one-sided twin must be red: {line}");
    }
}

#[test]
fn vanishing_times_bounded_is_zero() {
    assert!(is_green("lim_{x->0+} -tan(2x)*tan(x-1) = 0"));
    assert!(is_wrong("lim_{x->0+} -tan(2x)*tan(x-1) = 1"));
    assert!(is_green("lim_{x->0-} -tan(2x)*tan(x-1) = 0"));
}

#[test]
fn wider_spellings_are_read() {
    for line in [
        "lim_{t->0} sin(t)/t = 1",
        "lim_{h->0} ((2+h)^2-4)/h = 4",
        "lim_{x->∞} 1/x = 0",
        "lim_{x->\\infty} 1/x = 0",
        "\\lim_{x->0} sin(x)/x = 1",
        "lim x->2 x^2 = 4",
    ] {
        assert!(is_green(line), "spelling must be read and green: {line}");
    }
    assert!(is_wrong("lim_{t->0} sin(t)/t = 0"));
    assert!(is_wrong("lim_{h->0} ((2+h)^2-4)/h = 2"));
    assert!(is_wrong("lim x->2 x^2 = 5"));
}

#[test]
fn standard_special_limits_are_decided() {
    for line in [
        "lim_{x->inf} (1+1/x)^x = e",
        "lim_{x->inf} (1+2/x)^x = e^2",
        "lim_{x->inf} (1-1/x)^x = 1/e",
        "lim_{x->0} (1+3x)^(1/x) = e^3",
        "lim_{x->0} (sqrt(1+x)-sqrt(1-x))/x = 1",
        "lim_{x->0} (1-cos(x))/x^2 = 1/2",
        "lim_{x->0} tan(3x)/sin(5x) = 3/5",
        "lim_{x->0+} x ln(x) = 0",
        "lim_{x->inf} (ln(x))^2/x = 0",
        "lim_{x->inf} x^2 e^(-x) = 0",
    ] {
        assert!(is_green(line), "special limit must be green: {line}");
    }
    for line in [
        "lim_{x->inf} (1+1/x)^x = 2",
        "lim_{x->inf} (1+2/x)^x = e",
        "lim_{x->inf} (1-1/x)^x = e",
        "lim_{x->0} (1+3x)^(1/x) = e",
        "lim_{x->0} (sqrt(1+x)-sqrt(1-x))/x = 2",
        "lim_{x->0} (1-cos(x))/x^2 = 1",
        "lim_{x->0} tan(3x)/sin(5x) = 5/3",
        "lim_{x->0+} x ln(x) = 1",
        "lim_{x->inf} (ln(x))^2/x = 1",
        "lim_{x->inf} x^2 e^(-x) = 1",
    ] {
        assert!(is_wrong(line), "special-limit twin must be red: {line}");
    }
}

#[test]
fn one_root_written_two_ways_is_one_number() {
    for line in [
        "lim_{x->16} x^(1/3) = 2*2^(1/3)",
        "lim_{x->2} x^(-1/3) = 2^(2/3)/2",
        "lim_{x->6} x^(1/3) = 2^(1/3)*3^(1/3)",
        "lim_{x->2} x^(1/3) sqrt(x) = 2^(5/6)",
        "lim_{x->4} x^(1/4) = sqrt(2)",
    ] {
        assert!(is_green(line), "{line}: {:?}", state(line));
    }
    assert!(is_wrong("lim_{x->2} x^(4/3) = 2^(5/3)"));
}

#[test]
fn a_difference_quotient_at_a_point_is_the_derivative() {
    for line in [
        "lim_{x->1} (e^x-e)/(x-1) = e",
        "lim_{x->1} (e^x-e)/(x-1) = e^1",
        "lim_{x->2} (ln(x)-ln(2))/(x-2) = 1/2",
        "lim_{x->0} (atan(3x-2)+atan(2))/x = 3/5",
        "lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2",
        "lim_{x->3} (1/x-1/3)/(x-3) = -1/9",
    ] {
        assert!(is_green(line), "true quotient limit must be green: {line}: {:?}", state(line));
    }
    for line in [
        "lim_{x->1} (e^x-e)/(x-1) = 1",
        "lim_{x->1} (e^x-e)/(x-1) = 2e",
        "lim_{x->2} (ln(x)-ln(2))/(x-2) = 2",
        "lim_{x->0} (atan(3x-2)+atan(2))/x = 1",
        // The constant side has the wrong sign: the numerator does
        // not vanish at the point, so no finite limit stands.
        "lim_{x->0} (atan(3x-2)-atan(2))/x = 3/5",
        "lim_{x->1} (sqrt(x)-1)/(x-1) = 2",
        "lim_{x->3} (1/x-1/3)/(x-3) = 1/9",
    ] {
        assert!(is_wrong(line), "false quotient twin must be red: {line}: {:?}", state(line));
    }
}

#[test]
fn a_letter_point_limit_keeps_its_letter() {
    for line in [
        "lim_{x->a} (x^2-a^2)/(x-a) = 2a",
        "lim_{x->a} (x^3-a^3)/(x-a) = 3a^2",
    ] {
        assert!(is_green(line), "true letter-point limit must be green: {line}: {:?}", state(line));
    }
    for line in [
        "lim_{x->a} (x^2-a^2)/(x-a) = a",
        "lim_{x->a} (x^2-a^2)/(x-a) = 2x",
        "lim_{x->a} (x^3-a^3)/(x-a) = 3a",
    ] {
        assert!(
            is_wrong(line) || !is_green(line),
            "false letter-point twin must never be green: {line}: {:?}",
            state(line)
        );
    }
}

#[test]
fn oscillation_times_growth_at_infinity_has_no_limit() {
    for line in [
        "lim_{x->inf} x sin(x) = DNE",
        "lim_{x->inf} x cos(x) = DNE",
        "lim_{x->inf} (x+1) sin(2x) = DNE",
    ] {
        assert!(is_green(line), "true DNE claim must be green: {line}: {:?}", state(line));
    }
    for line in [
        "lim_{x->inf} x sin(x) = 0",
        "lim_{x->inf} x sin(x) = inf",
        "lim_{x->inf} x cos(x) = 1",
        "lim_{x->inf} (x+1) sin(2x) = 2",
    ] {
        assert!(is_wrong(line), "false oscillation twin must be red: {line}: {:?}", state(line));
    }
}

#[test]
fn difference_quotient_pages_are_worked_line_by_line() {
    let page = [
        "lim_{h->0} (3x^2h + 3xh^2 + h^3)/h",
        "= lim_{h->0} (3x^2+3xh+h^2)",
        "= 3x^2",
    ];
    let states = check(&page).lines;
    assert!(matches!(states[0], LineState::Premise), "{:?}", states[0]);
    assert!(matches!(states[1], LineState::Proven), "{:?}", states[1]);
    assert!(matches!(states[2], LineState::Proven), "{:?}", states[2]);

    // One dropped term in the middle step: only that line is red,
    // and the closing value still earns its mark.
    let page = [
        "lim_{h->0} (3x^2h + 3xh^2 + h^3)/h",
        "= lim_{h->0} (3x^2+3xh)",
        "= 3x^2",
    ];
    let states = check(&page).lines;
    assert!(matches!(states[1], LineState::Wrong { .. }), "{:?}", states[1]);
    assert!(matches!(states[2], LineState::Recovered), "{:?}", states[2]);
}

#[test]
fn a_rounded_limit_is_not_called_wrong() {
    for line in ["lim_{x->inf} (1+1/x)^x = 2.718", "lim_{x->2} sqrt(x)/2 = 0.707", "lim_{x->1/3} x = 0.333"] {
        assert!(!is_green(line) && !is_wrong(line), "{line}: {:?}", state(line));
    }
    for line in ["lim_{x->inf} (1+1/x)^x = 2.719", "lim_{x->2} x = 2.1"] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
}

#[test]
fn oscillation_and_standard_limits_refuse_terrible_twins() {
    assert!(is_green("lim_{x->inf} x*sin(x) = DNE"), "{:?}", state("lim_{x->inf} x*sin(x) = DNE"));
    assert!(
        matches!(state("lim_{x->inf} x*sin(x) = inf"), Some(LineState::Wrong { .. })),
        "{:?}",
        state("lim_{x->inf} x*sin(x) = inf")
    );
    for line in [
        "lim_{x->inf} x*sin(x) = 0",
        "lim_{x->0} sin(x)/x = 0",
        "lim_{x->inf} (2x+1)/x = 3",
        "lim_{x->0} (e^x-1)/x = 2",
    ] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
}

#[test]
fn difference_quotient_steps_refuse_dropped_terms() {
    let page = [
        "lim_{h->0} ((x+h)^3-x^3)/h",
        "= lim_{h->0} (3x^2h+3xh^2+h^3)/h",
        "= lim_{h->0} (3x^2+3xh+h^2)",
        "= 3x^2",
    ];
    for line in states(&page).iter().skip(1) {
        assert!(matches!(line, LineState::Proven | LineState::Limit { .. }), "{page:?}: {line:?}");
    }
    let twin = [
        "lim_{h->0} ((x+h)^3-x^3)/h",
        "= lim_{h->0} (3x^2h+h^3)/h",
        "= lim_{h->0} (3x^2+3xh+h^2)",
        "= 3x^2",
    ];
    assert!(matches!(states(&twin)[1], LineState::Wrong { .. }), "{twin:?}");
}

/// Letting the letter of the limit go to its value, or going on in another
/// letter, changes the body and not the limit.
#[test]
fn difference_quotient_steps_may_change_the_body_and_keep_the_limit() {
    let question = "lim_{h->0} ((x+h)^2-x^2)/h";
    for steps in [
        &["= lim_{h->0} (2x+h)", "= lim_{h->0} 2x", "= 2x"][..],
        &["= lim_{t->0} (2x+t)", "= 2x"],
        &["= lim_{h->0} 2(x+h)/1", "= 2x"],
        &["= lim_{h->0} (2x+h)(x+h)/(x+h)", "= lim_{h->0} 2x(x+h)/(x+h)", "= 2x"],
    ] {
        let page: Vec<&str> = std::iter::once(question).chain(steps.iter().copied()).collect();
        for line in states(&page).iter().skip(1) {
            assert!(matches!(line, LineState::Proven | LineState::Limit { .. }), "{page:?}: {line:?}");
        }
    }
    for step in ["= lim_{h->0} (x+h)", "= lim_{h->0} (2x-h)", "= lim_{h->0} x", "= lim_{t->0} (3x+t)", "= lim_{h->1} (2x+h)"] {
        assert!(matches!(states(&[question, step])[1], LineState::Wrong { .. }), "{step}");
    }
}

#[test]
fn difference_quotients_worked_in_one_line() {
    for line in [
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (2x+h)",
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (2xh+h^2)/h = lim_{h->0} (2x+h) = 2x",
        "lim_{h->0} ((x+h)^2+3(x+h)-x^2-3x)/h = lim_{h->0} (2x+h+3) = 2x+3",
        "lim_{h->0} ((x+h)^3-x^3)/h = lim_{h->0} (3x^2+3xh+h^2) = 3x^2",
        "lim_{h->0} (1/(x+h)-1/x)/h = lim_{h->0} -1/(x(x+h)) = -1/x^2",
        "lim_{h->0} ((t+h)^2-t^2)/h = lim_{h->0} (2t+h) = 2t",
        "lim_{h->0} (3t^2h+3th^2+h^3)/h = lim_{h->0} (3t^2+3th+h^2) = 3t^2",
        "lim_{t->0} ((a+t)^2-a^2)/t = lim_{t->0} (2a+t) = 2a",
    ] {
        assert!(matches!(state(line), Some(LineState::Proven)), "true chain must be green: {line}");
    }
    for line in [
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (x+h) = x",
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (2x+h) = x",
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (-2x+h) = -2x",
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (x^2+2xh+h^2+x^2)/h",
        "lim_{h->0} ((x+h)^3-x^3)/h = lim_{h->0} (x^2+3xh+h^2) = x^2",
        "lim_{h->0} (1/(x+h)-1/x)/h = lim_{h->0} 1/(x(x+h)) = 1/x^2",
        // A slip that leaves the limit alone is still a slip.
        "lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (2x-h)",
        "lim_{h->0} ((x+h)^3-x^3)/h = lim_{h->0} (3x^2+h^2) = 3x^2",
    ] {
        assert!(is_wrong(line), "false chain must be red: {line}");
    }
}

/// A factor that only tends to zero is not zero: against one that grows the
/// product can come to anything, and it is grey unless the rate is known.
#[test]
fn a_factor_tending_to_zero_is_not_zero() {
    for line in [
        "lim_{x->inf} x ln(1+1/x) = 1",
        "lim_{x->-inf} x ln(1+1/x) = 1",
        "lim_{x->inf} x^2 ln(1+1/x^2) = 1",
        "lim_{x->0} |sin(x)|/x = DNE",
        "lim_{x->0+} |sin(x)|/x = 1",
        "lim_{x->0-} |sin(x)|/x = -1",
        // Against a bounded factor it still settles the product.
        "lim_{x->0} x ln(cos(x)) = 0",
        "lim_{x->inf} arctan(x) arccos(1-1/x) = 0",
    ] {
        assert!(is_green(line), "true limit must be green: {line}");
    }
    for line in [
        "lim_{x->inf} x ln(1+1/x) = 0",
        "lim_{x->0} |sin(x)|/x = 0",
        "lim_{x->0} |ln(1+x)|/x = 0",
    ] {
        assert!(is_wrong(line), "false limit must be red: {line}");
    }
    for line in [
        "lim_{x->0} ln(cos(x))/x^2 = -1/2",
        "lim_{x->0} ln(cos(x))/x^2 = 0",
        "lim_{x->0+} arccos(1-x)/x = inf",
        "lim_{x->inf} x arccos(1-1/x) = 0",
        // Past the end of the arcsine there is nothing to approach through.
        "lim_{x->1+} arcsin(x) = pi/2",
        "lim_{x->inf} arcsin(1+1/x) = pi/2",
    ] {
        assert!(matches!(state(line), Some(LineState::Unsupported(_))), "unproved limit must stay grey: {line}");
    }
    assert!(is_green("lim_{x->1-} arcsin(x) = pi/2"));
}

#[test]
fn cotangent_and_the_root_of_a_square_keep_their_sides() {
    for line in [
        "lim_{x->0} cot(x) = DNE",
        "lim_{x->0+} cot(x) = inf",
        "lim_{x->0} x cot(x) = 1",
        "lim_{x->0} sqrt(x^2)/x = DNE",
        "lim_{x->0-} sqrt(x^2)/x = -1",
        "lim_{x->0-} sqrt(-x) ln(-x) = 0",
    ] {
        assert!(is_green(line), "true limit must be green: {line}");
    }
    for line in [
        "lim_{x->0} cot(x) = 0",
        "lim_{x->0} sqrt(x^2)/x = 1",
        "lim_{x->0-} sqrt(x^2)/x = 1",
    ] {
        assert!(is_wrong(line), "false limit must be red: {line}");
    }
}

/// A page's steps are held against the last line that is right, so a slip is
/// not carried on in green, and the line that puts it right is not red.
#[test]
fn limit_pages_go_on_from_the_last_right_line() {
    let marks = |lines: &[&str]| -> String {
        states(lines)
            .iter()
            .map(|state| match state {
                LineState::Premise => 'P',
                LineState::Proven | LineState::Recovered | LineState::Limit { .. } => 'G',
                LineState::Wrong { .. } => 'R',
                LineState::Carried { .. } => 'C',
                _ => '-',
            })
            .collect()
    };
    for (lines, want) in [
        (&["lim_{x->2} (x^2-4)/(x-2)", "= lim_{x->2} (x-2)(x-2)/(x-2)", "= lim_{x->2} (x-2)", "= 0"][..], "PRCC"),
        (&["lim_{x->1} (x^2-1)/(x-1)", "= lim_{x->1} (x-1)", "= lim_{x->1} (x+1)", "= 2"], "PRGG"),
        (&["lim_{h->0} ((x+h)^2-x^2)/h", "= lim_{h->0} (x^2+xh+h^2-x^2)/h", "= lim_{h->0} (x+h)", "= x"], "PRCC"),
        // L'Hôpital's rule and leading terms change the body, not the limit.
        (&["lim_{x->2} (x^2-4)/(x-2)", "= lim_{x->2} 2x/1", "= 4"], "PGG"),
        (&["lim_{x->inf} (3x^2+1)/(x^2-5)", "= lim_{x->inf} (6x)/(2x)", "= 3"], "PGG"),
        (&["lim_{x->inf} (3x^2+1)/(x^2-5)", "= lim_{x->inf} x^2/(3x^2)", "= 3"], "PRG"),
        (&["lim_{x->inf} 1/x", "= lim_{t->0+} t", "= 0"], "PGG"),
        // The rule twice, or `h` for `x - 2`.
        (&["lim_{x->1} (x^3-3x+2)/(x^2-2x+1)", "= lim_{x->1} (3x^2-3)/(2x-2)", "= lim_{x->1} 6x/2", "= 3"], "PGGG"),
        (&["lim_{x->2} (x^2-4)/(x-2)", "= lim_{h->0} (4+h)", "= 4"], "PGG"),
        // A slip that leaves the limit alone is still a slip.
        (&["lim_{h->0} ((3+h)^2-9)/h", "= lim_{h->0} (6h+h^2)/h", "= lim_{h->0} (6+h)", "= 6"], "PGGG"),
        (&["lim_{h->0} ((3+h)^2-9)/h", "= lim_{h->0} (6h+2h^2)/h", "= lim_{h->0} (6+3h)", "= 6"], "PRCG"),
        (&["lim_{h->0} ((2+h)^3-8)/h", "= lim_{h->0} (12h+3h^2+h^3)/h", "= 12"], "PRG"),
        (&["lim_{x->0} (x^3+5x^2+3x)/x", "= lim_{x->0} (x^2-5x+3)", "= 3"], "PRG"),
        (&["lim_{h->0} ((3+h)^2-9)/h", "= lim_{h->0} (6+h)", "= lim_{h->0} (6-h)", "= 6"], "PGRG"),
        (&["lim_{h->0} ((3+h)^2-9)/h", "= lim_{h->0} (6h+h^2)/h", "= lim_{h->0} (6+2h)", "= 6"], "PG-G"),
        (&["lim_{h->0} ((3+h)^2-9)/h", "= lim_{h->0} 2(3+h)/1", "= 6"], "PGG"),
        (&["lim_{h->0} (6h+h^2)/h", "= lim_{h->0} (6+2h)/1", "= 6"], "PGG"),
        (&["lim_{x->inf} 3x/(3x+2)", "= lim_{x->inf} (3x+2)/(3x+2)", "= 1"], "P-G"),
        (&["lim_{h->0} ((3+h)^2-9)/h = lim_{h->0} (6+h) = 6"], "G"),
        (&["lim_{h->0} ((3+h)^2-9)/h = lim_{h->0} (6h+2h^2)/h = 6"], "-"),
        (&["lim_{h->0} ((x+h)^2-x^2)/h = lim_{h->0} (2xh+h^2)/h = lim_{h->0} (2x+2h) = 2x"], "-"),
        // A factor let go to its value early, or terms dropped: left open.
        (&["lim_{x->0} (x^2+x)(x+2)/x", "= lim_{x->0} (x^2+x)*2/x", "= 2"], "P-G"),
        (&["lim_{x->0} (x^3+5x^2+3x)/x", "= lim_{x->0} (5x+3)", "= 3"], "P-G"),
        (&["lim_{x->0+} x ln(x)", "= lim_{x->1+} ln(x)/(1/x)", "= 0"], "P-G"),
        (&["lim_{x->inf} (3x^2+1)/(x^2-5)", "= lim_{x->inf} (3x^2+2)/(x^2-5)", "= 3"], "P-G"),
        // The next exercise starts clean: its own slip is its own.
        (&["lim_{x->1} (x^2-1)/(x-1) = 3", "lim_{x->2} (x^2-4)/(x-2)", "= lim_{x->2} (x+2)", "= 5"], "RPGR"),
    ] {
        assert_eq!(marks(lines), want, "{lines:?}");
    }
    // A wrong line names what it was judged against, so a sure reading of
    // both can show it.
    let (_, deps) = check_with_deps(&["lim_{x->2} (x^2-4)/(x-2)", "= 5", "= 6"]);
    assert_eq!(deps[1..], [Some(vec![0]), Some(vec![0, 1])]);
}
