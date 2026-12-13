//! Limits that used to stay grey: plain continuity at untidy values,
//! growth of sums at infinity, one-sided signs deciding DNE, a
//! vanishing factor times a bounded one, wider spellings, and the
//! standard special limits. Every true line is green and its false
//! twin is red; nothing here is decided by a float.

use smartnotes::check::{check, LineState};

fn state(line: &str) -> Option<LineState> {
    check(&[line]).lines.into_iter().next()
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
fn a_rounded_limit_is_not_called_wrong() {
    for line in ["lim_{x->inf} (1+1/x)^x = 2.718", "lim_{x->2} sqrt(x)/2 = 0.707", "lim_{x->1/3} x = 0.333"] {
        assert!(!is_green(line) && !is_wrong(line), "{line}: {:?}", state(line));
    }
    for line in ["lim_{x->inf} (1+1/x)^x = 2.719", "lim_{x->2} x = 2.1"] {
        assert!(is_wrong(line), "{line}: {:?}", state(line));
    }
}
