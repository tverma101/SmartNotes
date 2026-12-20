//! Temporary probe for PR #302's diagnostics workflow. Removed before review.
use crate::check::check;
use crate::math::check_step;

#[test]
fn diag_302_probe() {
    for lines in [
        &["(x - 5)/(x - 5) = 1", "|0| = 0"][..],
        &["(x - 5)/(x - 5) = 1", "0 = 0"][..],
        &["(x - 5)/(x - 5) = 1", "|3| = 3"][..],
        &["x = 1", "|0| = 0"][..],
        &["|0| = 0"][..],
        &["theta = pi/6", "theta = 5pi/6"][..],
        &["theta = pi/6"][..],
    ] {
        eprintln!("PROBE check {lines:?} => {:?}", check(lines).lines);
        eprintln!("PROBE words {lines:?} => {:?}", crate::words::checks(&lines.join("\n")));
    }
    for (a, b) in [
        ("theta = pi/6", "theta = pi/6"),
        ("theta = pi/6", "theta = 5pi/6"),
        ("lim_{y->2}(3x+1)=7", "lim_{y->2}(3x+1)=7"),
        ("", "lim_{y->2}(3x+1)=7"),
        ("x=2 1/2", "x=2, 1/2"),
    ] {
        eprintln!("PROBE step {a:?} -> {b:?} => {:?}", check_step(a, b));
    }
    eprintln!("PROBE polar(theta = pi/6) = {}", crate::math::is_polar_relation_line("theta = pi/6"));
}
