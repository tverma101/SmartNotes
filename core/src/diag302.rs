//! Temporary probe for PR #302's diagnostics workflow. Removed before review.
use crate::check::check;
use crate::math::check_step;

#[test]
fn diag_302_probe() {
    for lines in [
        &["(x-1)^2+y^2=16", "r = 4"][..],
        &["(x - 5)/(x - 5) = 1", "|0| = 0"][..],
        &["y^2 = 16", "y = 4 or y = -4"][..],
        &["x^2 + y^2 = 25", "2x + 2y dy/dx = 0", "x = 3", "y^2 = 16", "y = 4 or y = -4"][..],
    ] {
        eprintln!("PROBE check {lines:?} => {:?}", check(lines).lines);
    }
    for (a, b) in [
        ("(x-1)^2+y^2=16", "r = 4"),
        ("r = 4", "r = 4"),
        ("(x - 5)/(x - 5) = 1", "|0| = 0"),
        ("|0| = 0", "|0| = 0"),
        ("y^2 = 16", "y = 4 or y = -4"),
    ] {
        eprintln!("PROBE step {a:?} -> {b:?} => {:?}", check_step(a, b));
    }
    eprintln!("PROBE polar(r = 4) = {}", crate::math::is_polar_relation_line("r = 4"));
    eprintln!("PROBE conic(circle) = {} circle = {}", crate::math::is_conic_equation("(x-1)^2+y^2=16"), crate::math::is_circle_equation("(x-1)^2+y^2=16"));
}
