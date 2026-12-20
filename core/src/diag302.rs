//! Temporary probe for PR #302's diagnostics workflow. Removed before review.
use crate::check::check;

#[test]
fn diag_302_probe() {
    let lines = ["given a = 3, b = 4, C = 90 deg", "c = 5", "sin(A) = 3/5", "A = 390 deg"];
    eprintln!("PROBE check {lines:?} => {:?}", check(&lines).lines);
    eprintln!("PROBE words {lines:?} => {:?}", crate::words::checks(&lines.join("\n")));
    eprintln!("PROBE unknown {:?}", crate::math::one_unknown(&lines).map(|u| u.written()));
    for at in 0..lines.len() {
        eprintln!("PROBE prefix {:?} => {:?}", &lines[..=at], check(&lines[..=at]).lines);
    }
}
