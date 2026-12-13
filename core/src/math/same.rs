//! Whether two integrals on one line down a page are the same, when neither
//! needs to be a rational function: `int 2x cos(x^2) dx` and, with `u = x^2`,
//! `int cos(u) du`. Everything is read in `x` by the time it gets here.

use super::definite::{apart_somewhere, certainly_apart, definite_expr, expr_rounds_to, said, unbroken_between};
use super::derivative::{calc_exprs_equal, collect_diff_restrictions, expr_restrictions, restrictions_all_covered, subst_x};
use super::*;

pub(super) enum Same {
    Yes,
    No(IntegralEvidence),
    Unknown,
}

/// Judges two written functions of `x`. Two that agree but are defined in
/// different places are `Unknown`.
pub(super) fn functions(left: &str, right: &str) -> Same {
    let (Ok(a), Ok(b)) = (parse(left), parse(right)) else {
        return Same::Unknown;
    };
    if calc_exprs_equal(&a, &b) {
        let covered = || {
            let (a, b) = (expr_restrictions(&a)?, expr_restrictions(&b)?);
            Some(restrictions_all_covered(&a, &b) && restrictions_all_covered(&b, &a))
        };
        return if covered() == Some(true) { Same::Yes } else { Same::Unknown };
    }
    if !apart_somewhere(&a, &a, &b) {
        return Same::Unknown;
    }
    let nice = |e: &Expr| crate::insight::render_nice(e);
    match (nice(&a), nice(&b)) {
        (Some(expected), Some(claimed)) => Same::No(IntegralEvidence::MethodSymbolic { expected, claimed }),
        _ => Same::Unknown,
    }
}

/// The derivative of a substitution's right side, as written text.
pub(super) fn slope(body: &str) -> Option<String> {
    let body = parse(body).ok()?;
    let mut limits = Vec::new();
    collect_diff_restrictions(&body, &mut limits);
    // `|x|` and the like have corners, where `du` says nothing.
    if !limits.is_empty() && !restrictions_all_covered(&expr_restrictions(&body)?, &limits) {
        return None;
    }
    Some(crate::insight::render_expr(&super::derivative::diff_expr(&body)?))
}

/// Whether the written bound `to` is the body's value at the bound `from`.
pub(super) fn bound_maps(body: &str, from: &str, to: &str) -> Option<bool> {
    let (body, from, to) = (parse(body).ok()?, parse(from).ok()?, parse(to).ok()?);
    if from.names_x() || to.names_x() {
        return None;
    }
    let value = subst_x(&body, &from);
    if calc_exprs_equal(&value, &to) {
        return Some(true);
    }
    certainly_apart(&value, &to).then_some(false)
}

/// Whether each function runs unbroken from one bound to the other.
pub(super) fn unbroken(functions: &[&str], lo: &str, hi: &str) -> bool {
    let read = |text: &str| parse(text).ok();
    let (Some(lo), Some(hi)) = (read(lo), read(hi)) else {
        return false;
    };
    functions.iter().all(|f| read(f).is_some_and(|f| unbroken_between(&f, &lo, &hi)))
}

/// The exact value of a definite integral whose integrand is read in `x`.
pub(super) fn integral_value(integrand: &str, lo: &str, hi: &str) -> Option<Expr> {
    definite_expr(&parse(integrand).ok()?, &parse(lo).ok()?, &parse(hi).ok()?)
}

/// The value of an evaluation bracket whose inside is read in `x`.
pub(super) fn bracket_value(inner: &str, lo: &str, hi: &str) -> Option<Expr> {
    let (inner, lo, hi) = (parse(inner).ok()?, parse(lo).ok()?, parse(hi).ok()?);
    if lo.names_x() || hi.names_x() {
        return None;
    }
    Some(Expr::Sub(Box::new(subst_x(&inner, &hi)), Box::new(subst_x(&inner, &lo))))
}

/// Judges two exact numbers. `written` is the second one as the page says it,
/// when it is one plain number, which may be a rounded one.
pub(super) fn numbers(a: &Expr, b: &Expr, written: Option<&str>) -> Same {
    if a.names_x() || b.names_x() {
        return Same::Unknown;
    }
    if calc_exprs_equal(a, b) {
        return Same::Yes;
    }
    if !certainly_apart(a, b) || written.is_some_and(|text| expr_rounds_to(a, text)) {
        return Same::Unknown;
    }
    match (said(a), written.map(str::to_string).or_else(|| said(b))) {
        (Some(actual), Some(claimed)) => Same::No(IntegralEvidence::ValueConst { actual, claimed }),
        _ => Same::Unknown,
    }
}
