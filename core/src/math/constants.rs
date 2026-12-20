//! Exact constant claims: rational values behind a fractional power or a
//! written-base logarithm, folded constant logarithms, and polynomials in
//! `pi`. Each side is read as one exact value and the relation is decided
//! on those values; `pi` is never replaced by a decimal, and a value with
//! no exact form in this slice stays grey rather than being approximated.
//! A claim is self-contained: it is judged on its own line and never
//! against another line's solution set.

use super::*;

/// The largest written `pi` power this slice reads. Wider forms stay grey.
const MAX_PI_POWER: i32 = 8;

/// Checks one step whose current line is an exact constant claim, judged on
/// its own exact values, or None when the pair is outside this slice so
/// another lane may judge it. A variable line on either side keeps the
/// pair with the algebra lanes, exactly as the radical lane does.
pub(super) fn check(previous: &str, current: &str) -> Option<Step> {
    if previous.contains('x') || current.contains('x') {
        return None;
    }
    if !is_constant_claim(current) {
        return None;
    }
    Some(claim(current))
}

/// Judges one exact constant claim on its own two exact values. A claim
/// outside the bounded slice is grey by name, never a guess.
pub(super) fn claim(line: &str) -> Step {
    let unsupported = || Step::Unsupported(StepError::UnsupportedConstant);
    let ops = relation_ops(line);
    if ops.len() != 1 {
        return unsupported();
    }
    let Ok(parts) = operands(line, &ops) else {
        return unsupported();
    };
    let (Ok(left), Ok(right)) = (parse(parts[0]), parse(parts[1])) else {
        return unsupported();
    };
    let op = ops[0].2;

    // Both sides rational behind their written forms: `8^(1/3) = 2`,
    // `log_10(100) = 2`. The evidence is the two exact rationals.
    if let (Some(a), Some(b)) = (left.constant(), right.constant()) {
        return match order(a, b) {
            Some(order) if holds(op, order) => Step::Right,
            Some(_) => Step::Wrong {
                counterexample: Counterexample::numbers(a, b),
            },
            None => unsupported(),
        };
    }

    // Constant logarithms fold exactly through the derivative lane's
    // folding, so `ln(2) + ln(3) = ln(6)` meets. Only equality is decided;
    // an ordering of logarithms needs bounds this slice does not prove.
    // A pair this folding cannot decide falls through to the exact
    // value lane below rather than staying grey at once.
    if matches!(op, Op::Eq | Op::Ne) && (left.contains_log() || right.contains_log()) {
        if let Some(equal) = constant_log_equal(&left, &right) {
            if equal == matches!(op, Op::Eq) {
                return Step::Right;
            }
            if let (Some(left), Some(right)) =
                (constant_log_text(&left), constant_log_text(&right))
            {
                return Step::Wrong {
                    counterexample: Counterexample::quadratic(
                        AlgebraicEvidence::ConstantValues { left, right },
                    ),
                };
            }
        }
    }

    // A polynomial in `pi` with exact rational coefficients, as in
    // `pi*3^2 = 9pi`: `pi` stays a symbol and the coefficients decide.
    if matches!(op, Op::Eq | Op::Ne) && (left.has_pi() || right.has_pi()) {
        if let (Some(a), Some(b)) = (pi_polynomial(&left), pi_polynomial(&right)) {
            if (a == b) == matches!(op, Op::Eq) {
                return Step::Right;
            }
            return Step::Wrong {
                counterexample: Counterexample::quadratic(AlgebraicEvidence::ConstantValues {
                    left: pi_text(&a),
                    right: pi_text(&b),
                }),
            };
        }
    }

    // Both sides as exact constants: `2^(4/3) = 2*2^(1/3)`,
    // `sqrt(2)sqrt(3) = sqrt(6)`, `e^(ln(3)) = 3`, `ln(8)/ln(2) = 3`.
    // Equality is the one canonical form; a difference is proved only
    // by disjoint rigorous bounds, never by a differing decimal.
    if matches!(op, Op::Eq | Op::Ne) {
        if let (Some(a), Some(b)) = (const_value(&left), const_value(&right)) {
            let decided = match op {
                Op::Eq if a == b => Some(true),
                Op::Eq if a.proved_ne(&b) => Some(false),
                Op::Ne if a.proved_ne(&b) => Some(true),
                Op::Ne if a == b => Some(false),
                _ => None,
            };
            if let Some(holds) = decided {
                return if holds {
                    Step::Right
                } else {
                    Step::Wrong {
                        counterexample: Counterexample::quadratic(
                            AlgebraicEvidence::ConstantValues {
                                left: a.text(),
                                right: b.text(),
                            },
                        ),
                    }
                };
            }
        }
    }

    unsupported()
}

/// The exact order of two rationals, by their difference.
pub(super) fn order(a: Rational, b: Rational) -> Option<std::cmp::Ordering> {
    a.minus(b).map(|difference| difference.numer().cmp(&0))
}

pub(super) fn holds(op: Op, order: std::cmp::Ordering) -> bool {
    use std::cmp::Ordering;
    match op {
        Op::Eq => order == Ordering::Equal,
        Op::Ne => order != Ordering::Equal,
        Op::Lt => order == Ordering::Less,
        Op::Le => order != Ordering::Greater,
        Op::Gt => order == Ordering::Greater,
        Op::Ge => order != Ordering::Less,
    }
}

/// Reads one side as a polynomial in `pi` with exact rational coefficients,
/// or None for any other shape. Division is only by a nonzero constant,
/// written powers are small and non-negative; `sqrt`, logarithms, written
/// exponents and `e` stay outside this slice.
fn pi_polynomial(expr: &Expr) -> Option<Polynomial> {
    match expr {
        Expr::Number(value) => Some(Polynomial::constant(*value)),
        Expr::Pi => Some(Polynomial::variable()),
        Expr::Neg(inner) => pi_polynomial(inner)?.neg().ok(),
        Expr::Add(a, b) => pi_polynomial(a)?.add(&pi_polynomial(b)?).ok(),
        Expr::Sub(a, b) => pi_polynomial(a)?.sub(&pi_polynomial(b)?).ok(),
        Expr::Mul(a, b) => pi_polynomial(a)?.mul(&pi_polynomial(b)?).ok(),
        Expr::Div(a, b) => {
            let divisor = pi_polynomial(b)?;
            if !divisor.is_constant() || divisor.coeff(0).is_zero() {
                return None;
            }
            pi_polynomial(a)?.divide(divisor.coeff(0)).ok()
        }
        Expr::Pow(base, by) => {
            if !(0..=MAX_PI_POWER).contains(by) {
                return None;
            }
            let poly = pi_polynomial(base)?;
            if *by == 0 && poly.is_zero() {
                return None;
            }
            poly.pow(*by as u32).ok()
        }
        _ => None,
    }
}

/// The canonical exact text of a polynomial in `pi`, such as `9pi` or
/// `1/2pi^2 - pi`. Never a decimal.
fn pi_text(poly: &Polynomial) -> String {
    if poly.is_zero() {
        return "0".to_string();
    }
    let mut pieces = Vec::new();
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        let coefficient = poly.coeff(power);
        if coefficient.is_zero() {
            continue;
        }
        let negative = coefficient.numer() < 0;
        let magnitude = if negative {
            coefficient.negated().unwrap_or(coefficient)
        } else {
            coefficient
        };
        let body = match power {
            0 => rational_text(magnitude),
            1 if magnitude == Rational::ONE => "pi".to_string(),
            1 => format!("{}pi", rational_text(magnitude)),
            _ if magnitude == Rational::ONE => format!("pi^{power}"),
            _ => format!("{}pi^{power}", rational_text(magnitude)),
        };
        pieces.push((negative, body));
    }
    let mut out = String::new();
    for (index, (negative, body)) in pieces.iter().enumerate() {
        if index == 0 {
            if *negative {
                out.push('-');
            }
        } else if *negative {
            out.push_str(" - ");
        } else {
            out.push_str(" + ");
        }
        out.push_str(body);
    }
    out
}
