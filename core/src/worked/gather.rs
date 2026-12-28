//! One product or quotient gathered the way it is written by hand: like
//! factors as one power, one number over another, nothing over a fraction.
//! `x^2 (1/(2 sqrt(x)))` becomes `(1/2) x sqrt(x)`, and
//! `-1/(2 sqrt(x))/sqrt(x)^2` becomes `-1/(2x sqrt(x))`.

use crate::insight::{degree, poly_of, render_poly};
use crate::math::{parse, Expr, Rational};

const MAX_POWER: i32 = 40;
/// Sums are only multiplied out while they stay short.
const MAX_SUM_DEGREE: usize = 4;

/// A number times powers of unlike factors, counted in halves so a square
/// root is one.
#[derive(Clone)]
struct Piece {
    number: Rational,
    powers: Vec<(Expr, i32)>,
}

/// How roots are written in the answer.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Roots {
    /// `x sqrt(x)`
    Signs,
    /// `x^(3/2)`
    Powers,
}

/// `e` gathered, or nothing when it holds a power this cannot gather.
pub(super) fn gathered(e: &Expr, roots: Roots) -> Option<Expr> {
    if matches!(e, Expr::Add(..) | Expr::Sub(..)) {
        if let Some(read) = short_poly(e) {
            return Some(read);
        }
    }
    let mut terms = Vec::new();
    sum(e, false, &mut terms)?;
    let mut total: Option<Expr> = None;
    for piece in terms.iter().filter(|p| !p.number.is_zero()) {
        let below = piece.number.numer() < 0;
        let size = if below { piece.number.negated()? } else { piece.number };
        let term = written(&Piece { number: size, powers: piece.powers.clone() }, roots);
        total = Some(match total {
            None if below => written(&Piece { number: piece.number, powers: piece.powers.clone() }, roots),
            None => term,
            Some(so_far) if below => Expr::Sub(Box::new(so_far), Box::new(term)),
            Some(so_far) => Expr::Add(Box::new(so_far), Box::new(term)),
        });
    }
    Some(total.unwrap_or(Expr::Number(Rational::ZERO)))
}

/// Whether `e` is one power of `x` that the plain power rule covers but
/// which is not written as one: `1/x^3`, `5/sqrt(x)`, `x sqrt(x)`.
pub(super) fn hidden_power(e: &Expr) -> bool {
    let Some(piece) = piece(e) else { return false };
    matches!(piece.powers.as_slice(), [(Expr::X, n)] if *n < 0 || n % 2 != 0)
}

/// The terms of a sum, like ones added together.
fn sum(e: &Expr, below: bool, out: &mut Vec<Piece>) -> Option<()> {
    match e {
        Expr::Add(a, b) => {
            sum(a, below, out)?;
            sum(b, below, out)
        }
        Expr::Sub(a, b) => {
            sum(a, below, out)?;
            sum(b, !below, out)
        }
        Expr::Neg(a) => sum(a, !below, out),
        _ => {
            let mut new = piece(e)?;
            if below {
                new.number = new.number.negated()?;
            }
            match out.iter_mut().find(|old| alike(&old.powers, &new.powers)) {
                Some(old) => old.number = old.number.plus(new.number)?,
                None => out.push(new),
            }
            Some(())
        }
    }
}

fn alike(a: &[(Expr, i32)], b: &[(Expr, i32)]) -> bool {
    a.len() == b.len() && a.iter().all(|p| b.contains(p))
}

fn piece(e: &Expr) -> Option<Piece> {
    let mut out = Piece { number: Rational::ONE, powers: Vec::new() };
    take(e, 2, &mut out)?;
    out.powers.retain(|(_, n)| *n != 0);
    Some(out)
}

/// Takes `e` to the power `halves / 2` into `out`.
fn take(e: &Expr, halves: i32, out: &mut Piece) -> Option<()> {
    if halves.unsigned_abs() > 2 * MAX_POWER as u32 {
        return None;
    }
    match e {
        Expr::Number(r) if halves % 2 == 0 => {
            for _ in 0..(halves / 2).unsigned_abs() {
                out.number = if halves > 0 { out.number.times(*r)? } else { out.number.over(*r)? };
            }
            Some(())
        }
        Expr::Neg(a) if halves % 2 == 0 => {
            if halves % 4 != 0 {
                out.number = out.number.negated()?;
            }
            take(a, halves, out)
        }
        Expr::Mul(a, b) if halves % 2 == 0 => {
            take(a, halves, out)?;
            take(b, halves, out)
        }
        Expr::Div(a, b) if halves % 2 == 0 => {
            take(a, halves, out)?;
            take(b, -halves, out)
        }
        Expr::Pow(a, n) => take(a, halves.checked_mul(*n)?, out),
        Expr::Sqrt(a) if halves % 2 == 0 => take(a, halves / 2, out),
        Expr::Exp(a, b) => match b.as_ref() {
            Expr::Number(r) if matches!(a.as_ref(), Expr::X) => {
                let halved = r.times(Rational::from_int(halves as i128))?;
                (halved.denom() == 1 && halved.numer().unsigned_abs() <= 2 * MAX_POWER as u128).then(|| add(out, Expr::X, halved.numer() as i32))
            }
            _ => {
                add(out, e.clone(), halves);
                Some(())
            }
        },
        Expr::Add(..) | Expr::Sub(..) => {
            let inner = plain_sum(e)?;
            if matches!(inner, Expr::Add(..) | Expr::Sub(..)) {
                add(out, inner, halves);
                Some(())
            } else {
                take(&inner, halves, out)
            }
        }
        _ => {
            add(out, e.clone(), halves);
            Some(())
        }
    }
}

/// A sum inside a product: multiplied out while it is a short polynomial,
/// its terms gathered otherwise.
fn plain_sum(e: &Expr) -> Option<Expr> {
    short_poly(e).or_else(|| gathered(e, Roots::Signs))
}

fn short_poly(e: &Expr) -> Option<Expr> {
    let poly = poly_of(e).filter(|p| degree(p).unwrap_or(0) <= MAX_SUM_DEGREE)?;
    // One already as short keeps the order it was written in: `1 - x^2`.
    let mut count = 0;
    let flat = flat_terms(e, &mut count) && count == poly.iter().filter(|c| !c.is_zero()).count();
    if flat { Some(e.clone()) } else { parse(&render_poly(&poly)).ok() }
}

/// Whether every term of a sum is one number, letter or power, counting them.
fn flat_terms(e: &Expr, count: &mut usize) -> bool {
    match e {
        Expr::Add(a, b) | Expr::Sub(a, b) => flat_terms(a, count) && flat_terms(b, count),
        Expr::Neg(a) => flat_terms(a, count),
        _ => {
            *count += 1;
            match e {
                Expr::Mul(a, b) => matches!(a.as_ref(), Expr::Number(_)) && one_power(b),
                _ => one_power(e),
            }
        }
    }
}

fn one_power(e: &Expr) -> bool {
    matches!(e, Expr::Number(_) | Expr::X) || matches!(e, Expr::Pow(b, n) if *n > 1 && matches!(b.as_ref(), Expr::X))
}

fn add(out: &mut Piece, base: Expr, halves: i32) {
    match out.powers.iter_mut().find(|(b, _)| *b == base) {
        Some((_, n)) => *n += halves,
        None => out.powers.push((base, halves)),
    }
}

fn written(piece: &Piece, roots: Roots) -> Expr {
    let number = |n: i128| Expr::Number(Rational::from_int(n));
    if roots == Roots::Powers {
        if let [(Expr::X, n)] = piece.powers.as_slice() {
            if n % 2 != 0 {
                if let Some(half) = Rational::new(*n as i128, 2) {
                    let power = Expr::Exp(Box::new(Expr::X), Box::new(Expr::Number(half)));
                    return if piece.number == Rational::ONE { power } else { Expr::Mul(Box::new(Expr::Number(piece.number)), Box::new(power)) };
                }
            }
        }
    }
    let (mut top, mut foot) = (Vec::new(), Vec::new());
    let minus = piece.number.numer() == -1 && piece.powers.iter().any(|(_, n)| *n > 0);
    if piece.number.numer() != 1 && !minus {
        top.push(number(piece.number.numer()));
    }
    if piece.number.denom() != 1 {
        foot.push(number(piece.number.denom()));
    }
    // Whole powers first, then the roots.
    for (base, n) in &piece.powers {
        match n.unsigned_abs() / 2 {
            0 => continue,
            1 => if *n > 0 { &mut top } else { &mut foot }.push(base.clone()),
            whole => if *n > 0 { &mut top } else { &mut foot }.push(Expr::Pow(Box::new(base.clone()), whole as i32)),
        }
    }
    for (base, n) in piece.powers.iter().filter(|(_, n)| n % 2 != 0) {
        if *n > 0 { &mut top } else { &mut foot }.push(Expr::Sqrt(Box::new(base.clone())));
    }
    let product = |parts: Vec<Expr>| parts.into_iter().reduce(|a, b| Expr::Mul(Box::new(a), Box::new(b)));
    let top = product(top).unwrap_or_else(|| number(1));
    let whole = match product(foot) {
        Some(foot) => Expr::Div(Box::new(top), Box::new(foot)),
        None => top,
    };
    if minus { Expr::Neg(Box::new(whole)) } else { whole }
}
