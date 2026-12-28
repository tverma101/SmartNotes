//! Definite integrals by the fundamental theorem, for integrands and values
//! the older exact lanes have no form for: `int_0^2 (x^2 - sin(x/2)) dx`.
//!
//! An antiderivative is looked for by the usual methods and then proved by
//! differentiating it. Both it and the integrand must hold together over the
//! whole interval, which is settled exactly or with rounded-outward interval
//! arithmetic. The value is compared with the claim as an exact form; it is
//! called wrong only when the two cannot be the same number.

use super::derivative::{calc_exprs_equal, calc_tidy, collect_diff_restrictions};
use super::integrals::interval_satisfies;
use super::*;

const MAX_DEPTH: usize = 6;

fn num(value: Rational) -> Expr {
    Expr::Number(value)
}

fn int(value: i128) -> Expr {
    num(Rational::from_int(value))
}

fn bx(expr: Expr) -> Box<Expr> {
    Box::new(expr)
}

fn neg(a: Expr) -> Expr {
    Expr::Neg(bx(a))
}

fn add(a: Expr, b: Expr) -> Expr {
    Expr::Add(bx(a), bx(b))
}

fn sub(a: Expr, b: Expr) -> Expr {
    Expr::Sub(bx(a), bx(b))
}

fn mul(a: Expr, b: Expr) -> Expr {
    match (&a, &b) {
        (Expr::Number(one), _) if *one == Rational::ONE => b,
        (_, Expr::Number(one)) if *one == Rational::ONE => a,
        _ => Expr::Mul(bx(a), bx(b)),
    }
}

fn div(a: Expr, b: Expr) -> Expr {
    match &b {
        Expr::Number(one) if *one == Rational::ONE => a,
        _ => Expr::Div(bx(a), bx(b)),
    }
}

fn ln_abs(a: Expr) -> Expr {
    Expr::Log { base: bx(Expr::E), arg: bx(Expr::Abs(bx(a))) }
}

/// An antiderivative of `f`, proved by differentiating it.
pub(crate) fn antiderivative(f: &Expr) -> Option<Expr> {
    let found = search(f, MAX_DEPTH)?;
    proves(&found, f).then_some(found)
}

pub(super) fn proves(candidate: &Expr, f: &Expr) -> bool {
    let Some(slope) = diff_expr(candidate) else {
        return false;
    };
    calc_exprs_equal(&slope, f)
        || calc_exprs_equal(&sqrt_rewritten(&slope), &sqrt_rewritten(f))
        || calc_exprs_equal(&trig_sq_rewritten(&slope), &trig_sq_rewritten(f))
        || calc_exprs_equal(
            &sincos_rewritten(&trig_sq_rewritten(&slope)),
            &sincos_rewritten(f),
        )
}

/// Every secant, cosecant, tangent and cotangent read through sine
/// and cosine: the equality prover settles nested fractions over
/// those two alone, where the four heads together defeat it.
fn sincos_rewritten(expr: &Expr) -> Expr {
    match expr {
        Expr::Sec(g) => Expr::Div(bx(num(Rational::ONE)), bx(Expr::Cos(bx(sincos_rewritten(g))))),
        Expr::Csc(g) => Expr::Div(bx(num(Rational::ONE)), bx(Expr::Sin(bx(sincos_rewritten(g))))),
        Expr::Tan(g) => Expr::Div(
            bx(Expr::Sin(bx(sincos_rewritten(g)))),
            bx(Expr::Cos(bx(sincos_rewritten(g)))),
        ),
        Expr::Cot(g) => Expr::Div(
            bx(Expr::Cos(bx(sincos_rewritten(g)))),
            bx(Expr::Sin(bx(sincos_rewritten(g)))),
        ),
        Expr::Neg(a) => Expr::Neg(bx(sincos_rewritten(a))),
        Expr::Add(a, b) => Expr::Add(bx(sincos_rewritten(a)), bx(sincos_rewritten(b))),
        Expr::Sub(a, b) => Expr::Sub(bx(sincos_rewritten(a)), bx(sincos_rewritten(b))),
        Expr::Mul(a, b) => Expr::Mul(bx(sincos_rewritten(a)), bx(sincos_rewritten(b))),
        Expr::Div(a, b) => Expr::Div(bx(sincos_rewritten(a)), bx(sincos_rewritten(b))),
        Expr::Pow(a, by) => Expr::Pow(bx(sincos_rewritten(a)), *by),
        Expr::Exp(a, b) => Expr::Exp(bx(sincos_rewritten(a)), bx(sincos_rewritten(b))),
        Expr::Sqrt(a) => Expr::Sqrt(bx(sincos_rewritten(a))),
        Expr::Abs(a) => Expr::Abs(bx(sincos_rewritten(a))),
        Expr::Log { base, arg } => Expr::Log {
            base: bx(sincos_rewritten(base)),
            arg: bx(sincos_rewritten(arg)),
        },
        Expr::Sin(a) => Expr::Sin(bx(sincos_rewritten(a))),
        Expr::Cos(a) => Expr::Cos(bx(sincos_rewritten(a))),
        Expr::Asin(a) => Expr::Asin(bx(sincos_rewritten(a))),
        Expr::Acos(a) => Expr::Acos(bx(sincos_rewritten(a))),
        Expr::Atan(a) => Expr::Atan(bx(sincos_rewritten(a))),
        Expr::Angle(a, unit) => Expr::Angle(bx(sincos_rewritten(a)), *unit),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
    }
}

/// `u^(1/2)` read as `sqrt(u)`: the same function wherever defined, so
/// a derivative written with fractional powers proves against a
/// square-root integrand (and the other way round).
fn sqrt_rewritten(expr: &Expr) -> Expr {
    match expr {
        Expr::Exp(base, by)
            if by.constant().is_some_and(|c| {
                c.times(Rational::from_int(2)) == Some(Rational::ONE)
            }) =>
        {
            Expr::Sqrt(bx(sqrt_rewritten(base)))
        }
        Expr::Neg(a) => Expr::Neg(bx(sqrt_rewritten(a))),
        Expr::Add(a, b) => Expr::Add(bx(sqrt_rewritten(a)), bx(sqrt_rewritten(b))),
        Expr::Sub(a, b) => Expr::Sub(bx(sqrt_rewritten(a)), bx(sqrt_rewritten(b))),
        Expr::Mul(a, b) => Expr::Mul(bx(sqrt_rewritten(a)), bx(sqrt_rewritten(b))),
        Expr::Div(a, b) => Expr::Div(bx(sqrt_rewritten(a)), bx(sqrt_rewritten(b))),
        Expr::Pow(a, by) => Expr::Pow(bx(sqrt_rewritten(a)), *by),
        Expr::Exp(a, b) => Expr::Exp(bx(sqrt_rewritten(a)), bx(sqrt_rewritten(b))),
        Expr::Sqrt(a) => Expr::Sqrt(bx(sqrt_rewritten(a))),
        Expr::Abs(a) => Expr::Abs(bx(sqrt_rewritten(a))),
        Expr::Log { base, arg } => Expr::Log {
            base: bx(sqrt_rewritten(base)),
            arg: bx(sqrt_rewritten(arg)),
        },
        Expr::Sin(a) => Expr::Sin(bx(sqrt_rewritten(a))),
        Expr::Cos(a) => Expr::Cos(bx(sqrt_rewritten(a))),
        Expr::Tan(a) => Expr::Tan(bx(sqrt_rewritten(a))),
        Expr::Sec(a) => Expr::Sec(bx(sqrt_rewritten(a))),
        Expr::Csc(a) => Expr::Csc(bx(sqrt_rewritten(a))),
        Expr::Cot(a) => Expr::Cot(bx(sqrt_rewritten(a))),
        Expr::Asin(a) => Expr::Asin(bx(sqrt_rewritten(a))),
        Expr::Acos(a) => Expr::Acos(bx(sqrt_rewritten(a))),
        Expr::Atan(a) => Expr::Atan(bx(sqrt_rewritten(a))),
        Expr::Angle(a, unit) => Expr::Angle(bx(sqrt_rewritten(a)), *unit),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
    }
}

/// `tan(g)^2` read as `sec(g)^2 - 1` and `cot(g)^2` as
/// `csc(g)^2 - 1`: exact identities wherever defined, and the step
/// the cube reductions need after differentiating.
fn trig_sq_rewritten(expr: &Expr) -> Expr {
    match expr {
        Expr::Pow(base, 2) => match base.as_ref() {
            Expr::Tan(g) => Expr::Sub(
                bx(Expr::Pow(bx(Expr::Sec(bx(trig_sq_rewritten(g)))), 2)),
                bx(num(Rational::ONE)),
            ),
            Expr::Cot(g) => Expr::Sub(
                bx(Expr::Pow(bx(Expr::Csc(bx(trig_sq_rewritten(g)))), 2)),
                bx(num(Rational::ONE)),
            ),
            other => Expr::Pow(bx(trig_sq_rewritten(other)), 2),
        },
        Expr::Neg(a) => Expr::Neg(bx(trig_sq_rewritten(a))),
        Expr::Add(a, b) => Expr::Add(bx(trig_sq_rewritten(a)), bx(trig_sq_rewritten(b))),
        Expr::Sub(a, b) => Expr::Sub(bx(trig_sq_rewritten(a)), bx(trig_sq_rewritten(b))),
        // A written product `tan(g) * tan(g)` is the same square: the
        // symbolic differentiator multiplies factors where a reader
        // writes a power, so pairs are gathered here too.
        Expr::Mul(..) => {
            let mut factors: Vec<&Expr> = Vec::new();
            flatten_mul(expr, &mut factors);
            let mut rewritten: Vec<Expr> =
                factors.iter().map(|f| trig_sq_rewritten(f)).collect();
            while let Some((at, other, arg, secant)) = squared_pair(&rewritten) {
                rewritten[other] = Expr::Sub(
                    bx(Expr::Pow(
                        bx(if secant {
                            Expr::Sec(bx(arg.clone()))
                        } else {
                            Expr::Csc(bx(arg.clone()))
                        }),
                        2,
                    )),
                    bx(num(Rational::ONE)),
                );
                rewritten.remove(at);
            }
            rebuild_mul(&rewritten)
        }
        Expr::Div(a, b) => Expr::Div(bx(trig_sq_rewritten(a)), bx(trig_sq_rewritten(b))),
        Expr::Pow(a, by) => Expr::Pow(bx(trig_sq_rewritten(a)), *by),
        Expr::Exp(a, b) => Expr::Exp(bx(trig_sq_rewritten(a)), bx(trig_sq_rewritten(b))),
        Expr::Sqrt(a) => Expr::Sqrt(bx(trig_sq_rewritten(a))),
        Expr::Abs(a) => Expr::Abs(bx(trig_sq_rewritten(a))),
        Expr::Log { base, arg } => Expr::Log {
            base: bx(trig_sq_rewritten(base)),
            arg: bx(trig_sq_rewritten(arg)),
        },
        Expr::Sin(a) => Expr::Sin(bx(trig_sq_rewritten(a))),
        Expr::Cos(a) => Expr::Cos(bx(trig_sq_rewritten(a))),
        Expr::Tan(a) => Expr::Tan(bx(trig_sq_rewritten(a))),
        Expr::Sec(a) => Expr::Sec(bx(trig_sq_rewritten(a))),
        Expr::Csc(a) => Expr::Csc(bx(trig_sq_rewritten(a))),
        Expr::Cot(a) => Expr::Cot(bx(trig_sq_rewritten(a))),
        Expr::Asin(a) => Expr::Asin(bx(trig_sq_rewritten(a))),
        Expr::Acos(a) => Expr::Acos(bx(trig_sq_rewritten(a))),
        Expr::Atan(a) => Expr::Atan(bx(trig_sq_rewritten(a))),
        Expr::Angle(a, unit) => Expr::Angle(bx(trig_sq_rewritten(a)), *unit),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => expr.clone(),
    }
}

/// Two equal tangent or cotangent factors in a product, with the
/// secant or cosecant head their square rewrites to.
fn squared_pair(factors: &[Expr]) -> Option<(usize, usize, Expr, bool)> {
    let head = |expr: &Expr| -> Option<(Expr, bool)> {
        match expr {
            Expr::Tan(arg) => Some(((**arg).clone(), true)),
            Expr::Cot(arg) => Some(((**arg).clone(), false)),
            _ => None,
        }
    };
    for (at, factor) in factors.iter().enumerate() {
        let Some((arg, secant)) = head(factor) else {
            continue;
        };
        for (other, cand) in factors.iter().enumerate().skip(at + 1) {
            if head(cand).is_some_and(|(found, sec)| found == arg && sec == secant) {
                return Some((at, other, arg, secant));
            }
        }
    }
    None
}

fn search(f: &Expr, depth: usize) -> Option<Expr> {
    let depth = depth.checked_sub(1)?;
    if !f.names_x() {
        return Some(mul(f.clone(), Expr::X));
    }
    match f {
        Expr::Add(a, b) => return Some(add(search(a, depth + 1)?, search(b, depth + 1)?)),
        Expr::Sub(a, b) => return Some(sub(search(a, depth + 1)?, search(b, depth + 1)?)),
        Expr::Neg(a) => return Some(neg(search(a, depth + 1)?)),
        _ => {}
    }
    // Constants of any kind wait outside.
    let (over, under) = fraction(f);
    let (still, moving): (Vec<Expr>, Vec<Expr>) = over.into_iter().partition(|e| !e.names_x());
    let (still_under, under): (Vec<Expr>, Vec<Expr>) = under.into_iter().partition(|e| !e.names_x());
    let body = div(rebuild_mul(&moving), rebuild_mul(&under));
    let found = search_body(&body, &moving, &under, depth)?;
    Some(div(mul(rebuild_mul(&still), found), rebuild_mul(&still_under)))
}

/// The factors above and below the line.
fn fraction(f: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    fn gather(f: &Expr, up: bool, over: &mut Vec<Expr>, under: &mut Vec<Expr>) {
        let mut factors = Vec::new();
        flatten_mul(f, &mut factors);
        for factor in factors {
            match factor {
                Expr::Div(a, b) => {
                    gather(a, up, over, under);
                    gather(b, !up, over, under);
                }
                Expr::Pow(base, by) if *by < 0 => {
                    let flipped = match by.checked_neg() {
                        Some(1) => (**base).clone(),
                        Some(by) => Expr::Pow(base.clone(), by),
                        None => factor.clone(),
                    };
                    if up { under.push(flipped) } else { over.push(flipped) }
                }
                other => if up { over.push(other.clone()) } else { under.push(other.clone()) },
            }
        }
    }
    let (mut over, mut under) = (Vec::new(), Vec::new());
    gather(f, true, &mut over, &mut under);
    (over, under)
}

fn search_body(f: &Expr, over: &[Expr], under: &[Expr], depth: usize) -> Option<Expr> {
    let good = |found: Option<Expr>| found.filter(|found| proves(found, f));
    good(antiderivative_candidate(f))
        .or_else(|| good(crate::worked::antiderivative(f)))
        .or_else(|| good(over_quadratic(f)))
        .or_else(|| good(wave_square(f)))
        .or_else(|| good(substitution(over, under)))
        .or_else(|| good(growing_wave(over, under)))
        .or_else(|| good(half_disc(f)))
        .or_else(|| good(slanted(over, under)))
        .or_else(|| good(odd_wave(over, under, depth)))
        .or_else(|| good(gathered(over, under, depth)))
        .or_else(|| good(by_parts(over, under, depth)))
        .or_else(|| good(opened(over, under, depth)))
        .or_else(|| good(shifted(f, depth)))
}

/// `(p x + q)/(a x^2 + b x + c)` and a polynomial over a linear or quadratic.
fn over_quadratic(f: &Expr) -> Option<Expr> {
    let function = RationalFunction::from_expr(f).ok()?;
    let below = &function.denominator;
    let degree = below.degree()?;
    if !(1..=2).contains(&degree) {
        return None;
    }
    let (whole, rest) = function.numerator.div_rem(below).ok()?;
    let whole = antiderivative_candidate(&poly_to_expr(&whole)).unwrap_or(int(0));
    let (p, q) = (rest.coeff(1), rest.coeff(0));
    if degree == 1 {
        let part = mul(num(q.over(below.coeff(1))?), ln_abs(poly_to_expr(below)));
        return Some(add(whole, part));
    }
    let (a, b, c) = (below.coeff(2), below.coeff(1), below.coeff(0));
    let two = Rational::from_int(2);
    let disc = b.times(b)?.minus(Rational::from_int(4).times(a)?.times(c)?)?;
    if disc.numer() > 0 {
        // Two different rational roots: one logarithm for each.
        let roots = rational_roots(below).ok()?;
        let [r, s] = roots.as_slice() else {
            return None;
        };
        let part = |at: Rational, other: Rational| -> Option<Expr> {
            let weight = p.times(at)?.plus(q)?.over(a.times(at.minus(other)?)?)?;
            Some(mul(num(weight), ln_abs(sub(Expr::X, num(at)))))
        };
        return Some(add(whole, add(part(*r, *s)?, part(*s, *r)?)));
    }
    if disc.is_zero() {
        return None;
    }
    let root = Expr::Sqrt(bx(num(disc.negated()?)));
    let slope = add(mul(num(two.times(a)?), Expr::X), num(b));
    let log = mul(num(p.over(two.times(a)?)?), ln_abs(poly_to_expr(below)));
    let left = q.minus(p.times(b)?.over(two.times(a)?)?)?.times(two)?;
    let angle = mul(div(num(left), root.clone()), Expr::Atan(bx(div(slope, root))));
    Some(add(whole, add(log, angle)))
}

/// Squares of waves, by parts and back round, with a straight inside.
fn wave_square(f: &Expr) -> Option<Expr> {
    let Expr::Pow(base, 2) = f else {
        return None;
    };
    let (Expr::Sin(arg) | Expr::Cos(arg) | Expr::Tan(arg) | Expr::Cot(arg)) = &**base else {
        return None;
    };
    let inside = Polynomial::from_expr(arg).ok()?;
    if inside.degree() != Some(1) {
        return None;
    }
    let per = num(Rational::ONE.over(inside.coeff(1))?);
    let half = |e: Expr| div(e, int(2));
    let product = mul(per.clone(), mul(Expr::Sin(arg.clone()), Expr::Cos(arg.clone())));
    Some(match &**base {
        Expr::Sin(_) => half(sub(Expr::X, product)),
        Expr::Cos(_) => half(add(Expr::X, product)),
        Expr::Tan(_) => sub(mul(per, (**base).clone()), Expr::X),
        _ => neg(add(mul(per, (**base).clone()), Expr::X)),
    })
}

/// The same value with every `sin(u) cos(u)` as `sin(2u)/2`, which is how a
/// square of a wave is usually written down.
fn doubled(expr: &Expr) -> Expr {
    let two = |a: &Expr| doubled(a);
    match expr {
        Expr::Add(a, b) => add(two(a), two(b)),
        Expr::Sub(a, b) => sub(two(a), two(b)),
        Expr::Neg(a) => neg(two(a)),
        Expr::Div(a, b) => div(two(a), b.as_ref().clone()),
        Expr::Mul(a, b) => match (&**a, &**b) {
            (Expr::Sin(u), Expr::Cos(v)) if u == v => {
                div(Expr::Sin(bx(mul(int(2), (**u).clone()))), int(2))
            }
            _ => mul(two(a), two(b)),
        },
        other => other.clone(),
    }
}

/// `c g' h(g)` for any inside `g`: `ln(x)/x`, `sin(x) cos(x)`, `e^x/(1+e^x)`.
fn substitution(over: &[Expr], under: &[Expr]) -> Option<Expr> {
    let all = over.iter().map(|f| (f, false)).chain(under.iter().map(|f| (f, true)));
    for (at, (factor, below)) in all.enumerate() {
        // The outside as a power of `g`, or a function of it.
        let (inside, power) = match factor {
            Expr::Pow(g, by) => ((**g).clone(), Some(Rational::from_int(i128::from(*by)))),
            Expr::Sqrt(g) => ((**g).clone(), Rational::new(1, 2)),
            Expr::Exp(g, by) if g.names_x() => ((**g).clone(), Some(by.constant()?)),
            other => (other.clone(), Some(Rational::ONE)),
        };
        let power = if below { power?.negated()? } else { power? };
        let above: Vec<Expr> =
            over.iter().enumerate().filter(|(i, _)| *i != at).map(|(_, f)| f.clone()).collect();
        let beneath: Vec<Expr> = under
            .iter()
            .enumerate()
            .filter(|(i, _)| i + over.len() != at)
            .map(|(_, f)| f.clone())
            .collect();
        let rest = div(rebuild_mul(&above), rebuild_mul(&beneath));
        let mut tries = vec![(
            inside.clone(),
            if power == Rational::from_int(-1) {
                ln_abs(inside.clone())
            } else {
                let next = power.plus(Rational::ONE)?;
                div(raised(&inside, next)?, num(next))
            },
        )];
        if power == Rational::ONE {
            tries.extend(match factor {
                Expr::Exp(base, g) if matches!(**base, Expr::E) => {
                    Some(((**g).clone(), factor.clone()))
                }
                Expr::Sin(g) => Some(((**g).clone(), neg(Expr::Cos(g.clone())))),
                Expr::Cos(g) => Some(((**g).clone(), Expr::Sin(g.clone()))),
                Expr::Tan(g) => Some(((**g).clone(), neg(ln_abs(Expr::Cos(g.clone()))))),
                Expr::Cot(g) => Some(((**g).clone(), ln_abs(Expr::Sin(g.clone())))),
                Expr::Sec(g) => {
                    let sum = add(factor.clone(), Expr::Tan(g.clone()));
                    Some(((**g).clone(), ln_abs(sum)))
                }
                Expr::Csc(g) => {
                    let sum = add(factor.clone(), Expr::Cot(g.clone()));
                    Some(((**g).clone(), neg(ln_abs(sum))))
                }
                _ => None,
            });
        }
        // The cube reductions, for a cubed secant or cosecant factor.
        if power == Rational::from_int(3) {
            let cube = match &inside {
                Expr::Sec(g) => {
                    let pair = mul(inside.clone(), Expr::Tan(g.clone()));
                    let total = add(pair, ln_abs(add(inside.clone(), Expr::Tan(g.clone()))));
                    Some(((**g).clone(), div(total, num(Rational::from_int(2)))))
                }
                Expr::Csc(g) => {
                    let pair = mul(inside.clone(), Expr::Cot(g.clone()));
                    let total = add(
                        neg(pair),
                        neg(ln_abs(add(inside.clone(), Expr::Cot(g.clone())))),
                    );
                    Some(((**g).clone(), div(total, num(Rational::from_int(2)))))
                }
                _ => None,
            };
            if let Some(try_) = cube {
                tries.push(try_);
            }
        }
        for (g, whole) in tries {
            if let Some(c) = diff_expr(&g).and_then(|slope| ratio(&rest, &slope)) {
                return Some(mul(num(c), whole));
            }
        }
    }
    None
}

fn raised(base: &Expr, power: Rational) -> Option<Expr> {
    Some(match (power.numer(), power.denom()) {
        (1, 1) => base.clone(),
        (by, 1) => Expr::Pow(bx(base.clone()), i32::try_from(by).ok()?),
        _ => Expr::Exp(bx(base.clone()), bx(num(power))),
    })
}

/// The number `c` with `a = c b`, guessed from one point and then proved.
fn ratio(a: &Expr, b: &Expr) -> Option<Rational> {
    let guess = [0.37, 1.43, -0.61, 2.71].into_iter().find_map(|at| {
        let at = Span::at(at);
        let (top, bottom) = (span(a, at)?.middle(), span(b, at)?.middle());
        (bottom.abs() > 1e-9 && top.is_finite()).then_some(top / bottom)
    })?;
    let c = (1..=64i128).find_map(|d| {
        let n = (guess * d as f64).round();
        ((guess * d as f64 - n).abs() < 1e-7 && n.abs() < 1e6 && n != 0.0)
            .then(|| Rational::new(n as i128, d))
            .flatten()
    })?;
    calc_exprs_equal(a, &mul(num(c), b.clone())).then_some(c)
}

/// `e^(a x) sin(b x)` and its cosine twin.
fn growing_wave(over: &[Expr], under: &[Expr]) -> Option<Expr> {
    let ([a, b], []) = (over, under) else {
        return None;
    };
    let (growth, wave) = if matches!(a, Expr::Exp(..)) { (a, b) } else { (b, a) };
    let Expr::Exp(base, by) = growth else {
        return None;
    };
    let (Expr::Sin(arg) | Expr::Cos(arg)) = wave else {
        return None;
    };
    if !matches!(**base, Expr::E) {
        return None;
    }
    let slope = |e: &Expr| {
        let poly = Polynomial::from_expr(e).ok()?;
        (poly.degree() == Some(1)).then(|| poly.coeff(1))
    };
    let (a, b) = (slope(by)?, slope(arg)?);
    let (sine, cosine) = (Expr::Sin(arg.clone()), Expr::Cos(arg.clone()));
    let inner = if matches!(wave, Expr::Sin(_)) {
        sub(mul(num(a), sine), mul(num(b), cosine))
    } else {
        add(mul(num(a), cosine), mul(num(b), sine))
    };
    let size = a.times(a)?.plus(b.times(b)?)?;
    Some(div(mul(growth.clone(), inner), num(size)))
}

/// `sec u tan u` and `csc u cot u`, the slopes of `sec u` and `-csc u`.
fn slanted(over: &[Expr], under: &[Expr]) -> Option<Expr> {
    let ([a, b], []) = (over, under) else {
        return None;
    };
    let pair = |a: &Expr, b: &Expr| match (a, b) {
        (Expr::Sec(u), Expr::Tan(v)) if u == v => Some((line(u)?.0, a.clone())),
        (Expr::Csc(u), Expr::Cot(v)) if u == v => Some((line(u)?.0.negated()?, a.clone())),
        _ => None,
    };
    let (per, wave) = pair(a, b).or_else(|| pair(b, a))?;
    Some(div(wave, num(per)))
}

/// An odd power of a wave, all but one of them turned into its twin.
fn odd_wave(over: &[Expr], under: &[Expr], depth: usize) -> Option<Expr> {
    let at = over.iter().position(
        |f| matches!(f, Expr::Pow(base, 3 | 5) if matches!(**base, Expr::Sin(_) | Expr::Cos(_))),
    )?;
    let Expr::Pow(wave, by) = &over[at] else {
        return None;
    };
    let twin = match &**wave {
        Expr::Sin(a) => Expr::Cos(a.clone()),
        Expr::Cos(a) => Expr::Sin(a.clone()),
        _ => return None,
    };
    let square = sub(int(1), Expr::Pow(bx(twin.clone()), 2));
    let mut rest = over.to_vec();
    rest[at] = (**wave).clone();
    rest.push(if *by == 3 { square } else { Expr::Pow(bx(square), 2) });
    search(&div(rebuild_mul(&rest), rebuild_mul(under)), depth)
}

/// `sqrt(r^2 - x^2)`, the top of a circle.
fn half_disc(f: &Expr) -> Option<Expr> {
    let Expr::Sqrt(inside) = f else {
        return None;
    };
    let poly = Polynomial::from_expr(inside).ok()?;
    let circle = poly.degree() == Some(2)
        && poly.coeff(2) == Rational::from_int(-1)
        && poly.coeff(1).is_zero();
    let size = poly.coeff(0);
    let root = |n: i128| (1..=1000i128).find(|r| r * r == n);
    let r = Rational::new(root(size.numer())?, root(size.denom())?).filter(|_| circle)?;
    let triangle = mul(Expr::X, f.clone());
    let sector = mul(num(size), Expr::Asin(bx(div(Expr::X, num(r)))));
    Some(div(add(triangle, sector), int(2)))
}

/// The straight line `a x + b` an expression is, when it is one.
fn line(expr: &Expr) -> Option<(Rational, Rational)> {
    let poly = Polynomial::from_expr(expr).ok()?;
    (poly.degree() == Some(1)).then(|| (poly.coeff(1), poly.coeff(0)))
}

/// `x^2 sqrt(x)` as the one power it is.
fn gathered(over: &[Expr], under: &[Expr], depth: usize) -> Option<Expr> {
    let power = |f: &Expr| match f {
        Expr::X => Some(Rational::ONE),
        Expr::Pow(base, by) if matches!(**base, Expr::X) => Some(Rational::from_int(i128::from(*by))),
        Expr::Sqrt(base) if matches!(**base, Expr::X) => Rational::new(1, 2),
        Expr::Exp(base, by) if matches!(**base, Expr::X) => by.constant(),
        _ => None,
    };
    let (mut total, mut count) = (Rational::ZERO, 0);
    let (mut above, mut below) = (Vec::new(), Vec::new());
    for (f, up) in over.iter().map(|f| (f, true)).chain(under.iter().map(|f| (f, false))) {
        match power(f) {
            Some(by) if up => total = total.plus(by)?,
            Some(by) => total = total.minus(by)?,
            None if up => above.push(f.clone()),
            None => below.push(f.clone()),
        }
        count += i32::from(power(f).is_some());
    }
    if count == 0 {
        return None;
    }
    if above.is_empty() && below.is_empty() {
        let next = total.plus(Rational::ONE)?;
        return if next.is_zero() {
            Some(ln_abs(Expr::X))
        } else {
            Some(div(raised(&Expr::X, next)?, num(next)))
        };
    }
    if count == 1 {
        return None;
    }
    if total.numer() < 0 {
        below.push(raised(&Expr::X, total.negated()?)?);
    } else if !total.is_zero() {
        above.push(raised(&Expr::X, total)?);
    }
    search(&div(rebuild_mul(&above), rebuild_mul(&below)), depth)
}

/// `u v - int v u'`, with `u` a logarithm or an inverse wave, or else a
/// polynomial beside a wave or an exponential.
fn by_parts(over: &[Expr], under: &[Expr], depth: usize) -> Option<Expr> {
    let falls = |f: &Expr| matches!(f, Expr::Log { .. } | Expr::Atan(_) | Expr::Asin(_) | Expr::Acos(_));
    let turns = |f: &Expr| match f {
        Expr::Exp(base, by) => !base.names_x() && line(by).is_some(),
        Expr::Pow(base, 2) => matches!(&**base, Expr::Sin(by) | Expr::Cos(by) if line(by).is_some()),
        Expr::Sin(by) | Expr::Cos(by) => line(by).is_some(),
        _ => false,
    };
    let at = over.iter().position(falls).or_else(|| {
        (under.is_empty() && over.iter().filter(|f| turns(f)).count() == 1)
            .then(|| over.iter().position(|f| Polynomial::from_expr(f).is_ok()))
            .flatten()
    })?;
    let mut rest = over.to_vec();
    let u = rest.remove(at);
    let v = search(&div(rebuild_mul(&rest), rebuild_mul(under)), depth)?;
    let slope = calc_neat(&mul(v.clone(), diff_expr(&u)?));
    Some(sub(mul(u, v), search(&slope, depth)?))
}

/// A rational function in lowest terms, and anything else as it stands.
fn calc_neat(expr: &Expr) -> Expr {
    match RationalFunction::from_expr(expr) {
        Ok(f) => div(poly_to_expr(&f.numerator), poly_to_expr(&f.denominator)),
        Err(_) => expr.clone(),
    }
}

/// `u = a x + b` put through the whole integrand: `x sqrt(x + 1)` is
/// `(u - 1) sqrt(u)`.
fn shifted(f: &Expr, depth: usize) -> Option<Expr> {
    fn inside(f: &Expr) -> Option<&Expr> {
        let (base, deeper) = match f {
            Expr::Sqrt(base) | Expr::Exp(base, _) | Expr::Pow(base, _) => (Some(&**base), None),
            Expr::Div(a, b) if line(b).is_some_and(|(_, b)| !b.is_zero()) => (Some(&**b), Some(&**a)),
            Expr::Log { arg, .. } => (Some(&**arg), None),
            Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Add(a, b) | Expr::Sub(a, b) => {
                return inside(a).or_else(|| inside(b));
            }
            Expr::Neg(a) => (None, Some(&**a)),
            _ => (None, None),
        };
        base.filter(|g| !matches!(g, Expr::X) && line(g).is_some())
            .or_else(|| deeper.and_then(inside))
    }
    let g = inside(f)?.clone();
    let (a, b) = line(&g)?;
    let back = div(sub(Expr::X, num(b)), num(a));
    let moved = straightened(&subst_x(f, &back));
    let found = search(&moved, depth)?;
    Some(div(subst_x(&found, &g), num(a)))
}

/// Every polynomial part multiplied out.
fn straightened(expr: &Expr) -> Expr {
    if let Ok(poly) = Polynomial::from_expr(expr) {
        return poly_to_expr(&poly);
    }
    let go = |a: &Expr| bx(straightened(a));
    match expr {
        Expr::Neg(a) => Expr::Neg(go(a)),
        Expr::Add(a, b) => Expr::Add(go(a), go(b)),
        Expr::Sub(a, b) => Expr::Sub(go(a), go(b)),
        Expr::Mul(a, b) => Expr::Mul(go(a), go(b)),
        Expr::Div(a, b) => Expr::Div(go(a), go(b)),
        Expr::Pow(a, by) => Expr::Pow(go(a), *by),
        Expr::Exp(a, by) => Expr::Exp(go(a), go(by)),
        Expr::Log { base, arg } => Expr::Log { base: base.clone(), arg: go(arg) },
        Expr::Sqrt(a) => Expr::Sqrt(go(a)),
        Expr::Abs(a) => Expr::Abs(go(a)),
        Expr::Sin(a) => Expr::Sin(go(a)),
        Expr::Cos(a) => Expr::Cos(go(a)),
        Expr::Tan(a) => Expr::Tan(go(a)),
        Expr::Atan(a) => Expr::Atan(go(a)),
        other => other.clone(),
    }
}

/// A sum on top shared out over everything else.
fn opened(over: &[Expr], under: &[Expr], depth: usize) -> Option<Expr> {
    let at = over.iter().position(|f| {
        matches!(f, Expr::Add(..) | Expr::Sub(..))
            || matches!(f, Expr::Pow(base, 2..=4) if matches!(**base, Expr::Add(..) | Expr::Sub(..)))
    })?;
    let mut rest: Vec<Expr> = over.to_vec();
    let sum = match rest.remove(at) {
        Expr::Pow(base, by) => {
            rest.push(if by == 2 { (*base).clone() } else { Expr::Pow(base.clone(), by - 1) });
            *base
        }
        sum => sum,
    };
    let with = |part: &Expr| {
        let mut top = vec![part.clone()];
        top.extend(rest.iter().cloned());
        search(&div(rebuild_mul(&top), rebuild_mul(under)), depth)
    };
    match &sum {
        Expr::Add(a, b) => Some(add(with(a)?, with(b)?)),
        Expr::Sub(a, b) => Some(sub(with(a)?, with(b)?)),
        _ => None,
    }
}

/// A range of real numbers certain to hold a value. Every result is widened
/// past what rounding could have lost. An end at zero is kept as it is: sums
/// round to zero only when they are zero, and `lost` turns away the rest.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Span {
    lo: f64,
    hi: f64,
}

impl Span {
    pub(super) fn at(value: f64) -> Self {
        Span { lo: value, hi: value }
    }

    fn wide(lo: f64, hi: f64) -> Option<Self> {
        let slack = |v: f64| if v == 0.0 { 0.0 } else { v.abs() * 1e-14 + 1e-300 };
        let out = Span { lo: lo - slack(lo), hi: hi + slack(hi) };
        (out.lo.is_finite() && out.hi.is_finite() && lo <= hi).then_some(out)
    }

    /// Whether a value too small to write came out as zero.
    fn lost(from: f64, to: f64) -> bool {
        from != 0.0 && to == 0.0
    }

    pub(super) fn middle(self) -> f64 {
        self.lo / 2.0 + self.hi / 2.0
    }

    pub(crate) fn apart(self, other: Self) -> bool {
        self.hi < other.lo || other.hi < self.lo
    }

    fn join(self, other: Self) -> Self {
        Span { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    fn times(self, o: Self) -> Option<Self> {
        let ends = [(self.lo, o.lo), (self.lo, o.hi), (self.hi, o.lo), (self.hi, o.hi)];
        if ends.iter().any(|(a, b)| Span::lost(*a * b.signum(), a * b) && *b != 0.0) {
            return None;
        }
        let all = ends.map(|(a, b)| a * b);
        Span::wide(all.iter().copied().fold(f64::INFINITY, f64::min), all.iter().copied().fold(f64::NEG_INFINITY, f64::max))
    }

    fn over(self, o: Self) -> Option<Self> {
        if o.lo <= 0.0 && o.hi >= 0.0 {
            return None;
        }
        self.times(Span::wide(1.0 / o.hi, 1.0 / o.lo)?)
    }

    fn rising(self, f: impl Fn(f64) -> f64) -> Option<Self> {
        Span::wide(f(self.lo), f(self.hi))
    }

    fn power(self, by: i32) -> Option<Self> {
        // `0^0` has no value.
        if by == 0 && self.lo <= 0.0 && self.hi >= 0.0 {
            return None;
        }
        let size = i32::try_from(by.unsigned_abs()).ok()?;
        if Span::lost(self.lo, self.lo.powi(size)) || Span::lost(self.hi, self.hi.powi(size)) {
            return None;
        }
        let mut out = if size % 2 == 0 && self.lo < 0.0 {
            let far = self.lo.abs().max(self.hi.abs());
            let near = if self.hi >= 0.0 { 0.0 } else { self.hi.abs() };
            Span::wide(near.powi(size), far.powi(size))?
        } else {
            Span::wide(self.lo.powi(size), self.hi.powi(size))?
        };
        // Repeated squaring loses a little more for each factor.
        let loss = f64::from(size) * 1e-15;
        out = Span { lo: out.lo - out.lo.abs() * loss, hi: out.hi + out.hi.abs() * loss };
        if by < 0 { Span::at(1.0).over(out) } else { Some(out) }
    }

    /// Sine, or cosine as sine a quarter turn on.
    fn wave(self, quarter: f64) -> Option<Self> {
        use std::f64::consts::{FRAC_PI_2, PI, TAU};
        if self.lo.abs().max(self.hi.abs()) > 1e6 {
            return Some(Span { lo: -1.0, hi: 1.0 });
        }
        let from = self.lo + quarter * FRAC_PI_2 - 1e-9;
        let to = self.hi + quarter * FRAC_PI_2 + 1e-9;
        let holds = |peak: f64| ((from - peak) / TAU).ceil() * TAU + peak <= to;
        let value = |v: f64| if quarter == 0.0 { v.sin() } else { v.cos() };
        let (a, b) = (value(self.lo), value(self.hi));
        let slack = 1e-14;
        Some(Span {
            lo: if holds(FRAC_PI_2 + PI) { -1.0 } else { a.min(b) - slack },
            hi: if holds(FRAC_PI_2) { 1.0 } else { a.max(b) + slack },
        })
    }
}

/// Whether `expr` certainly has no value at the closed value `at`.
pub(crate) fn no_value_at(expr: &Expr, at: &Expr) -> bool {
    span(at, Span::at(0.0)).is_some_and(|at| valueless(expr, at))
}

/// Whether the written expression certainly has no value at `at`: a
/// logarithm of nothing above zero, a root of a negative, a zero below.
pub(super) fn valueless(expr: &Expr, at: Span) -> bool {
    let inside = |e: &Expr| span(e, at);
    match expr {
        Expr::Number(_) | Expr::X | Expr::E | Expr::Pi => false,
        Expr::Log { base, arg } => inside(arg).is_some_and(|v| v.hi <= 0.0) || valueless(base, at) || valueless(arg, at),
        Expr::Sqrt(a) => inside(a).is_some_and(|v| v.hi < 0.0) || valueless(a, at),
        Expr::Div(a, b) => inside(b).is_some_and(|v| v.lo == 0.0 && v.hi == 0.0) || valueless(a, at) || valueless(b, at),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Exp(a, b) => valueless(a, at) || valueless(b, at),
        Expr::Neg(a) | Expr::Abs(a) | Expr::Pow(a, _) | Expr::Angle(a, _) => valueless(a, at),
        Expr::Sin(a) | Expr::Cos(a) | Expr::Tan(a) | Expr::Sec(a) | Expr::Csc(a) | Expr::Cot(a) => valueless(a, at),
        Expr::Asin(a) | Expr::Acos(a) | Expr::Atan(a) => valueless(a, at),
    }
}

/// The range of `expr` as `x` runs over `at`, or `None` where it might not be
/// defined.
pub(crate) fn span(expr: &Expr, at: Span) -> Option<Span> {
    let one = Span::at(1.0);
    Some(match expr {
        Expr::Number(value) => {
            let value = value.numer() as f64 / value.denom() as f64;
            Span::wide(value, value)?
        }
        Expr::X => at,
        Expr::E => Span::wide(std::f64::consts::E, std::f64::consts::E)?,
        Expr::Pi => Span::wide(std::f64::consts::PI, std::f64::consts::PI)?,
        Expr::Neg(a) => {
            let a = span(a, at)?;
            Span { lo: -a.hi, hi: -a.lo }
        }
        Expr::Add(a, b) => {
            let (a, b) = (span(a, at)?, span(b, at)?);
            Span::wide(a.lo + b.lo, a.hi + b.hi)?
        }
        Expr::Sub(a, b) => {
            let (a, b) = (span(a, at)?, span(b, at)?);
            Span::wide(a.lo - b.hi, a.hi - b.lo)?
        }
        Expr::Mul(a, b) => span(a, at)?.times(span(b, at)?)?,
        Expr::Div(a, b) => span(a, at)?.over(span(b, at)?)?,
        Expr::Pow(base, by) => span(base, at)?.power(*by)?,
        Expr::Exp(base, by) => match by.constant().filter(|_| !matches!(**base, Expr::E)) {
            Some(power) => {
                let base = span(base, at)?;
                // `0^0` has no value.
                if power.is_zero() && base.lo <= 0.0 && base.hi >= 0.0 {
                    return None;
                }
                let size = power.abs_value()?;
                let size = size.numer() as f64 / size.denom() as f64;
                let raise = |v: f64| v.abs().powf(size);
                if Span::lost(base.lo, raise(base.lo)) || Span::lost(base.hi, raise(base.hi)) {
                    return None;
                }
                let out = if base.lo >= 0.0 {
                    base.rising(raise)?
                } else if power.denom() % 2 == 0 {
                    return None;
                } else if power.numer() % 2 == 0 {
                    let far = base.lo.abs().max(base.hi.abs());
                    let near = if base.hi >= 0.0 { 0.0 } else { base.hi.abs() };
                    Span::wide(raise(near), raise(far))?
                } else {
                    base.rising(|v| v.signum() * raise(v))?
                };
                if power.numer() < 0 { one.over(out)? } else { out }
            }
            None => {
                let by = span(by, at)?;
                let log = match &**base {
                    Expr::E => by,
                    base => {
                        let base = span(base, at)?;
                        if base.lo <= 0.0 {
                            return None;
                        }
                        by.times(base.rising(f64::ln)?)?
                    }
                };
                let out = log.rising(f64::exp)?;
                Span { hi: out.hi.max(f64::MIN_POSITIVE), ..out }
            }
        },
        Expr::Log { base, arg } => {
            let arg = span(arg, at)?;
            if arg.lo <= 0.0 {
                return None;
            }
            let log = arg.rising(f64::ln)?;
            // Near 1 the logarithm is small and its error is not.
            let log = Span { lo: log.lo - 1e-15, hi: log.hi + 1e-15 };
            match &**base {
                Expr::E => log,
                base => {
                    let base = span(base, at)?;
                    if base.lo <= 0.0 {
                        return None;
                    }
                    log.over(base.rising(f64::ln)?)?
                }
            }
        }
        Expr::Sqrt(a) => {
            let a = span(a, at)?;
            if a.lo < 0.0 {
                return None;
            }
            a.rising(f64::sqrt)?
        }
        Expr::Abs(a) => {
            let a = span(a, at)?;
            if a.lo >= 0.0 {
                a
            } else if a.hi <= 0.0 {
                Span { lo: -a.hi, hi: -a.lo }
            } else {
                Span { lo: 0.0, hi: a.hi.max(-a.lo) }
            }
        }
        Expr::Sin(a) => span(a, at)?.wave(0.0)?,
        Expr::Cos(a) => span(a, at)?.wave(1.0)?,
        Expr::Tan(a) => {
            let a = span(a, at)?;
            let across = a.wave(1.0)?;
            if across.lo <= 0.0 && across.hi >= 0.0 {
                return None;
            }
            a.rising(f64::tan)?
        }
        Expr::Sec(a) => one.over(span(a, at)?.wave(1.0)?)?,
        Expr::Csc(a) => one.over(span(a, at)?.wave(0.0)?)?,
        Expr::Cot(a) => {
            let a = span(a, at)?;
            a.wave(1.0)?.over(a.wave(0.0)?)?
        }
        Expr::Asin(a) | Expr::Acos(a) => {
            let a = span(a, at)?;
            if a.lo < -1.0 || a.hi > 1.0 {
                return None;
            }
            if matches!(expr, Expr::Asin(_)) {
                a.rising(f64::asin)?
            } else {
                Span::wide(a.hi.acos(), a.lo.acos())?
            }
        }
        Expr::Atan(a) => span(a, at)?.rising(f64::atan)?,
        Expr::Angle(..) => return None,
    })
}

/// Whether every part of a written number certainly has a value: no zero
/// below, no `0^0`, no logarithm of nothing.
pub(super) fn has_value(number: &Expr) -> bool {
    let exactly = |restriction: &Restrict| {
        let Some(value) = const_value(restriction.expr()) else {
            return false;
        };
        match restriction {
            Restrict::Ne(_) => matches!(value.sign(), Some(1 | -1)),
            Restrict::Pos(_) => value.sign() == Some(1),
            Restrict::NonNeg(_) => matches!(value.sign(), Some(0 | 1)),
            Restrict::AbsLe(_) => value.as_rational().is_some_and(|v| v.numer().abs() <= v.denom()),
        }
    };
    let sure = |restriction: &Restrict| holds(restriction, Span::at(0.0), 0) || exactly(restriction);
    let mut parts = vec![number];
    while let Some(part) = parts.pop() {
        match part {
            Expr::Pow(base, 0) if !sure(&Restrict::Ne((**base).clone())) => return false,
            // Angles in degrees have their own reader, which knows its poles.
            Expr::Angle(..) => return true,
            _ => parts.extend(super::limit::expr_children(part)),
        }
    }
    span(number, Span::at(0.0)).is_some()
        || expr_restrictions(number).is_some_and(|all| all.iter().all(sure))
}

/// The sign of a number, when rounding leaves no doubt about it.
pub(super) fn is_negative(number: &Expr) -> Option<bool> {
    let value = span(number, Span::at(0.0))?;
    if value.lo > 0.0 {
        Some(false)
    } else if value.hi < 0.0 {
        Some(true)
    } else {
        None
    }
}

/// Whether two functions are certainly different numbers at some point where
/// `body` and both of them are defined.
pub(super) fn apart_somewhere(body: &Expr, a: &Expr, b: &Expr) -> bool {
    [(1, 1), (2, 1), (1, 2), (3, 1), (-1, 1), (-2, 1), (1, 5), (7, 2), (-1, 3), (11, 1), (-9, 1)]
        .into_iter()
        .filter_map(|(n, d)| span(&num(Rational::new(n, d)?), Span::at(0.0)))
        .any(|at| {
            span(body, at).is_some()
                && matches!((span(a, at), span(b, at)), (Some(a), Some(b)) if a.apart(b))
        })
}

/// Whether a value certainly is not a root of the polynomial.
pub(super) fn misses(poly: &Polynomial, at: Span) -> bool {
    let mut sum = num(Rational::ZERO);
    for power in (0..=poly.degree().unwrap_or(0)).rev() {
        sum = Expr::Add(Box::new(Expr::Mul(Box::new(sum), Box::new(Expr::X))), Box::new(num(poly.coeff(power))));
    }
    span(&sum, at).is_some_and(|v| v.apart(Span::at(0.0)))
}

/// Whether a condition holds at every point of `over`, found by halving the
/// range until each piece settles.
fn holds(restriction: &Restrict, over: Span, depth: u32) -> bool {
    let settled = span(restriction.expr(), over).is_some_and(|g| match restriction {
        Restrict::Ne(_) => g.lo > 0.0 || g.hi < 0.0,
        Restrict::Pos(_) => g.lo > 0.0,
        Restrict::NonNeg(_) => g.lo >= 0.0,
        Restrict::AbsLe(_) => g.lo >= -1.0 && g.hi <= 1.0,
    });
    if settled {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let middle = over.middle();
    holds(restriction, Span { lo: over.lo, hi: middle }, depth - 1)
        && holds(restriction, Span { lo: middle, hi: over.hi }, depth - 1)
}

/// Whether a condition holds at `end`, where that is enough to know it holds
/// between two such ends: under a line, or a parabola that opens down.
fn holds_up_to(restriction: &Restrict, end: &Expr) -> bool {
    let arg = restriction.expr();
    let Ok(poly) = Polynomial::from_expr(arg) else {
        return false;
    };
    let arch = poly.degree() == Some(2) && poly.coeff(2).numer() < 0;
    let here = subst_x(arg, end);
    let value = span(&here, Span::at(0.0));
    let is = |n: i128| calc_exprs_equal(&here, &int(n));
    match restriction {
        Restrict::AbsLe(_) if poly.degree() == Some(1) => {
            value.is_some_and(|v| v.lo >= -1.0 && v.hi <= 1.0) || is(1) || is(-1)
        }
        Restrict::NonNeg(_) if arch || poly.degree() == Some(1) => {
            value.is_some_and(|v| v.lo >= 0.0) || is(0)
        }
        _ => false,
    }
}

/// Whether two numbers certainly differ.
pub(super) fn certainly_apart(a: &Expr, b: &Expr) -> bool {
    let at = Span::at(0.0);
    matches!((span(a, at), span(b, at)), (Some(a), Some(b)) if a.apart(b))
}

/// The same, for bounds that may not be numbers.
pub(super) fn unbroken_between(f: &Expr, lo: &Expr, hi: &Expr) -> bool {
    !lo.names_x() && !hi.names_x() && continuous(f, lo, hi)
}

/// Whether `f` is continuous on the closed interval between two numbers.
fn continuous(f: &Expr, lo: &Expr, hi: &Expr) -> bool {
    let Some(restrictions) = expr_restrictions(f) else {
        return false;
    };
    if restrictions.is_empty() {
        return true;
    }
    if let (Some(lo), Some(hi)) = (const_value(lo), const_value(hi)) {
        if interval_satisfies(f, &lo, &hi) {
            return true;
        }
    }
    let nowhere = Span::at(0.0);
    let (Some(low), Some(high)) = (span(lo, nowhere), span(hi, nowhere)) else {
        return false;
    };
    let over = low.join(high);
    let ends = [lo, hi];
    restrictions.iter().all(|restriction| {
        holds(restriction, over, 9) || ends.iter().all(|end| holds_up_to(restriction, end))
    })
}

/// Whether `expr` writes a zero power whose base is zero at `at`, as in
/// `x^0` at `x = 0`. That hole has no value, so an interval including `at`
/// cannot use the fundamental theorem.
pub(super) fn zero_power_at(expr: &Expr, at: &Expr) -> bool {
    let mut parts = vec![expr];
    while let Some(part) = parts.pop() {
        if let Expr::Pow(base, 0) = part {
            if subst_x(base, at).constant() == Some(Rational::ZERO) {
                return true;
            }
        }
        parts.extend(super::limit::expr_children(part));
    }
    false
}

/// The exact value of `int_lo^hi f dx`, as an expression.
pub(crate) fn definite_expr(f: &Expr, lo: &Expr, hi: &Expr) -> Option<Expr> {
    if lo.names_x() || hi.names_x() || !continuous(f, lo, hi) {
        return None;
    }
    whole(f, lo, hi).or_else(|| {
        // An absolute value is taken apart at the points where it turns.
        let turns = turning_points(f)?;
        let at = |e: &Expr| span(e, Span::at(0.0));
        let (low, high) = (at(lo)?, at(hi)?);
        if low.hi >= high.lo {
            return None;
        }
        let mut stops = vec![lo.clone()];
        for turn in turns {
            let turn = num(turn);
            let here = at(&turn)?;
            if low.hi < here.lo && here.hi < high.lo {
                stops.push(turn);
            } else if !(here.hi < low.lo || high.hi < here.lo || turn == *lo || turn == *hi) {
                return None;
            }
        }
        stops.push(hi.clone());
        let pieces = stops.windows(2).map(|ends| {
            let middle = Span::at(at(&ends[0])?.middle() / 2.0 + at(&ends[1])?.middle() / 2.0);
            whole(&unsigned(f, middle)?, &ends[0], &ends[1])
        });
        pieces.collect::<Option<Vec<_>>>()?.into_iter().reduce(add)
    })
}

/// The theorem itself, on an interval where both sides hold together.
fn whole(f: &Expr, lo: &Expr, hi: &Expr) -> Option<Expr> {
    let found = antiderivative(f)?;
    if !continuous(&found, lo, hi) {
        return None;
    }
    // Where the antiderivative has a corner its slope says nothing, but it is
    // continuous there and such points stand alone, so the theorem holds.
    let mut corners = Vec::new();
    collect_diff_restrictions(&found, &mut corners);
    for corner in &corners {
        let settled = if corner.expr().names_x() {
            !calc_exprs_equal(corner.expr(), &int(0))
        } else {
            holds(corner, Span::at(0.0), 0)
        };
        if !settled {
            return None;
        }
    }
    Some(sub(subst_x(&found, hi), subst_x(&found, lo)))
}

/// Where the polynomials inside absolute values are zero, in order, when all
/// of those points are rational. `None` when there is no absolute value.
fn turning_points(f: &Expr) -> Option<Vec<Rational>> {
    let mut insides = Vec::new();
    sizes(f, &mut insides);
    if insides.is_empty() {
        return None;
    }
    let mut points = Vec::new();
    for inside in insides {
        points.extend(super::integrals::rational_real_roots(&Polynomial::from_expr(inside).ok()?).ok()?);
    }
    points.sort_by(|a, b| compare(*a, *b).unwrap_or(Ordering::Equal));
    points.dedup();
    Some(points)
}

/// What stands inside each absolute value.
fn sizes<'a>(f: &'a Expr, out: &mut Vec<&'a Expr>) {
    match f {
        Expr::Abs(a) => out.push(a),
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Sin(a) | Expr::Cos(a) | Expr::Pow(a, _) => sizes(a, out),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            sizes(a, out);
            sizes(b, out);
        }
        _ => {}
    }
}

/// `f` with each absolute value as it is near the point `at`.
fn unsigned(f: &Expr, at: Span) -> Option<Expr> {
    let go = |a: &Expr| unsigned(a, at).map(Box::new);
    Some(match f {
        Expr::Abs(a) => {
            let here = span(a, at)?;
            if here.lo > 0.0 {
                (**a).clone()
            } else if here.hi < 0.0 {
                straightened(&neg((**a).clone()))
            } else {
                return None;
            }
        }
        Expr::Neg(a) => Expr::Neg(go(a)?),
        Expr::Sqrt(a) => Expr::Sqrt(go(a)?),
        Expr::Sin(a) => Expr::Sin(go(a)?),
        Expr::Cos(a) => Expr::Cos(go(a)?),
        Expr::Pow(a, by) => Expr::Pow(go(a)?, *by),
        Expr::Add(a, b) => Expr::Add(go(a)?, go(b)?),
        Expr::Sub(a, b) => Expr::Sub(go(a)?, go(b)?),
        Expr::Mul(a, b) => Expr::Mul(go(a)?, go(b)?),
        Expr::Div(a, b) => Expr::Div(go(a)?, go(b)?),
        Expr::Exp(a, b) => Expr::Exp(go(a)?, go(b)?),
        other => other.clone(),
    })
}

/// Judges `factor int_lo^hi f dx = claimed`, or leaves it to grey.
pub(super) fn definite_claim(
    factor: &str,
    body: &str,
    lo: &str,
    hi: &str,
    claimed: &str,
) -> Option<IntegralCheck> {
    let read = |text: &str| parse(text.trim()).ok();
    let (f, lo, hi) = (read(body)?, read(lo)?, read(hi)?);
    let word = claimed.trim().to_ascii_lowercase();
    if matches!(word.as_str(), "diverges" | "divergent" | "dne" | "undefined") {
        return unbounded_at(&f, &lo, &hi).map(|_| IntegralCheck::Definite);
    }
    let factor = read(factor)?;
    if factor.names_x() {
        return None;
    }
    let target = read(claimed)?;
    if target.names_x() {
        return None;
    }
    let Some(value) = definite_expr(&f, &lo, &hi) else {
        let at = said(&unbounded_at(&f, &lo, &hi)?)?;
        return Some(IntegralCheck::Wrong { evidence: IntegralEvidence::Unbounded { at } });
    };
    judged(&mul(factor, value), &target, claimed, IntegralCheck::Definite)
}

/// An area under a curve that stays on one side of the axis.
pub(super) fn area_claim(body: &str, lo: &str, hi: &str, claimed: &str) -> Option<IntegralCheck> {
    let read = |text: &str| parse(text.trim()).ok();
    let (f, lo, hi, target) = (read(body)?, read(lo)?, read(hi)?, read(claimed)?);
    if target.names_x() {
        return None;
    }
    let value = definite_expr(&f, &lo, &hi)?;
    let value = if never_below(&f, &lo, &hi) {
        value
    } else if never_below(&neg(f), &lo, &hi) {
        neg(value)
    } else {
        return None;
    };
    judged(&value, &target, claimed, IntegralCheck::Area)
}

/// Right when the two numbers are the same one, wrong when they cannot be,
/// and nothing when neither is settled.
fn judged(value: &Expr, target: &Expr, written: &str, right: IntegralCheck) -> Option<IntegralCheck> {
    // Endpoint arithmetic the equality prover leaves unfolded (a
    // fractional power of zero, say) still folds exactly here.
    if value.constant().is_some_and(|actual| target.constant() == Some(actual)) {
        return Some(right);
    }
    if calc_exprs_equal(value, target) || calc_exprs_equal(&doubled(value), target) {
        return Some(right);
    }
    let nowhere = Span::at(0.0);
    if !span(value, nowhere)?.apart(span(target, nowhere)?) {
        return None;
    }
    Some(IntegralCheck::Wrong {
        evidence: IntegralEvidence::ValueConst {
            actual: said(value)?,
            claimed: written.trim().to_string(),
        },
    })
}

/// A number the way it would be written down: `2sqrt(3)/5 - ln(2)`.
pub(super) fn said(value: &Expr) -> Option<String> {
    Some(text(&calc_tidy(value)?))
}

fn text(e: &Expr) -> String {
    let grouped = |e: &Expr| match e {
        Expr::Add(..) | Expr::Sub(..) | Expr::Neg(_) | Expr::Div(..) | Expr::Mul(..) => {
            format!("({})", text(e))
        }
        _ => text(e),
    };
    match e {
        Expr::Number(n) => crate::insight::rat_text(*n),
        Expr::Pi => "pi".into(),
        Expr::E => "e".into(),
        Expr::X => "x".into(),
        Expr::Neg(a) => format!("-{}", if matches!(**a, Expr::Add(..) | Expr::Sub(..)) { grouped(a) } else { text(a) }),
        Expr::Add(a, b) => format!("{} + {}", text(a), text(b)),
        Expr::Sub(a, b) => {
            let b = if matches!(**b, Expr::Add(..) | Expr::Sub(..)) { grouped(b) } else { text(b) };
            format!("{} - {b}", text(a))
        }
        Expr::Mul(..) => product(e),
        Expr::Div(a, b) => {
            let top = if matches!(**a, Expr::Add(..) | Expr::Sub(..)) { grouped(a) } else { text(a) };
            format!("{top}/{}", grouped(b))
        }
        Expr::Exp(base, by) => match (&**base, &**by) {
            (base, Expr::Number(one)) if *one == Rational::ONE => text(base),
            (base, Expr::Number(half)) if Rational::new(1, 2) == Some(*half) => {
                format!("sqrt({})", text(base))
            }
            (base, by) if matches!(by, Expr::Number(n) if n.denom() == 1) || matches!(by, Expr::Pi) => {
                format!("{}^{}", grouped(base), text(by))
            }
            (base, by) => format!("{}^({})", grouped(base), text(by)),
        },
        Expr::Pow(base, by) => match &**base {
            Expr::Pi => format!("pi^{by}"),
            base => format!("({})^{by}", text(base)),
        },
        Expr::Sqrt(a) => format!("sqrt({})", text(a)),
        Expr::Sin(a) => format!("sin({})", text(a)),
        Expr::Cos(a) => format!("cos({})", text(a)),
        Expr::Atan(a) => format!("atan({})", text(a)),
        Expr::Asin(a) => format!("asin({})", text(a)),
        Expr::Acos(a) => format!("acos({})", text(a)),
        Expr::Log { arg, .. } => format!("ln({})", text(arg)),
        other => crate::insight::render_nice(other).unwrap_or_default(),
    }
}

/// `2pi sqrt(6)`, with the square roots of whole numbers put together.
fn product(e: &Expr) -> String {
    let mut factors = Vec::new();
    flatten_mul(e, &mut factors);
    let (mut under, mut parts) = (Rational::ONE, Vec::new());
    let mut number = String::new();
    for factor in factors {
        match factor {
            Expr::Number(n) => number = crate::insight::num_text(n),
            Expr::Sqrt(a) => match a.constant().and_then(|n| under.times(n)) {
                Some(more) => under = more,
                None => parts.push(text(factor)),
            },
            Expr::Add(..) | Expr::Sub(..) | Expr::Div(..) => parts.push(format!("({})", text(factor))),
            _ => parts.push(text(factor)),
        }
    }
    if under != Rational::ONE {
        parts.push(format!("sqrt({})", crate::insight::rat_text(under)));
    }
    let place = |part: &String| match part.as_str() {
        part if part.starts_with("pi") => 0,
        part if part.starts_with('e') => 1,
        part if part.starts_with("sqrt") || part.starts_with(|c: char| c.is_ascii_digit()) => 2,
        _ => 3,
    };
    parts.sort_by_key(place);
    let gap = if !number.is_empty() && parts.first().is_some_and(|part| part.starts_with(|c: char| c.is_ascii_digit())) {
        "*"
    } else {
        ""
    };
    format!("{number}{gap}{}", parts.join(" "))
}

/// A point of the interval where `f` is a number that is not zero over a whole
/// power of something that is, so that the integral up to it has no value.
fn unbounded_at(f: &Expr, lo: &Expr, hi: &Expr) -> Option<Expr> {
    let nowhere = Span::at(0.0);
    let (low, high) = (span(lo, nowhere)?, span(hi, nowhere)?);
    let (low, high) = if low.lo <= high.lo { (low, high) } else { (high, low) };
    let within = |p: &Expr| {
        p == lo
            || p == hi
            || calc_exprs_equal(p, lo)
            || calc_exprs_equal(p, hi)
            || span(p, nowhere).is_some_and(|at| at.lo > low.hi && at.hi < high.lo)
    };
    let (over, under) = fraction(f);
    // The waves that blow up do so where the one underneath is zero.
    let flip = |f: &Expr| match f {
        Expr::Pow(base, _) => (**base).clone(),
        other => other.clone(),
    };
    let blown = over.iter().enumerate().filter_map(|(i, f)| match flip(f) {
        Expr::Tan(a) | Expr::Sec(a) => Some((i, Expr::Cos(a))),
        Expr::Cot(a) | Expr::Csc(a) => Some((i, Expr::Sin(a))),
        _ => None,
    });
    let sunk = under.iter().enumerate().map(|(i, f)| (over.len() + i, flip(f)));
    for (at, zero) in blown.chain(sunk) {
        let mut points: Vec<Expr> = Vec::new();
        match &zero {
            Expr::Sin(a) | Expr::Cos(a) => {
                let (a, b) = line(a)?;
                let quarter = matches!(zero, Expr::Cos(_));
                let slope = a.numer() as f64 / a.denom() as f64;
                let shift = b.numer() as f64 / b.denom() as f64;
                let ends = [low.lo * slope + shift, high.hi * slope + shift];
                let turn = |v: f64| v / std::f64::consts::PI;
                let first = turn(ends[0].min(ends[1])).floor() as i128 - 1;
                let last = turn(ends[0].max(ends[1])).ceil() as i128 + 1;
                for k in first..=last.min(first.checked_add(64)?) {
                    let turns = Rational::new(2 * k + i128::from(quarter), 2)?;
                    points.push(div(sub(mul(num(turns), Expr::Pi), num(b)), num(a)));
                }
            }
            base => {
                let Ok(poly) = Polynomial::from_expr(base) else {
                    continue;
                };
                points.extend(rational_roots(&poly).ok()?.into_iter().map(num));
            }
        }
        let others = || {
            let all = over.iter().chain(&under).enumerate();
            all.filter(|(i, _)| *i != at).map(|(_, f)| f)
        };
        let settled = |p: &Expr| {
            let here = span(p, nowhere);
            others().all(|f| {
                here.and_then(|here| span(f, here)).is_some_and(|v| v.lo > 0.0 || v.hi < 0.0)
            })
        };
        if let Some(p) = points.into_iter().find(|p| within(p) && settled(p)) {
            return Some(p);
        }
    }
    None
}

/// Whether `f >= 0` all the way along. At an end where `f` is zero its slope
/// must lead away from the axis.
fn never_below(f: &Expr, lo: &Expr, hi: &Expr) -> bool {
    const PIECES: u32 = 64;
    let nowhere = Span::at(0.0);
    let (Some(low), Some(high)) = (span(lo, nowhere), span(hi, nowhere)) else {
        return false;
    };
    if low.hi >= high.lo {
        return false;
    }
    let slope = diff_expr(f);
    let width = (high.hi - low.lo) / f64::from(PIECES);
    let rises = |end: &Expr, over: Span, up: bool| {
        calc_exprs_equal(&subst_x(f, end), &int(0))
            && slope.as_ref().and_then(|s| span(s, over)).is_some_and(|s| if up { s.lo > 0.0 } else { s.hi < 0.0 })
    };
    (0..PIECES).all(|i| {
        let from = low.lo + width * f64::from(i);
        let over = Span { lo: from - width * 1e-9, hi: from + width * (1.0 + 1e-9) };
        let over = Span { lo: over.lo.max(low.lo), hi: over.hi.min(high.hi) };
        holds(&Restrict::NonNeg(f.clone()), over, 4)
            || (i == 0 && rises(lo, over, true))
            || (i == PIECES - 1 && rises(hi, over, false))
    })
}

/// Whether a claim is the true value rounded to the places written, such as
/// `0.693` for `ln 2`. That is not equal, but it is no mistake either.
pub(crate) fn rounds_to(actual: &str, claimed: &str) -> bool {
    let claimed = claimed.trim();
    let Some((_, places)) = claimed.split_once('.') else {
        return false;
    };
    places.bytes().all(|b| b.is_ascii_digit()) && (1..=12).contains(&places.len()) && nearest(actual, claimed, places.len() as i32)
}

/// Whether a claim is the true value rounded to a whole number, such as `4`
/// for `sqrt(17)`.
pub(crate) fn rounds_to_whole(actual: &str, claimed: &str) -> bool {
    crate::numeric::is_whole(claimed) && nearest(actual, claimed.trim(), 0)
}

fn nearest(actual: &str, claimed: &str, places: i32) -> bool {
    let (Some(actual), Ok(claimed)) = (decimal(actual), claimed.parse::<f64>()) else {
        return false;
    };
    (actual - claimed).abs() <= 0.5 * 10f64.powi(-places) * (1.0 + 1e-6)
}

/// A closed value as a decimal.
fn decimal(text: &str) -> Option<f64> {
    span(&parse(&plain_roots(text)).ok()?, Span::at(0.0)).map(Span::middle)
}

/// [`rounds_to`] for a value with no text of its own.
pub(super) fn expr_rounds_to(actual: &Expr, claimed: &str) -> bool {
    !actual.names_x() && span(actual, Span::at(0.0)).is_some_and(|v| rounds_to(&format!("{:.14}", v.middle()), claimed))
}

/// `3√2/2` as the parser reads it, `3sqrt(2)/2`.
fn plain_roots(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut parts = text.split('√');
    out.push_str(parts.next().unwrap_or_default());
    for part in parts {
        let digits = part.len() - part.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let (inside, after) = part.split_at(digits);
        if digits == 0 {
            out.push_str(&format!("sqrt{part}"));
        } else {
            out.push_str(&format!("sqrt({inside}){after}"));
        }
    }
    out
}

