//! Proof that two differentiated lines disagree, for relations with no
//! handy rational points: `sin(y) = x`, `√x + √y = 3`.
//!
//! A point on the relation is trapped, not guessed: the relation changes
//! sign across a tiny gap in one letter, so it is zero somewhere inside it.
//! Both lines are then worked out over that whole gap with bounds that only
//! ever widen. When the bounds of `a·d - b·c` keep clear of zero, the two
//! lines have different rates at the trapped point, whatever it is exactly.

use super::*;

/// A number known to lie between two others.
#[derive(Clone, Copy, Debug)]
struct Span {
    lo: f64,
    hi: f64,
}

impl Span {
    /// Widened past the rounding of the step that made it.
    fn new(lo: f64, hi: f64) -> Option<Self> {
        let slack = |v: f64| v.abs() * 4e-16 + 1e-300;
        let out = Span { lo: lo - slack(lo), hi: hi + slack(hi) };
        (out.lo.is_finite() && out.hi.is_finite() && out.lo <= out.hi).then_some(out)
    }

    /// The same for a library function, whose last digits may be off.
    fn loose(lo: f64, hi: f64) -> Option<Self> {
        let slack = |v: f64| v.abs() * 1e-14 + 1e-300;
        Span::new(lo - slack(lo), hi + slack(hi))
    }

    fn exact(v: Rational) -> Option<Self> {
        let at = v.numer() as f64 / v.denom() as f64;
        Span::loose(at, at)
    }

    fn holds_zero(self) -> bool {
        self.lo <= 0.0 && self.hi >= 0.0
    }

    fn add(self, o: Self) -> Option<Self> {
        Span::new(self.lo + o.lo, self.hi + o.hi)
    }

    fn neg(self) -> Self {
        Span { lo: -self.hi, hi: -self.lo }
    }

    fn mul(self, o: Self) -> Option<Self> {
        let all = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi];
        Span::new(all.iter().copied().fold(f64::INFINITY, f64::min), all.iter().copied().fold(f64::NEG_INFINITY, f64::max))
    }

    fn over(self, o: Self) -> Option<Self> {
        if o.holds_zero() {
            return None;
        }
        self.mul(Span::new(1.0 / o.hi, 1.0 / o.lo)?)
    }

    fn pow(self, n: i32) -> Option<Self> {
        let mut out = Span { lo: 1.0, hi: 1.0 };
        for _ in 0..n.unsigned_abs() {
            out = out.mul(self)?;
        }
        if n < 0 { Span { lo: 1.0, hi: 1.0 }.over(out) } else { Some(out) }
    }

    /// Sine or cosine, which never move further than their argument does.
    fn wave(self, f: fn(f64) -> f64) -> Option<Self> {
        if self.lo.abs().max(self.hi.abs()) > 1e6 {
            return None;
        }
        let (middle, half) = ((self.lo + self.hi) / 2.0, (self.hi - self.lo) / 2.0);
        let (at, reach) = (f(middle), half + 1e-9 * half + 1e-14 * (1.0 + middle.abs()));
        Span::new((at - reach).max(-1.0), (at + reach).min(1.0))
    }

    fn ln(self) -> Option<Self> {
        if self.lo <= 0.0 {
            return None;
        }
        let (lo, hi) = (self.lo.ln(), self.hi.ln());
        Span::new(lo - 1e-14, hi + 1e-14).and_then(|s| Span::loose(s.lo, s.hi))
    }

    fn exp(self) -> Option<Self> {
        Span::loose(self.lo.exp(), self.hi.exp())
    }

    fn root(self, order: u32) -> Option<Self> {
        if self.lo < 0.0 && order % 2 == 1 {
            return if self.hi <= 0.0 { self.neg().root(order).map(Span::neg) } else { None };
        }
        if self.lo < 0.0 {
            return None;
        }
        let by = 1.0 / f64::from(order);
        Span::loose(self.lo.powf(by), self.hi.powf(by))
    }
}

type Place = BTreeMap<char, Span>;

fn value(ast: &Ast, at: &Place) -> Option<Span> {
    match ast {
        Ast::Num(v) => Span::exact(*v),
        Ast::Var(v) => at.get(v).copied(),
        Ast::Pi => Span::loose(std::f64::consts::PI, std::f64::consts::PI),
        Ast::Eu => Span::loose(std::f64::consts::E, std::f64::consts::E),
        Ast::Deriv { .. } | Ast::Prime { .. } | Ast::Diff { .. } => None,
        Ast::Neg(a) => value(a, at).map(Span::neg),
        Ast::Add(a, b) => value(a, at)?.add(value(b, at)?),
        Ast::Sub(a, b) => value(a, at)?.add(value(b, at)?.neg()),
        Ast::Mul(a, b) => value(a, at)?.mul(value(b, at)?),
        Ast::Div(a, b) => value(a, at)?.over(value(b, at)?),
        Ast::Pow(a, n) => value(a, at)?.pow(*n),
        Ast::Ln(a) => value(a, at)?.ln(),
        Ast::Sin(a) => value(a, at)?.wave(f64::sin),
        Ast::Cos(a) => value(a, at)?.wave(f64::cos),
        Ast::Exp(base, power) => {
            let under = value(base, at)?;
            if let Some(q) = const_rational(power) {
                let n = i32::try_from(q.numer()).ok()?;
                return under.root(u32::try_from(q.denom()).ok()?)?.pow(n);
            }
            value(power, at)?.mul(under.ln()?)?.exp()
        }
    }
}

fn poly_value(poly: &Poly, at: &Place) -> Option<Span> {
    let mut out = Span { lo: 0.0, hi: 0.0 };
    for (mono, c) in &poly.terms {
        let mut term = Span::exact(*c)?;
        for (atom, power) in mono {
            let base = match atom {
                Atom::Var(v) => at.get(v).copied()?,
                Atom::Pi => value(&Ast::Pi, at)?,
                Atom::Eu => value(&Ast::Eu, at)?,
                Atom::Root(key, order) => value(&parse_ast(key).ok()?, at)?.root(*order)?,
                other => value(&parse_ast(&render_atom(other)).ok()?, at)?,
            };
            term = term.mul(base.pow(i32::try_from(*power).ok()?)?)?;
        }
        out = out.add(term)?;
    }
    Some(out)
}

/// Places on the relation, each trapped in a gap too small to matter.
fn places(rel: &Relation) -> Vec<Place> {
    const STARTS: [(i128, i128); 21] = [
        (1, 2), (1, 1), (2, 1), (1, 3), (3, 1), (-1, 2), (3, 4), (3, 2), (-1, 1),
        (1, 4), (5, 2), (-2, 1), (2, 3), (4, 1), (-1, 3), (6, 1), (-3, 1),
        (1, 5), (2, 5), (4, 5), (1, 8),
    ];
    let mut out: Vec<Place> = Vec::new();
    for solved in rel.vars.iter().rev() {
        let given: Vec<char> = rel.vars.iter().copied().filter(|v| v != solved).collect();
        for k in 0..STARTS.len() {
            let mut at = Place::new();
            for (j, letter) in given.iter().enumerate() {
                let (n, d) = STARTS[(k * (j + 1) + 2 * j) % STARTS.len()];
                let Some(span) = Rational::new(n, d).and_then(Span::exact) else { continue };
                at.insert(*letter, span);
            }
            let mut sign = |v: f64| -> Option<bool> {
                at.insert(*solved, Span { lo: v, hi: v });
                let span = value(&rel.f_ast, &at)?;
                (!span.holds_zero()).then_some(span.lo > 0.0)
            };
            let mut before: Option<(f64, bool)> = None;
            let mut gaps: Vec<(f64, f64)> = Vec::new();
            // Close together near zero, where roots and logarithms of small
            // numbers live, then evenly out to past a dozen.
            let near = (0..10).map(|k| 0.0031 * 1.9_f64.powi(k));
            let far = (1..=42).map(|k| 1.0003 + f64::from(k) * 0.277);
            let ahead: Vec<f64> = near.chain(far).collect();
            for v in ahead.iter().rev().map(|v| -v).chain(ahead.iter().copied()) {
                let Some(up) = sign(v) else {
                    before = None;
                    continue;
                };
                if let Some((from, was)) = before.filter(|(_, was)| *was != up) {
                    let (mut a, mut b) = (from, v);
                    for _ in 0..60 {
                        let middle = (a + b) / 2.0;
                        match sign(middle) {
                            Some(s) if s == was => a = middle,
                            Some(_) => b = middle,
                            None => break,
                        }
                        if b - a < 1e-12 {
                            break;
                        }
                    }
                    if b - a < 1e-9 {
                        gaps.push((a, b));
                    }
                }
                before = Some((v, up));
            }
            for (a, b) in gaps {
                at.insert(*solved, Span { lo: a, hi: b });
                // Unbroken across the gap, so the sign change is a zero and
                // not a jump.
                if value(&rel.f_ast, &at).is_some() {
                    out.push(at.clone());
                }
            }
            if out.len() >= 24 {
                return out;
            }
        }
    }
    out
}

/// Whether the two lines give different rates at trapped points of the
/// relation. A line that is right on one branch only, such as
/// `y' = 1/√(1 - x²)` for `sin(y) = x`, agrees on that branch and is not
/// called wrong.
pub(super) fn surely_differ(a: &Linear, b: &Linear, rel: &Relation) -> bool {
    let mut ids: Vec<AtomId> = a.terms.keys().chain(b.terms.keys()).copied().collect();
    ids.sort();
    ids.dedup();
    let (a, b) = (a.components(&ids), b.components(&ids));
    let (mut apart, mut together) = (0usize, 0usize);
    for at in places(rel) {
        let spans = |parts: &[RatFun]| -> Option<Vec<Span>> {
            parts.iter().map(|v| poly_value(&v.num, &at)?.over(poly_value(&v.den, &at)?)).collect()
        };
        let (Some(a), Some(b)) = (spans(&a), spans(&b)) else { continue };
        let differ = (0..a.len()).any(|i| {
            (i + 1..a.len()).any(|j| {
                let cross = || a[i].mul(b[j])?.add(a[j].mul(b[i])?.neg());
                cross().is_some_and(|c| !c.holds_zero())
            })
        });
        if differ { apart += 1 } else { together += 1 }
    }
    apart >= 3 && together * 4 <= apart
}

/// Whether an exact number is certainly not zero.
pub(super) fn value_not_zero(number: &RatFun) -> bool {
    let nowhere = Place::new();
    let part = |p: &Poly| poly_value(p, &nowhere).is_some_and(|span| !span.holds_zero());
    part(&number.num) && part(&number.den)
}

/// Whether a claimed number may be the exact one rounded: written to a few
/// decimal places, or worked out with a rounded π, e or root.
pub(super) fn may_be_rounded(exact: &RatFun, claimed: &RatFun, places: Option<u32>) -> bool {
    if let Some(exact) = ratfun_const_rational(exact) {
        // A number that ends within those places is not rounded to them.
        let ends = |n: u32| 10_i128.checked_pow(n).is_some_and(|by| by % exact.denom() == 0);
        if places.is_none_or(ends) {
            return false;
        }
    }
    let nowhere = Place::new();
    let number = |v: &RatFun| poly_value(&v.num, &nowhere)?.over(poly_value(&v.den, &nowhere)?);
    let (Some(exact), Some(claimed)) = (number(exact), number(claimed)) else { return false };
    let unit = places.map_or(0.0, |n| 0.1_f64.powi(n.min(12) as i32));
    let slack = (exact.lo.abs().max(exact.hi.abs()) * 0.01).max(if slack_counts(unit, exact) { unit } else { 0.0 });
    (exact.lo - claimed.hi).max(claimed.lo - exact.hi) < slack
}

/// A last place coarser than the number itself says nothing about it.
fn slack_counts(unit: f64, exact: Span) -> bool {
    unit <= exact.lo.abs().min(exact.hi.abs())
}
