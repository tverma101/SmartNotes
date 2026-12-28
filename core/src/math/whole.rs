//! Whether a written function has no break anywhere on a closed interval.
//!
//! The fundamental theorem and a change of variable both need this:
//! `[-1/x]` from -1 to 1 is -2, and the integral of `1/x^2` there is not.
//! Every answer is exact and one-sided. `true` is proven from the form of
//! the expression; `false` only means it was not.

use super::applications::roots_between;
use super::*;

/// A bound `p + q*pi + r*e` with rational parts.
#[derive(Clone, Copy, Debug)]
struct Bound {
    p: Rational,
    q: Rational,
    r: Rational,
}

impl Bound {
    const ZERO: Bound = Bound { p: Rational::ZERO, q: Rational::ZERO, r: Rational::ZERO };

    fn plus(self, o: Bound) -> Option<Bound> {
        Some(Bound { p: self.p.plus(o.p)?, q: self.q.plus(o.q)?, r: self.r.plus(o.r)? })
    }

    fn times(self, k: Rational) -> Option<Bound> {
        Some(Bound { p: self.p.times(k)?, q: self.q.times(k)?, r: self.r.times(k)? })
    }

    /// Rationals at or below, and at or above.
    fn around(self) -> Option<(Rational, Rational)> {
        let pi = (ratio(333, 106)?, ratio(355, 113)?);
        let e = (ratio(2721, 1001)?, ratio(1457, 536)?);
        let part = |k: Rational, (under, over): (Rational, Rational)| {
            let (a, b) = (k.times(under)?, k.times(over)?);
            Some(if k.numer() < 0 { (b, a) } else { (a, b) })
        };
        let (a, b) = (part(self.q, pi)?, part(self.r, e)?);
        Some((self.p.plus(a.0)?.plus(b.0)?, self.p.plus(a.1)?.plus(b.1)?))
    }

    /// The same, for this bound divided by pi. Exact for a multiple of pi.
    fn turns(self) -> Option<(Rational, Rational)> {
        if self.p.is_zero() && self.r.is_zero() {
            return Some((self.q, self.q));
        }
        let rest = Bound { q: Rational::ZERO, ..self }.around()?;
        let (a, b) = (ratio(113, 355)?, ratio(106, 333)?);
        let under = rest.0.times(if rest.0.numer() < 0 { b } else { a })?;
        let over = rest.1.times(if rest.1.numer() < 0 { a } else { b })?;
        Some((self.q.plus(under)?, self.q.plus(over)?))
    }
}

fn ratio(n: i128, d: i128) -> Option<Rational> {
    Rational::new(n, d)
}

/// `a + b*x`, when the expression is written as one.
fn linear(e: &Expr, depth: usize) -> Option<(Bound, Rational)> {
    if depth > 32 {
        return None;
    }
    let constant = |e: &Expr| e.constant();
    Some(match e {
        Expr::Number(v) => (Bound { p: *v, ..Bound::ZERO }, Rational::ZERO),
        Expr::X => (Bound::ZERO, Rational::ONE),
        Expr::Pi => (Bound { q: Rational::ONE, ..Bound::ZERO }, Rational::ZERO),
        Expr::E => (Bound { r: Rational::ONE, ..Bound::ZERO }, Rational::ZERO),
        Expr::Neg(v) => {
            let (a, b) = linear(v, depth + 1)?;
            let minus = ratio(-1, 1)?;
            (a.times(minus)?, b.times(minus)?)
        }
        Expr::Add(l, r) | Expr::Sub(l, r) => {
            let k = ratio(if matches!(e, Expr::Add(..)) { 1 } else { -1 }, 1)?;
            let ((a, b), (c, d)) = (linear(l, depth + 1)?, linear(r, depth + 1)?);
            (a.plus(c.times(k)?)?, b.plus(d.times(k)?)?)
        }
        Expr::Mul(l, r) => {
            let (k, rest) = match (constant(l), constant(r)) {
                (Some(k), _) => (k, r),
                (_, Some(k)) => (k, l),
                _ => return None,
            };
            let (a, b) = linear(rest, depth + 1)?;
            (a.times(k)?, b.times(k)?)
        }
        Expr::Div(l, r) => {
            let k = Rational::ONE.over(constant(r)?)?;
            let (a, b) = linear(l, depth + 1)?;
            (a.times(k)?, b.times(k)?)
        }
        _ => return None,
    })
}

/// A closed interval, and the rationals just outside it.
struct Span {
    ends: [Bound; 2],
    lo: Rational,
    hi: Rational,
}

impl Span {
    fn new(lo: &str, hi: &str) -> Option<Span> {
        let read = |text: &str| {
            let (a, b) = linear(&parse(text).ok()?, 0)?;
            b.is_zero().then_some(a)
        };
        let ends = [read(lo)?, read(hi)?];
        let (a, b) = (ends[0].around()?, ends[1].around()?);
        let least = |x: Rational, y: Rational| Some(if compare(x, y).ok()? == Ordering::Less { x } else { y });
        let most = |x: Rational, y: Rational| Some(if compare(x, y).ok()? == Ordering::Less { y } else { x });
        Some(Span { ends, lo: least(a.0, b.0)?, hi: most(a.1, b.1)? })
    }

    /// Which open half turn an angle stays strictly inside, counted from
    /// `from` half turns. `None` when it may touch a multiple.
    fn turn(&self, angle: &Expr, from: Rational) -> Option<i128> {
        let (a, b) = linear(angle, 0)?;
        let mut floors = Vec::new();
        for end in self.ends {
            let (under, over) = a.plus(end.times(b)?)?.turns()?;
            for at in [under, over] {
                let at = at.minus(from)?;
                if at.denom() == 1 {
                    return None;
                }
                floors.push(at.numer().div_euclid(at.denom()));
            }
        }
        floors.iter().all(|f| *f == floors[0]).then_some(floors[0])
    }

    /// The sign sine (or cosine) keeps all the way along, if it keeps one.
    fn sine(&self, angle: &Expr) -> Option<bool> {
        self.turn(angle, Rational::ZERO).map(|n| n.rem_euclid(2) == 0)
    }

    fn cosine(&self, angle: &Expr) -> Option<bool> {
        self.turn(angle, ratio(1, 2)?).map(|n| n.rem_euclid(2) == 1)
    }

    /// The sign a rational form keeps: strictly, or touching zero at an end.
    fn rational(&self, e: &Expr, strict: bool) -> Option<bool> {
        let f = RationalFunction::from_expr(e).ok()?;
        let middle = self.lo.plus(self.hi)?.over(ratio(2, 1)?)?;
        let mut positive = true;
        for part in [&f.numerator, &f.denominator] {
            if part.is_zero() || roots_between(part, self.lo, self.hi).ok()? > 0 {
                return None;
            }
            if strict && (part.evaluate(self.lo)?.is_zero() || part.evaluate(self.hi)?.is_zero()) {
                return None;
            }
            let at = part.evaluate(middle)?;
            if at.is_zero() {
                return None;
            }
            positive ^= at.numer() < 0;
        }
        Some(positive)
    }

    /// Never zero.
    fn clear(&self, e: &Expr, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        self.rational(e, true).is_some()
            || match e {
                Expr::Pi | Expr::E | Expr::Sec(_) | Expr::Csc(_) => true,
                Expr::Neg(v) | Expr::Pow(v, _) | Expr::Sqrt(v) => self.clear(v, depth + 1),
                Expr::Mul(a, b) | Expr::Div(a, b) => self.clear(a, depth + 1) && self.clear(b, depth + 1),
                Expr::Cos(v) => self.cosine(v).is_some(),
                Expr::Sin(v) => self.sine(v).is_some(),
                _ => self.above(e, depth + 1),
            }
    }

    /// Above zero.
    fn above(&self, e: &Expr, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        self.rational(e, true) == Some(true)
            || match e {
                Expr::Pi | Expr::E => true,
                Expr::Exp(base, _) => self.above(base, depth + 1),
                Expr::Pow(base, by) => {
                    self.above(base, depth + 1) || by % 2 == 0 && self.clear(base, depth + 1)
                }
                Expr::Sqrt(v) => self.above(v, depth + 1),
                Expr::Mul(a, b) | Expr::Div(a, b) => self.above(a, depth + 1) && self.above(b, depth + 1),
                Expr::Add(a, b) => {
                    self.above(a, depth + 1) && self.least(b, depth + 1)
                        || self.least(a, depth + 1) && self.above(b, depth + 1)
                }
                Expr::Cos(v) => self.cosine(v) == Some(true),
                Expr::Sin(v) => self.sine(v) == Some(true),
                _ => false,
            }
    }

    /// Zero or above.
    fn least(&self, e: &Expr, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        self.rational(e, false) == Some(true)
            || self.above(e, depth + 1)
            || match e {
                Expr::Number(v) => v.is_zero(),
                Expr::Pow(_, by) => by % 2 == 0,
                Expr::Sqrt(_) | Expr::Abs(_) => true,
                Expr::Mul(a, b) | Expr::Add(a, b) => self.least(a, depth + 1) && self.least(b, depth + 1),
                _ => false,
            }
    }

    fn whole(&self, e: &Expr, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        let ok = |e: &Expr| self.whole(e, depth + 1);
        match e {
            Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => true,
            Expr::Neg(v) | Expr::Sin(v) | Expr::Cos(v) | Expr::Atan(v) | Expr::Abs(v) => ok(v),
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => ok(a) && ok(b),
            Expr::Div(a, b) => ok(a) && ok(b) && self.clear(b, 0),
            Expr::Pow(base, by) => ok(base) && (*by > 0 || self.clear(base, 0)),
            Expr::Exp(base, by) => {
                let root = by.constant().is_some_and(|k| k.numer() > 0);
                ok(base) && ok(by) && (self.above(base, 0) || root && self.least(base, 0))
            }
            Expr::Sqrt(v) => ok(v) && self.least(v, 0),
            Expr::Log { base, arg } => {
                let plain = **base == Expr::E || base.constant().is_some_and(|b| b.numer() > b.denom());
                plain && ok(arg) && self.above(arg, 0)
            }
            Expr::Tan(v) | Expr::Sec(v) => ok(v) && self.cosine(v).is_some(),
            Expr::Cot(v) | Expr::Csc(v) => ok(v) && self.sine(v).is_some(),
            Expr::Asin(_) | Expr::Acos(_) | Expr::Angle(..) => false,
        }
    }
}

/// Whether each written function of `x` is proven to have no break from
/// `lo` to `hi`, ends included.
pub(super) fn whole_between(functions: &[&str], lo: &str, hi: &str) -> bool {
    Span::new(lo, hi).is_some_and(|span| {
        functions.iter().all(|f| parse(f).is_ok_and(|e| span.whole(&e, 0)))
    })
}

#[cfg(test)]
mod tests {
    use super::whole_between;

    #[test]
    fn a_break_anywhere_on_the_interval_is_never_whole() {
        for (f, lo, hi) in [
            ("1/x^2", "-1", "1"),
            ("x^(-2)", "-1", "1"),
            ("1/x", "0", "1"),
            ("1/x", "1", "0"),
            ("1/(x-1)^2", "0", "2"),
            ("1/(x^2-2)", "0", "2"),
            ("ln(x)", "0", "1"),
            ("ln(x)", "-1", "1"),
            ("sqrt(x)", "-1", "1"),
            ("tan(x)", "0", "pi"),
            ("sec(x)^2", "0", "pi/2"),
            ("sec(2x)", "0", "pi/2"),
            ("csc(x)", "0", "1"),
            ("cot(x)", "pi/2", "3pi/2"),
            ("1/cos(x)", "0", "2"),
            ("1/sin(x)", "3", "4"),
            ("1/(x-3.14159)", "3", "pi"),
            ("1/(e^x - 1)", "-1", "1"),
            ("1/(1-sqrt(x))", "0", "2"),
            ("(x^2-1)/(x-1)", "0", "2"),
            ("x^0", "0", "1"),
        ] {
            assert!(!whole_between(&[f], lo, hi), "{f} from {lo} to {hi}");
        }
    }

    #[test]
    fn ordinary_integrands_are_whole() {
        for (f, lo, hi) in [
            ("x^2+1", "-1", "1"),
            ("1/x^2", "1", "2"),
            ("1/x", "1", "e"),
            ("1/x", "-2", "-1"),
            ("1/(1+x^2)", "-1", "1"),
            ("1/(x^2-2)", "0", "1"),
            ("ln(x)", "1", "e"),
            ("sqrt(x)", "0", "4"),
            ("x^(3/2)", "0", "1"),
            ("1/sqrt(x)", "1", "4"),
            ("x/sqrt(x^2+1)", "0", "1"),
            ("sin(x)", "0", "pi"),
            ("tan(x)", "0", "pi/4"),
            ("sec(x)^2", "-pi/4", "pi/4"),
            ("csc(x)^2", "pi/4", "pi/2"),
            ("1/cos(x)", "0", "1"),
            ("e^(2x)/(1+e^(2x))", "0", "1"),
            ("2^x", "0", "3"),
            ("x^0", "1", "2"),
        ] {
            assert!(whole_between(&[f], lo, hi), "{f} from {lo} to {hi}");
        }
    }
}
