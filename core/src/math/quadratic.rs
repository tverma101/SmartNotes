//! Exact quadratic roots and interval boundaries.
//!
//! A root of `a*x^2 + b*x + c = 0` is `(-b ± sqrt(d)) / (2a)`, so the value
//! type here is an exact `a + b*sqrt(d)` with a square-free radicand and
//! rational coefficients. Every comparison is exact rational arithmetic over
//! that form; a rounded decimal never stands in for a root, and a pair whose
//! values cannot be compared exactly is refused rather than guessed.

use super::*;

/// The largest radicand this slice reads. A bigger one is refused.
const MAX_RADICAND: u128 = 1_000_000;
/// The largest written power this slice evaluates exactly.
const MAX_POWER: i32 = 8;

/// An exact number `a + b*sqrt(d)` with a square-free integer `d` above one,
/// or a rational when `d` is one.
#[derive(Clone, Copy, Debug)]
pub struct Surd {
    a: Rational,
    b: Rational,
    d: u128,
}

/// With no root left the radicand says nothing: `0/sqrt(3)` is `0`.
impl PartialEq for Surd {
    fn eq(&self, other: &Self) -> bool {
        self.a == other.a && self.b == other.b && (self.b.is_zero() || self.d == other.d)
    }
}

impl Eq for Surd {}

impl Surd {
    pub(super) const ZERO: Surd = Surd {
        a: Rational::ZERO,
        b: Rational::ZERO,
        d: 1,
    };
    pub(super) const ONE: Surd = Surd {
        a: Rational::ONE,
        b: Rational::ZERO,
        d: 1,
    };

    pub(super) fn of_rational(value: Rational) -> Surd {
        Surd {
            a: value,
            b: Rational::ZERO,
            d: 1,
        }
    }

    /// The normal-form parts `(a, b, d)` of `a + b*sqrt(d)`.
    pub(super) fn parts(self) -> (Rational, Rational, u128) {
        (self.a, self.b, self.d)
    }

    /// Builds `a + b*sqrt(d)` in normal form; only the radicands the
    /// four-term algebraic basis can hold are accepted.
    pub(super) fn from_parts(a: Rational, b: Rational, d: u128) -> Option<Surd> {
        if b.is_zero() || d == 1 {
            let value = if d == 1 { a.plus(b)? } else { a };
            return Some(Surd::of_rational(value));
        }
        if !matches!(d, 2 | 3 | 6) {
            return None;
        }
        Some(Surd { a, b, d })
    }

    pub(super) fn is_rational(self) -> bool {
        self.b.is_zero()
    }

    /// The rational value, when this surd is one.
    pub(super) fn rational(self) -> Option<Rational> {
        if self.b.is_zero() {
            Some(self.a)
        } else {
            None
        }
    }

    pub(super) fn is_zero(self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }

    /// The exact square root of a non-negative rational, or None when the
    /// square-free part is outside what this slice reads.
    pub(super) fn sqrt(value: Rational) -> Option<Surd> {
        Surd::sqrt_scaled(Rational::ONE, value)
    }

    /// `factor * sqrt(value)` in normal form.
    fn sqrt_scaled(factor: Rational, value: Rational) -> Option<Surd> {
        if value.numer() < 0 {
            return None;
        }
        if value.is_zero() || factor.is_zero() {
            return Some(Surd::ZERO);
        }
        let n = u128::try_from(value.numer())
            .ok()?
            .checked_mul(u128::try_from(value.denom()).ok()?)?;
        let mut rest = n;
        let mut outside = 1u128;
        let mut p = 2u128;
        while p <= 1000 && p.saturating_mul(p) <= rest {
            let square = p * p;
            while rest % square == 0 {
                rest /= square;
                outside = outside.checked_mul(p)?;
            }
            p += 1;
        }
        if rest > MAX_RADICAND {
            return None;
        }
        let scale = factor.times(Rational::new(i128::try_from(outside).ok()?, value.denom())?)?;
        if rest == 1 {
            return Some(Surd::of_rational(scale));
        }
        Some(Surd {
            a: Rational::ZERO,
            b: scale,
            d: rest,
        })
    }

    pub(super) fn neg(self) -> Option<Surd> {
        Some(Surd {
            a: self.a.negated()?,
            b: self.b.negated()?,
            d: self.d,
        })
    }

    pub(super) fn add(self, other: Surd) -> Option<Surd> {
        if self.d == other.d {
            return Some(Surd {
                a: self.a.plus(other.a)?,
                b: self.b.plus(other.b)?,
                d: self.d,
            });
        }
        if self.is_rational() {
            return other.add(Surd::of_rational(self.a));
        }
        if other.is_rational() {
            return Some(Surd {
                a: self.a.plus(other.a)?,
                b: self.b,
                d: self.d,
            });
        }
        None
    }

    pub(super) fn sub(self, other: Surd) -> Option<Surd> {
        self.add(other.neg()?)
    }

    pub(super) fn mul(self, other: Surd) -> Option<Surd> {
        if self.is_rational() {
            return Some(Surd {
                a: self.a.times(other.a)?,
                b: self.a.times(other.b)?,
                d: other.d,
            });
        }
        if other.is_rational() {
            return other.mul(self);
        }
        if self.d != other.d {
            return None;
        }
        let radicand = Rational::from_int(i128::try_from(self.d).ok()?);
        Some(Surd {
            a: self
                .a
                .times(other.a)?
                .plus(radicand.times(self.b.times(other.b)?)?)?,
            b: self.a.times(other.b)?.plus(other.a.times(self.b)?)?,
            d: self.d,
        })
    }

    pub(super) fn div(self, other: Surd) -> Option<Surd> {
        if other.is_zero() {
            return None;
        }
        if other.is_rational() {
            return Some(Surd {
                a: self.a.over(other.a)?,
                b: self.b.over(other.a)?,
                d: self.d,
            });
        }
        let conjugate = Surd {
            a: other.a,
            b: other.b.negated()?,
            d: other.d,
        };
        let radicand = Rational::from_int(i128::try_from(other.d).ok()?);
        let denominator = other
            .a
            .times(other.a)?
            .minus(radicand.times(other.b.times(other.b)?)?)?;
        let numerator = self.mul(conjugate)?;
        Some(Surd {
            a: numerator.a.over(denominator)?,
            b: numerator.b.over(denominator)?,
            d: numerator.d,
        })
    }

    pub(super) fn pow(self, by: i32) -> Option<Surd> {
        if by < 0 {
            return Surd::ONE.div(self)?.pow(by.checked_neg()?);
        }
        let mut n = by as u32;
        let mut base = self;
        let mut out = Surd::ONE;
        while n > 0 {
            if n & 1 == 1 {
                out = out.mul(base)?;
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(base)?;
            }
        }
        Some(out)
    }

    /// The exact sign of a value in this form.
    fn sign(self) -> Option<Ordering> {
        if self.b.is_zero() {
            return Some(self.a.numer().cmp(&0));
        }
        let radicand = Rational::from_int(i128::try_from(self.d).ok()?);
        // `t` decides which term is larger in magnitude.
        let t = self
            .a
            .times(self.a)?
            .minus(radicand.times(self.b.times(self.b)?)?)?;
        Some(match t.numer().cmp(&0) {
            Ordering::Greater => self.a.numer().cmp(&0),
            Ordering::Less => self.b.numer().cmp(&0),
            Ordering::Equal => {
                let a = self.a.numer().cmp(&0);
                let b = self.b.numer().cmp(&0);
                if a == b {
                    a
                } else {
                    Ordering::Equal
                }
            }
        })
    }

    /// The exact order of two values, or None when their forms cannot be
    /// compared exactly.
    pub(super) fn compare(self, other: Surd) -> Option<Ordering> {
        self.sub(other)?.sign()
    }

    /// The exact written form, as in `√2` or `1/2 - √5/2`.
    /// The same value in the checker's own input grammar, such as `sqrt(2)`,
    /// so a hint can be typed back into a note.
    pub fn written(self) -> String {
        if self.b.is_zero() {
            return rational_text(self.a);
        }
        let radical = format!("sqrt({})", self.d);
        let scaled = match (self.b.numer(), self.b.denom()) {
            (1, 1) => radical.clone(),
            (-1, 1) => format!("-{radical}"),
            (n, 1) => format!("{n}*{radical}"),
            (1, d) => format!("{radical}/{d}"),
            (-1, d) => format!("-{radical}/{d}"),
            (n, d) => format!("{n}*{radical}/{d}"),
        };
        if self.a.is_zero() {
            return scaled;
        }
        match scaled.strip_prefix('-') {
            Some(rest) => format!("{} - {rest}", rational_text(self.a)),
            None => format!("{} + {scaled}", rational_text(self.a)),
        }
    }

    pub fn text(self) -> String {
        if self.b.is_zero() {
            return rational_text(self.a);
        }
        let radical = format!("√{}", self.d);
        let scaled = match (self.b.numer(), self.b.denom()) {
            (1, 1) => radical.clone(),
            (-1, 1) => format!("-{radical}"),
            (n, 1) => format!("{n}{radical}"),
            (1, d) => format!("{radical}/{d}"),
            (-1, d) => format!("-{radical}/{d}"),
            (n, d) => format!("{n}{radical}/{d}"),
        };
        if self.a.is_zero() {
            return scaled;
        }
        match scaled.strip_prefix('-') {
            Some(rest) => format!("{} - {rest}", rational_text(self.a)),
            None => format!("{} + {scaled}", rational_text(self.a)),
        }
    }
}

fn rational_text(value: Rational) -> String {
    if value.denom() == 1 {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

/// Reads a constant expression as an exact `a + b*sqrt(d)`, or None when it
/// holds any other form, a variable, an unsupported radical, or an overflow.
pub(super) fn from_expr(expr: &Expr) -> Option<Surd> {
    match expr {
        Expr::Number(value) => Some(Surd::of_rational(*value)),
        Expr::X => None,
        Expr::Neg(a) => from_expr(a)?.neg(),
        Expr::Add(a, b) => from_expr(a)?.add(from_expr(b)?),
        Expr::Sub(a, b) => from_expr(a)?.sub(from_expr(b)?),
        Expr::Mul(a, b) => from_expr(a)?.mul(from_expr(b)?),
        Expr::Div(a, b) => from_expr(a)?.div(from_expr(b)?),
        Expr::Pow(base, by) => {
            if !(-MAX_POWER..=MAX_POWER).contains(by) {
                return None;
            }
            let value = from_expr(base)?;
            if *by == 0 && value.a.is_zero() && value.b.is_zero() {
                return None;
            }
            value.pow(*by)
        }
        Expr::Sqrt(inner) => Surd::sqrt(inner.constant()?),
        // A written power of constants whose exact value is rational, as in
        // `8^(1/3)` when it reaches here unfolded.
        Expr::Exp(base, exponent) => {
            let value = rational_power(base.constant()?, exponent.constant()?)?;
            Some(Surd::of_rational(value))
        }
        _ => None,
    }
}

/// Reads one written constant as an exact value, or None for any other shape.
/// A constant expression has no hidden domain to keep: a division by a
/// supported radical is exact, and a division by zero is refused below.
fn read(text: &str) -> Option<Surd> {
    let expr = parse(text).ok()?;
    from_expr(&expr)
}

/// One exact span. A missing bound is unbounded; the flag is closed when the
/// bound belongs to the span.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    lo: Option<(Surd, bool)>,
    hi: Option<(Surd, bool)>,
}

impl Span {
    fn all() -> Self {
        Span { lo: None, hi: None }
    }

    fn point(at: Surd) -> Self {
        Span {
            lo: Some((at, true)),
            hi: Some((at, true)),
        }
    }

    fn is_empty(self) -> Option<bool> {
        match (self.lo, self.hi) {
            (Some((lo, lo_closed)), Some((hi, hi_closed))) => Some(match lo.compare(hi)? {
                Ordering::Greater => true,
                Ordering::Equal => !(lo_closed && hi_closed),
                Ordering::Less => false,
            }),
            _ => Some(false),
        }
    }

    fn contains(self, at: Surd) -> Option<bool> {
        if let Some((lo, closed)) = self.lo {
            match at.compare(lo)? {
                Ordering::Less => return Some(false),
                Ordering::Equal if !closed => return Some(false),
                _ => {}
            }
        }
        if let Some((hi, closed)) = self.hi {
            match at.compare(hi)? {
                Ordering::Greater => return Some(false),
                Ordering::Equal if !closed => return Some(false),
                _ => {}
            }
        }
        Some(true)
    }
}

fn lower_greater(a: Span, b: Span) -> Option<bool> {
    match (a.lo, b.lo) {
        (None, _) => Some(false),
        (Some(_), None) => Some(true),
        (Some((x, _)), Some((y, _))) => x.compare(y).map(|order| order == Ordering::Greater),
    }
}

fn merges(a: Span, b: Span) -> Option<bool> {
    match (a.hi, b.lo) {
        (None, _) | (_, None) => Some(true),
        // Two spans that touch at one point merge when that point belongs to
        // either side; when both are open there it stays excluded.
        (Some((hi, hi_closed)), Some((lo, lo_closed))) => Some(match lo.compare(hi)? {
            Ordering::Less => true,
            Ordering::Equal => hi_closed || lo_closed,
            Ordering::Greater => false,
        }),
    }
}

fn merge(a: Span, b: Span) -> Option<Span> {
    let lo = match (a.lo, b.lo) {
        (None, _) | (_, None) => None,
        (Some((x, x_closed)), Some((y, y_closed))) => Some(match x.compare(y)? {
            Ordering::Less => (x, x_closed),
            Ordering::Greater => (y, y_closed),
            Ordering::Equal => (x, x_closed || y_closed),
        }),
    };
    let hi = match (a.hi, b.hi) {
        (None, _) | (_, None) => None,
        (Some((x, x_closed)), Some((y, y_closed))) => Some(match x.compare(y)? {
            Ordering::Less => (y, y_closed),
            Ordering::Greater => (x, x_closed),
            Ordering::Equal => (x, x_closed || y_closed),
        }),
    };
    Some(Span { lo, hi })
}

fn later_lower(a: Span, b: Span) -> Option<(Option<Surd>, bool)> {
    match (a.lo, b.lo) {
        (None, None) => Some((None, false)),
        (None, Some((value, closed))) => Some((Some(value), closed)),
        (Some((value, closed)), None) => Some((Some(value), closed)),
        (Some((x, x_closed)), Some((y, y_closed))) => Some(match x.compare(y)? {
            Ordering::Less => (Some(y), y_closed),
            Ordering::Greater => (Some(x), x_closed),
            Ordering::Equal => (Some(x), x_closed && y_closed),
        }),
    }
}

fn earlier_upper(a: Span, b: Span) -> Option<(Option<Surd>, bool)> {
    match (a.hi, b.hi) {
        (None, None) => Some((None, false)),
        (None, Some((value, closed))) => Some((Some(value), closed)),
        (Some((value, closed)), None) => Some((Some(value), closed)),
        (Some((x, x_closed)), Some((y, y_closed))) => Some(match x.compare(y)? {
            Ordering::Less => (Some(x), x_closed),
            Ordering::Greater => (Some(y), y_closed),
            Ordering::Equal => (Some(x), x_closed && y_closed),
        }),
    }
}

/// A finite union of exact spans. Construction drops empty spans, sorts by
/// lower bound, and merges touching spans only when the shared bound is
/// closed on both sides.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Set {
    spans: Vec<Span>,
}

impl Set {
    fn new(spans: Vec<Span>) -> Option<Self> {
        let mut kept = Vec::new();
        for span in spans {
            if !span.is_empty()? {
                kept.push(span);
            }
        }
        // Bubble sort with restarts, because a comparison that is not exact
        // refuses the whole set instead of ordering by a guess.
        let mut i = 0;
        while i + 1 < kept.len() {
            if lower_greater(kept[i], kept[i + 1])? {
                kept.swap(i, i + 1);
                i = 0;
            } else {
                i += 1;
            }
        }
        let mut out: Vec<Span> = Vec::new();
        for span in kept {
            match out.pop() {
                None => out.push(span),
                Some(last) => {
                    if merges(last, span)? {
                        out.push(merge(last, span)?);
                    } else {
                        out.push(last);
                        out.push(span);
                    }
                }
            }
        }
        Some(Set { spans: out })
    }

    fn intersect(&self, other: &Set) -> Option<Self> {
        let mut spans = Vec::new();
        for a in &self.spans {
            for b in &other.spans {
                let (lo, lo_closed) = later_lower(*a, *b)?;
                let (hi, hi_closed) = earlier_upper(*a, *b)?;
                let span = Span {
                    lo: lo.map(|value| (value, lo_closed)),
                    hi: hi.map(|value| (value, hi_closed)),
                };
                if !span.is_empty()? {
                    spans.push(span);
                }
            }
        }
        Set::new(spans)
    }

    fn contains(&self, at: Surd) -> Option<bool> {
        for span in &self.spans {
            if span.contains(at)? {
                return Some(true);
            }
        }
        Some(false)
    }

    /// Whether any written bound is not rational, so the rational-boundary
    /// lane cannot describe this set.
    fn has_irrational(&self) -> bool {
        self.spans.iter().any(|span| {
            span.lo.is_some_and(|(at, _)| !at.is_rational())
                || span.hi.is_some_and(|(at, _)| !at.is_rational())
        })
    }

    fn without_point(&self, at: Surd) -> Option<Self> {
        let mut spans = Vec::new();
        for span in &self.spans {
            if span.contains(at)? {
                spans.push(Span {
                    lo: span.lo,
                    hi: Some((at, false)),
                });
                spans.push(Span {
                    lo: Some((at, false)),
                    hi: span.hi,
                });
            } else {
                spans.push(*span);
            }
        }
        Set::new(spans)
    }

    /// One exact point `b` has that `a` does not: a false solution as
    /// written in `b`. `None` inside means there is no such point;
    /// `None` outside means the sets could not be compared exactly.
    fn extra_point(a: &Set, b: &Set) -> Option<Option<Surd>> {
        let candidates = Set::candidates(a, b)?;
        for at in candidates {
            if b.contains(at)? && !a.contains(at)? {
                return Some(Some(at));
            }
        }
        Some(None)
    }

    /// One exact point where the two sets differ, the second field true when
    /// this set has it and the other does not. `None` outside means the two
    /// sets could not be compared exactly.
    fn difference(a: &Set, b: &Set) -> Option<Option<(Surd, bool)>> {
        for at in Set::candidates(a, b)? {
            let in_a = a.contains(at)?;
            let in_b = b.contains(at)?;
            if in_a != in_b {
                return Some(Some((at, in_a)));
            }
        }
        Some(None)
    }

    /// Every exact probe point the comparisons use: each written bound,
    /// the points one step either side of it, midpoints of neighbouring
    /// bounds, and zero when neither set has a bound. `None` when a probe
    /// cannot be formed or ordered exactly.
    fn candidates(a: &Set, b: &Set) -> Option<Vec<Surd>> {
        let mut marks: Vec<Surd> = Vec::new();
        for set in [a, b] {
            for span in &set.spans {
                if let Some((at, _)) = span.lo {
                    if !marks.contains(&at) {
                        marks.push(at);
                    }
                }
                if let Some((at, _)) = span.hi {
                    if !marks.contains(&at) {
                        marks.push(at);
                    }
                }
            }
        }
        let mut i = 0;
        while i + 1 < marks.len() {
            if marks[i].compare(marks[i + 1])? == Ordering::Greater {
                marks.swap(i, i + 1);
                i = 0;
            } else {
                i += 1;
            }
        }
        let mut candidates: Vec<Surd> = Vec::new();
        for (index, mark) in marks.iter().enumerate() {
            candidates.push(*mark);
            candidates.push(mark.sub(Surd::ONE)?);
            candidates.push(mark.add(Surd::ONE)?);
            if let Some(next) = marks.get(index + 1) {
                // A midpoint that cannot be formed exactly refuses the whole
                // comparison; skipping it could miss a difference in the gap.
                candidates.push(midpoint(*mark, *next)?);
            }
        }
        if marks.is_empty() {
            candidates.push(Surd::ZERO);
        }
        Some(candidates)
    }
}

fn midpoint(a: Surd, b: Surd) -> Option<Surd> {
    a.add(b)?.div(Surd::of_rational(Rational::from_int(2)))
}

fn sort_surds(values: &mut [Surd]) -> Option<()> {
    let mut i = 0;
    while i + 1 < values.len() {
        if values[i].compare(values[i + 1])? == Ordering::Greater {
            values.swap(i, i + 1);
            i = 0;
        } else {
            i += 1;
        }
    }
    Some(())
}

/// Every distinct real root of a polynomial of degree at most two. None when
/// the degree is higher, or when a root lies outside the supported field.
fn real_roots(poly: &Polynomial) -> Option<Vec<Surd>> {
    match poly.degree().unwrap_or(0) {
        0 => Some(Vec::new()),
        1 => {
            let root = poly.coeff(0).negated()?.over(poly.coeff(1))?;
            Some(vec![Surd::of_rational(root)])
        }
        2 => {
            let a = poly.coeff(2);
            let b = poly.coeff(1);
            let c = poly.coeff(0);
            let four_ac = Rational::from_int(4).times(a.times(c)?)?;
            let delta = b.times(b)?.minus(four_ac)?;
            if delta.numer() < 0 {
                return Some(Vec::new());
            }
            let root = Surd::sqrt(delta)?;
            let centre = Surd::of_rational(b.negated()?).div(Surd::of_rational(
                Rational::from_int(2).times(a)?,
            ))?;
            let spread = root.div(Surd::of_rational(Rational::from_int(2).times(a)?))?;
            let first = centre.add(spread)?;
            let second = centre.sub(spread)?;
            let mut roots = vec![first];
            if first != second {
                roots.push(second);
            }
            Some(roots)
        }
        _ => None,
    }
}

/// The exact value of a polynomial at one exact point.
fn evaluate(poly: &Polynomial, at: Surd) -> Option<Surd> {
    let degree = poly.degree().unwrap_or(0);
    let mut value = Surd::ZERO;
    for power in (0..=degree).rev() {
        value = value
            .mul(at)?
            .add(Surd::of_rational(poly.coeff(power)))?;
    }
    Some(value)
}

fn matches(op: Op, order: Ordering) -> bool {
    match op {
        Op::Lt => order == Ordering::Less,
        Op::Le => order != Ordering::Greater,
        Op::Gt => order == Ordering::Greater,
        Op::Ge => order != Ordering::Less,
        Op::Eq | Op::Ne => false,
    }
}

/// The exact set where a polynomial of degree at most two satisfies `op 0`.
fn relation_set(poly: &Polynomial, op: Op) -> Option<Set> {
    if poly.is_zero() {
        return Set::new(match op {
            Op::Eq | Op::Le | Op::Ge => vec![Span::all()],
            Op::Ne | Op::Lt | Op::Gt => Vec::new(),
        });
    }
    // A not-equal claim is outside this slice.
    if op == Op::Ne {
        return None;
    }
    let mut roots = real_roots(poly)?;
    sort_surds(&mut roots)?;
    roots.dedup();
    if op == Op::Eq {
        return Set::new(roots.iter().map(|root| Span::point(*root)).collect());
    }
    if roots.is_empty() {
        let order = evaluate(poly, Surd::ZERO)?.sign()?;
        return Set::new(if matches(op, order) {
            vec![Span::all()]
        } else {
            Vec::new()
        });
    }
    let mut spans = Vec::new();
    for i in 0..=roots.len() {
        let (sample, lo, hi) = if i == 0 {
            (
                roots[0].sub(Surd::ONE)?,
                None,
                Some((roots[0], false)),
            )
        } else if i == roots.len() {
            (
                roots[roots.len() - 1].add(Surd::ONE)?,
                Some((roots[roots.len() - 1], false)),
                None,
            )
        } else {
            (
                midpoint(roots[i - 1], roots[i])?,
                Some((roots[i - 1], false)),
                Some((roots[i], false)),
            )
        };
        let order = evaluate(poly, sample)?.sign()?;
        if matches(op, order) {
            spans.push(Span { lo, hi });
        }
    }
    if matches!(op, Op::Le | Op::Ge) {
        for root in &roots {
            spans.push(Span::point(*root));
        }
    }
    Set::new(spans)
}

/// The exact set where `left - right` satisfies `op`, with both sides read as
/// rational-coefficient polynomials in x.
fn polynomial_relation(left: &str, right: &str, op: Op) -> Option<Set> {
    let l = parse(left).ok()?;
    let r = parse(right).ok()?;
    if l.has_special() || r.has_special() || l.has_hidden_domain() || r.has_hidden_domain() {
        return None;
    }
    let delta = Polynomial::from_expr(&l)
        .ok()?
        .sub(&Polynomial::from_expr(&r).ok()?)
        .ok()?;
    relation_set(&delta, op)
}

/// The exact solution set of one written equation, keeping its written
/// exclusions.
fn equation_set(text: &str) -> Option<Set> {
    let (left, right) = split_exact_equality(text)?;
    let l = parse(left).ok()?;
    let r = parse(right).ok()?;
    if l.has_special() || r.has_special() {
        return None;
    }
    let delta = RationalFunction::from_expr(&l)
        .ok()?
        .add(&RationalFunction::from_expr(&r).ok()?, true)
        .ok()?;
    let mut excluded = Vec::new();
    for poly in &delta.exclusions {
        excluded.extend(real_roots(poly)?);
    }
    if delta.numerator.is_zero() {
        let mut set = Set::new(vec![Span::all()])?;
        for at in excluded {
            set = set.without_point(at)?;
        }
        return Some(set);
    }
    let mut points = real_roots(&delta.numerator)?;
    points.retain(|point| !excluded.contains(point));
    Set::new(points.iter().map(|point| Span::point(*point)).collect())
}

/// Whether a line names an equation's solution set or an inequality's. The
/// two are never one step, so a pair with different kinds stays grey.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Equation,
    Inequality,
}

/// The set a written union of `x = ...` points and interval chains names, or
/// None for any other shape or a union that mixes the two kinds.
fn written_set(line: &str) -> Option<(Kind, Set)> {
    let pieces = split_disjunction(line).ok()?;
    let mut spans = Vec::new();
    let mut kind: Option<Kind> = None;
    for piece in pieces {
        let ops = relation_ops(piece);
        if ops.is_empty() {
            return None;
        }
        let parts = operands(piece, &ops).ok()?;
        let piece_kind = if ops.iter().all(|(_, _, op)| *op == Op::Eq) {
            Kind::Equation
        } else {
            Kind::Inequality
        };
        if kind.is_some_and(|seen| seen != piece_kind) {
            return None;
        }
        kind = Some(piece_kind);
        if ops.iter().all(|(_, _, op)| *op == Op::Eq) {
            let mut found = false;
            let mut values: Vec<Surd> = Vec::new();
            for part in &parts {
                if part.trim() == "x" {
                    if found {
                        return None;
                    }
                    found = true;
                } else {
                    values.push(read(part)?);
                }
            }
            if !found || values.is_empty() {
                return None;
            }
            let first = values[0];
            for other in &values[1..] {
                if first.compare(*other)? != Ordering::Equal {
                    return None;
                }
            }
            spans.push(Span::point(first));
            continue;
        }
        if ops.iter().any(|(_, _, op)| matches!(op, Op::Eq | Op::Ne)) {
            return None;
        }
        if parts.len() == 2 {
            let (left, right) = (parts[0].trim(), parts[1].trim());
            let op = ops[0].2;
            let (bound, x_first) = if left == "x" {
                (read(right)?, true)
            } else if right == "x" {
                (read(left)?, false)
            } else {
                return None;
            };
            let lower = match op {
                Op::Gt | Op::Ge => x_first,
                Op::Lt | Op::Le => !x_first,
                Op::Eq | Op::Ne => return None,
            };
            let closed = matches!(op, Op::Ge | Op::Le);
            spans.push(if lower {
                Span {
                    lo: Some((bound, closed)),
                    hi: None,
                }
            } else {
                Span {
                    lo: None,
                    hi: Some((bound, closed)),
                }
            });
            continue;
        }
        if parts.len() == 3 && parts[1].trim() == "x" {
            let low = read(parts[0])?;
            let high = read(parts[2])?;
            let (low_op, high_op) = (ops[0].2, ops[1].2);
            if !matches!(low_op, Op::Lt | Op::Le) || !matches!(high_op, Op::Lt | Op::Le) {
                return None;
            }
            spans.push(Span {
                lo: Some((low, matches!(low_op, Op::Le))),
                hi: Some((high, matches!(high_op, Op::Le))),
            });
            continue;
        }
        return None;
    }
    Some((kind?, Set::new(spans)?))
}

/// The set a relation line in x names: quadratic polynomial relations, or the
/// written point and interval forms. A line that mixes an equation with an
/// inequality is refused, exactly as the rational lane refuses it.
fn relation_line_set(line: &str) -> Option<(Kind, Set)> {
    let pieces = split_disjunction(line).ok()?;
    let mut spans = Vec::new();
    let mut found = false;
    let mut kind: Option<Kind> = None;
    for piece in pieces {
        let conjuncts = split_conjunction(piece).ok()?;
        let mut piece_set: Option<Set> = None;
        for conjunct in conjuncts {
            let ops = relation_ops(conjunct);
            if ops.is_empty() {
                return None;
            }
            let parts = operands(conjunct, &ops).ok()?;
            let mut conjunct_set: Option<Set> = None;
            let conjunct_kind = if ops.iter().all(|(_, _, op)| *op == Op::Eq) {
                Kind::Equation
            } else {
                Kind::Inequality
            };
            if kind.is_some_and(|seen| seen != conjunct_kind) {
                return None;
            }
            kind = Some(conjunct_kind);
            if ops.iter().all(|(_, _, op)| *op == Op::Eq) {
                for pair in parts.windows(2) {
                    let text = format!("{}={}", pair[0], pair[1]);
                    let set = equation_set(&text)?;
                    conjunct_set = Some(match conjunct_set {
                        None => set,
                        Some(acc) => acc.intersect(&set)?,
                    });
                }
            } else {
                if ops.iter().any(|(_, _, op)| *op == Op::Eq) {
                    return None;
                }
                for (index, &(_, _, op)) in ops.iter().enumerate() {
                    let set = polynomial_relation(parts[index], parts[index + 1], op)?;
                    conjunct_set = Some(match conjunct_set {
                        None => set,
                        Some(acc) => acc.intersect(&set)?,
                    });
                }
            }
            let set = conjunct_set?;
            piece_set = Some(match piece_set {
                None => set,
                Some(acc) => acc.intersect(&set)?,
            });
        }
        spans.extend(piece_set?.spans);
        found = true;
    }
    if !found {
        return None;
    }
    Some((kind?, Set::new(spans)?))
}

fn line_set(line: &str) -> Option<(Kind, Set)> {
    written_set(line).or_else(|| relation_line_set(line))
}

fn has_sqrt(expr: &Expr) -> bool {
    match expr {
        Expr::Sqrt(_) => true,
        Expr::Neg(a)
        | Expr::Abs(a)
        | Expr::Pow(a, _)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a)
        | Expr::Angle(a, _) => has_sqrt(a),
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Exp(a, b)
        | Expr::Log { base: a, arg: b } => has_sqrt(a) || has_sqrt(b),
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
    }
}

/// Whether the line writes a square root (including half-integer powers such
/// as `^(0.5)`, `^(1 / 2)`, or `^(3/2)`), so this lane is interested at all.
fn mentions_radical(line: &str) -> bool {
    if line.contains("sqrt") || line.contains('√') {
        return true;
    }
    if !line.contains('^') {
        return false;
    }
    let ops = relation_ops(line);
    if ops.len() != 1 {
        return false;
    }
    operands(line, &ops)
        .ok()
        .is_some_and(|parts| parts.iter().any(|part| parse(part).is_ok_and(|e| has_sqrt(&e))))
}

/// Whether two exact values are the same number, even when their forms
/// cannot be ordered against each other. A value with a nonzero radical
/// coefficient is irrational, and distinct square-free radicands above one
/// are independent over the rationals, so equality needs the same radicand
/// and the same coefficients; two rationals compare by value alone.
fn same_value(left: Surd, right: Surd) -> bool {
    if left.b.is_zero() && right.b.is_zero() {
        return left.a == right.a;
    }
    if left.b.is_zero() || right.b.is_zero() {
        return false;
    }
    left.d == right.d && left.a == right.a && left.b == right.b
}

/// One exact constant claim, judged on its own exact values. None when either
/// side is not one exact value or both are already rational.
fn constant_claim(line: &str) -> Option<Step> {
    let ops = relation_ops(line);
    if ops.len() != 1 {
        return None;
    }
    let parts = operands(line, &ops).ok()?;
    if parts.iter().any(|part| part.contains('x')) {
        return None;
    }
    let left = read(parts[0])?;
    let right = read(parts[1])?;
    // A plain rational claim belongs to the exact numeric lane; a written
    // radical that reduces to a rational is judged here, exactly.
    if left.is_rational() && right.is_rational() && !mentions_radical(line) {
        return None;
    }
    // Equality is decidable even when the two forms cannot be ordered, as
    // in `sqrt(50) = 2sqrt(5)`; an ordering between different radicands is
    // not, and stays grey.
    let holds = match ops[0].2 {
        Op::Eq => match left.compare(right) {
            Some(order) => order == Ordering::Equal,
            None => same_value(left, right),
        },
        Op::Ne => !same_value(left, right),
        op => {
            let order = left.compare(right)?;
            match op {
                Op::Lt => order == Ordering::Less,
                Op::Le => order != Ordering::Greater,
                Op::Gt => order == Ordering::Greater,
                Op::Ge => order != Ordering::Less,
                Op::Eq | Op::Ne => unreachable!("handled above"),
            }
        }
    };
    Some(if holds {
        Step::Right
    } else {
        Step::Wrong {
            counterexample: Counterexample::quadratic(AlgebraicEvidence::Values { left, right }),
        }
    })
}

/// Checks one step whose exact values involve a quadratic root, or None when
/// the pair is outside this slice so another lane may judge it.
pub(super) fn check(previous: &str, current: &str) -> Option<Step> {
    let previous_has_x = previous.contains('x');
    let current_has_x = current.contains('x');
    if previous_has_x != current_has_x {
        return None;
    }
    if !current_has_x {
        if !mentions_radical(previous) && !mentions_radical(current) {
            return None;
        }
        if let Some(step) = constant_claim(current) {
            return Some(step);
        }
        // A written radical this slice cannot read must not fall through to
        // a lane that compares empty solution sets and calls it right.
        // A pure constant claim is the exception: the constants lane
        // judges it on its exact values below, radical products and
        // all, so this slice yields there instead of greying it.
        if mentions_radical(current) && !is_constant_claim(current) {
            return Some(Step::Unsupported(StepError::UnsupportedRadical));
        }
        return None;
    }
    let (left_kind, left) = line_set(previous)?;
    let (right_kind, right) = line_set(current)?;
    // An equation and an inequality are never one step.
    if left_kind != right_kind {
        return None;
    }
    // A set with only rational bounds is the rational lane's business.
    if !left.has_irrational() && !right.has_irrational() {
        return None;
    }
    match Set::difference(&left, &right)? {
        None => Some(Step::Right),
        Some((_, true))
            if matches!(left_kind, Kind::Equation) && !right.spans.is_empty() =>
        {
            // The written set misses a proven point. It is grey as
            // incomplete only when nothing written is false: a nonempty
            // equation set with no point outside the proven set. Any
            // false point is red with that exact point as the witness.
            match Set::extra_point(&left, &right)? {
                None => Some(Step::Unsupported(StepError::IncompleteSolutions)),
                Some(extra) => Some(Step::Wrong {
                    counterexample: Counterexample::quadratic(AlgebraicEvidence::Point {
                        at: extra,
                        missing: false,
                    }),
                }),
            }
        }
        Some((at, missing)) => Some(Step::Wrong {
            counterexample: Counterexample::quadratic(AlgebraicEvidence::Point { at, missing }),
        }),
    }
}
