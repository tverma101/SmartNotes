//! Exact conic claims: ellipses, hyperbolas and parabolas with no `xy`
//! term. Circles stay with `coord`.
//!
//! An equation step compares the two written equations as polynomials up
//! to a nonzero rational multiple, so standard form, general form, a
//! scaled equation and a completed square all meet. A wrong step is red
//! only at an exact point on exactly one conic, found from the conics'
//! own geometry or a small rational grid; with no such point the line
//! stays grey.
//!
//! A property claim names one fact about the conic on the line above:
//! `centre: (h, k)`, `vertex: (h, k)`, `vertices: (h, k), (h, k)`,
//! `focus: (x, y)`, `foci: (x, y), (x, y)`, `major axis length: L`,
//! `minor axis length: L`, `transverse axis length: L`,
//! `conjugate axis length: L`, `eccentricity: e`, `directrix: x = a`,
//! `directrices: x = a, x = b`, `asymptote: y = mx + b` and
//! `asymptotes: ..., ...`. The `=` separator is accepted in place of
//! `:`. Every value is exact: rationals and one-radical surds, never a
//! decimal approximation of an irrational. An `xy` term is grey.

use super::*;
use std::collections::BTreeMap;

const MAX_CONIC_EXPONENT: u32 = 8;
const MAX_CONIC_TERMS: usize = 128;
const MAX_CONIC_DEPTH: usize = 48;
const MAX_SURD_DEPTH: usize = 48;

/// One parsed expression in `x` and `y` over the rationals.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PExpr {
    Number(Rational),
    X,
    Y,
    Neg(Box<PExpr>),
    Add(Box<PExpr>, Box<PExpr>),
    Sub(Box<PExpr>, Box<PExpr>),
    Mul(Box<PExpr>, Box<PExpr>),
    Div(Box<PExpr>, Box<PExpr>),
    Pow(Box<PExpr>, i32),
}

struct ConicReader {
    s: Vec<char>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl ConicReader {
    fn new(text: &str) -> Self {
        ConicReader {
            s: text.chars().collect(),
            at: 0,
            deep: 0,
            nodes: 0,
        }
    }

    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
    }

    fn bump(&mut self) -> Result<(), StepError> {
        self.nodes += 1;
        if self.nodes > MAX_NODES {
            return Err(StepError::UnsupportedConic);
        }
        Ok(())
    }

    fn at_factor_start(&self) -> bool {
        // Two numbers side by side are a mixed number or a misread sign,
        // never a product, so a digit does not start an implied factor.
        matches!(self.peek(), Some('(') | Some('x' | 'X' | 'y' | 'Y'))
    }

    fn expr(&mut self) -> Result<PExpr, StepError> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = PExpr::Add(Box::new(left), Box::new(right));
                }
                Some(c) if "-−–".contains(c) => {
                    self.at += 1;
                    let right = self.term()?;
                    self.bump()?;
                    left = PExpr::Sub(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn term(&mut self) -> Result<PExpr, StepError> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(c) if "*×·".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = PExpr::Mul(Box::new(left), Box::new(right));
                }
                Some(c) if "/÷".contains(c) => {
                    self.at += 1;
                    let right = self.unary()?;
                    self.bump()?;
                    left = PExpr::Div(Box::new(left), Box::new(right));
                }
                _ if self.at_factor_start() => {
                    let right = self.unary()?;
                    self.bump()?;
                    left = PExpr::Mul(Box::new(left), Box::new(right));
                }
                _ => return Ok(left),
            }
        }
    }

    fn unary(&mut self) -> Result<PExpr, StepError> {
        self.deep += 1;
        if self.deep > MAX_CONIC_DEPTH {
            self.deep -= 1;
            return Err(StepError::UnsupportedConic);
        }
        let out = self.unary_inner();
        self.deep -= 1;
        out
    }

    fn unary_inner(&mut self) -> Result<PExpr, StepError> {
        self.space();
        match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some(c) if "-−–".contains(c) => {
                self.at += 1;
                self.bump()?;
                Ok(PExpr::Neg(Box::new(self.unary()?)))
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Result<PExpr, StepError> {
        let base = self.primary()?;
        self.space();
        if self.peek() == Some('^') {
            self.at += 1;
            self.space();
            let paren = self.peek() == Some('(');
            if paren {
                self.at += 1;
            }
            self.space();
            let sign = if self.peek() == Some('+') {
                self.at += 1;
                1i64
            } else if self.peek().is_some_and(|c| "-−–".contains(c)) {
                self.at += 1;
                -1i64
            } else {
                1i64
            };
            self.space();
            let mut n = 0i64;
            let mut any = false;
            while let Some(v) = self.peek().and_then(|c| c.to_digit(10)) {
                n = n
                    .checked_mul(10)
                    .and_then(|n| n.checked_add(i64::from(v)))
                    .ok_or(StepError::UnsupportedConic)?;
                any = true;
                self.at += 1;
            }
            if !any {
                return Err(StepError::UnsupportedConic);
            }
            self.space();
            if paren {
                if self.peek() != Some(')') {
                    return Err(StepError::UnsupportedConic);
                }
                self.at += 1;
            }
            let by = i32::try_from(sign * n).map_err(|_| StepError::UnsupportedConic)?;
            self.bump()?;
            return Ok(PExpr::Pow(Box::new(base), by));
        }
        Ok(base)
    }

    fn primary(&mut self) -> Result<PExpr, StepError> {
        self.bump()?;
        self.space();
        if self.peek() == Some('(') {
            self.at += 1;
            let out = self.expr()?;
            self.space();
            if self.peek() != Some(')') {
                return Err(StepError::UnsupportedConic);
            }
            self.at += 1;
            return Ok(out);
        }
        match self.peek() {
            Some('x' | 'X') => {
                self.at += 1;
                self.no_alnum()?;
                Ok(PExpr::X)
            }
            Some('y' | 'Y') => {
                self.at += 1;
                self.no_alnum()?;
                Ok(PExpr::Y)
            }
            Some(c) if c.is_ascii_digit() || c == '.' => self.number(),
            _ => Err(StepError::UnsupportedConic),
        }
    }

    fn no_alnum(&self) -> Result<(), StepError> {
        if self.peek().is_some_and(|c| c.is_ascii_alphanumeric()) {
            Err(StepError::UnsupportedConic)
        } else {
            Ok(())
        }
    }

    fn number(&mut self) -> Result<PExpr, StepError> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n
                        .checked_mul(10)
                        .and_then(|v| v.checked_add(i128::from(c as u32 - '0' as u32)))
                        .ok_or(StepError::Overflow)?;
                    if dot {
                        d = d.checked_mul(10).ok_or(StepError::Overflow)?;
                        places += 1;
                    }
                    digits += 1;
                    self.at += 1;
                }
                '.' if !dot => {
                    dot = true;
                    self.at += 1;
                }
                _ => break,
            }
        }
        if digits == 0 || (dot && places == 0) {
            return Err(StepError::UnsupportedConic);
        }
        let value = Rational::new(n, d).ok_or(StepError::Overflow)?;
        Ok(PExpr::Number(value))
    }
}

fn parse_conic_expr(text: &str) -> Result<PExpr, StepError> {
    let mut reader = ConicReader::new(text);
    let out = reader.expr()?;
    reader.space();
    if reader.at != reader.s.len() {
        return Err(StepError::UnsupportedConic);
    }
    Ok(out)
}

/// An exact polynomial in `x` and `y`: one rational per exponent pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ConicPoly {
    terms: BTreeMap<(u32, u32), Rational>,
}

impl ConicPoly {
    fn zero() -> Self {
        ConicPoly {
            terms: BTreeMap::new(),
        }
    }

    fn constant(value: Rational) -> Result<Self, StepError> {
        let mut poly = Self::zero();
        poly.add_term((0, 0), value)?;
        Ok(poly)
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub(super) fn coeff(&self, xpow: u32, ypow: u32) -> Rational {
        self.terms.get(&(xpow, ypow)).copied().unwrap_or(Rational::ZERO)
    }

    fn add_term(&mut self, exps: (u32, u32), value: Rational) -> Result<(), StepError> {
        if value.is_zero() {
            return Ok(());
        }
        if exps.0 > MAX_CONIC_EXPONENT || exps.1 > MAX_CONIC_EXPONENT {
            return Err(StepError::UnsupportedConic);
        }
        let slot = self.terms.entry(exps).or_insert(Rational::ZERO);
        *slot = slot.plus(value).ok_or(StepError::Overflow)?;
        if slot.is_zero() {
            self.terms.remove(&exps);
        }
        if self.terms.len() > MAX_CONIC_TERMS {
            return Err(StepError::UnsupportedConic);
        }
        Ok(())
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (exps, value) in &self.terms {
            out.add_term(*exps, value.negated().ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (exps, value) in &other.terms {
            out.add_term(*exps, *value)?;
        }
        Ok(out)
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        self.add(&other.neg()?)
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (aexps, a) in &self.terms {
            for (bexps, b) in &other.terms {
                let exps = (aexps.0 + bexps.0, aexps.1 + bexps.1);
                out.add_term(exps, a.times(*b).ok_or(StepError::Overflow)?)?;
            }
        }
        Ok(out)
    }

    fn pow(&self, by: u32) -> Result<Self, StepError> {
        let mut out = Self::constant(Rational::ONE)?;
        for _ in 0..by {
            out = out.mul(self)?;
        }
        Ok(out)
    }

    fn scale(&self, by: Rational) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (exps, value) in &self.terms {
            out.add_term(*exps, value.times(by).ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn as_constant(&self) -> Option<Rational> {
        match self.terms.len() {
            0 => Some(Rational::ZERO),
            1 => {
                let (exps, value) = self.terms.iter().next()?;
                if *exps == (0, 0) {
                    Some(*value)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn evaluate(&self, x: Surd, y: Surd) -> Option<Surd> {
        let mut total = Surd::ZERO;
        for (exps, value) in &self.terms {
            let mut term = Surd::of_rational(*value);
            term = term.mul(x.pow(i32::try_from(exps.0).ok()?)?)?;
            term = term.mul(y.pow(i32::try_from(exps.1).ok()?)?)?;
            total = total.add(term)?;
        }
        Some(total)
    }
}

fn poly_of(expr: &PExpr) -> Result<ConicPoly, StepError> {
    match expr {
        PExpr::Number(value) => ConicPoly::constant(*value),
        PExpr::X => {
            let mut poly = ConicPoly::zero();
            poly.add_term((1, 0), Rational::ONE)?;
            Ok(poly)
        }
        PExpr::Y => {
            let mut poly = ConicPoly::zero();
            poly.add_term((0, 1), Rational::ONE)?;
            Ok(poly)
        }
        PExpr::Neg(inner) => poly_of(inner)?.neg(),
        PExpr::Add(a, b) => poly_of(a)?.add(&poly_of(b)?),
        PExpr::Sub(a, b) => poly_of(a)?.sub(&poly_of(b)?),
        PExpr::Mul(a, b) => poly_of(a)?.mul(&poly_of(b)?),
        PExpr::Div(a, b) => {
            let divisor = poly_of(b)?
                .as_constant()
                .ok_or(StepError::UnsupportedConic)?;
            if divisor.is_zero() {
                return Err(StepError::UnsupportedConic);
            }
            poly_of(a)?.scale(Rational::ONE.over(divisor).ok_or(StepError::Overflow)?)
        }
        PExpr::Pow(base, by) => {
            if *by < 0 {
                let value = poly_of(base)?
                    .as_constant()
                    .ok_or(StepError::UnsupportedConic)?;
                let value = value.pow(*by).ok_or(StepError::Overflow)?;
                ConicPoly::constant(value)
            } else {
                let by = u32::try_from(*by).map_err(|_| StepError::UnsupportedConic)?;
                if by > MAX_CONIC_EXPONENT {
                    return Err(StepError::UnsupportedConic);
                }
                poly_of(base)?.pow(by)
            }
        }
    }
}

/// Whether two polynomials are one nonzero rational multiple of each
/// other, so they vanish at exactly the same points.
pub(super) fn polys_proportional(a: &ConicPoly, b: &ConicPoly) -> bool {
    if a.is_zero() || b.is_zero() {
        return a.is_zero() && b.is_zero();
    }
    if a.terms.len() != b.terms.len() {
        return false;
    }
    let Some((first_exps, first_a)) = a.terms.iter().next() else {
        return false;
    };
    let Some(first_b) = b.terms.get(first_exps) else {
        return false;
    };
    let Some(ratio) = first_a.over(*first_b) else {
        return false;
    };
    if ratio.is_zero() {
        return false;
    }
    a.terms.iter().all(|(exps, value)| {
        b.terms
            .get(exps)
            .and_then(|other| other.times(ratio).filter(|scaled| *scaled == *value))
            .is_some()
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ConicKind {
    Ellipse,
    Hyperbola,
    Parabola,
}

struct Geometry {
    kind: ConicKind,
    centre: Option<(Rational, Rational)>,
    vertex: Option<(Rational, Rational)>,
    /// Squared major semi-axis (transverse for a hyperbola) and squared
    /// minor semi-axis (conjugate for a hyperbola).
    a_sq: Rational,
    b_sq: Rational,
    /// Transverse axis is horizontal (hyperbola) or major axis is
    /// horizontal (ellipse).
    horizontal: bool,
    /// Parabola focal parameter `p` (signed).
    p: Rational,
    vertical_parabola: bool,
}

fn sign_of(value: Rational) -> i32 {
    value.numer().cmp(&0) as i32
}

/// The standard-form geometry of a non-degenerate conic polynomial.
/// `None` means degenerate (a point, two lines, one line or empty), in
/// which case only the equation comparison can judge.
fn geometry(poly: &ConicPoly) -> Option<Geometry> {
    let a = poly.coeff(2, 0);
    let b = poly.coeff(0, 2);
    let d = poly.coeff(1, 0);
    let e = poly.coeff(0, 1);
    let f = poly.coeff(0, 0);
    if !a.is_zero() && !b.is_zero() {
        let h = d.over(a.times(Rational::from_int(2))?)?.negated()?;
        let k = e.over(b.times(Rational::from_int(2))?)?.negated()?;
        let c0 = a
            .times(h.times(h)?)?
            .plus(b.times(k.times(k)?)?)?
            .minus(f)?;
        if c0.is_zero() {
            return None;
        }
        if sign_of(a) == sign_of(b) {
            if sign_of(c0) != sign_of(a) {
                return None;
            }
            let x_sq = c0.over(a)?;
            let y_sq = c0.over(b)?;
            let (a_sq, b_sq, horizontal) = if x_sq.minus(y_sq).is_some_and(|d| d.numer().cmp(&0) != std::cmp::Ordering::Less) {
                (x_sq, y_sq, true)
            } else {
                (y_sq, x_sq, false)
            };
            return Some(Geometry {
                kind: ConicKind::Ellipse,
                centre: Some((h, k)),
                vertex: None,
                a_sq,
                b_sq,
                horizontal,
                p: Rational::ZERO,
                vertical_parabola: false,
            });
        }
        // Hyperbola: the transverse term shares the sign of `c0`.
        let a_sq = c0.over(a)?;
        let b_sq = c0.over(b)?;
        if sign_of(a_sq) > 0 {
            return Some(Geometry {
                kind: ConicKind::Hyperbola,
                centre: Some((h, k)),
                vertex: None,
                a_sq,
                b_sq: b_sq.negated()?,
                horizontal: true,
                p: Rational::ZERO,
                vertical_parabola: false,
            });
        }
        return Some(Geometry {
            kind: ConicKind::Hyperbola,
            centre: Some((h, k)),
            vertex: None,
            a_sq: b_sq,
            b_sq: a_sq.negated()?,
            horizontal: false,
            p: Rational::ZERO,
            vertical_parabola: false,
        });
    }
    if !a.is_zero() && b.is_zero() && !e.is_zero() {
        let h = d.over(a.times(Rational::from_int(2))?)?.negated()?;
        let k = a
            .times(h.times(h)?)?
            .minus(f)?
            .over(e)?;
        let p = e
            .over(a.times(Rational::from_int(4))?)?
            .negated()?;
        return Some(Geometry {
            kind: ConicKind::Parabola,
            centre: None,
            vertex: Some((h, k)),
            a_sq: Rational::ZERO,
            b_sq: Rational::ZERO,
            horizontal: false,
            p,
            vertical_parabola: true,
        });
    }
    if !b.is_zero() && a.is_zero() && !d.is_zero() {
        let k = e.over(b.times(Rational::from_int(2))?)?.negated()?;
        let h = b
            .times(k.times(k)?)?
            .minus(f)?
            .over(d)?;
        let p = d
            .over(b.times(Rational::from_int(4))?)?
            .negated()?;
        return Some(Geometry {
            kind: ConicKind::Parabola,
            centre: None,
            vertex: Some((h, k)),
            a_sq: Rational::ZERO,
            b_sq: Rational::ZERO,
            horizontal: true,
            p,
            vertical_parabola: false,
        });
    }
    None
}

fn point_text(x: Surd, y: Surd) -> String {
    format!("({}, {})", x.written(), y.written())
}

fn surd_point(point: (Rational, Rational)) -> (Surd, Surd) {
    (Surd::of_rational(point.0), Surd::of_rational(point.1))
}

/// Exact candidate points on a conic: vertices, foci, co-vertices and
/// the axis endpoints, for the witness search.
fn geometry_points(poly: &ConicPoly) -> Vec<(Surd, Surd)> {
    let mut out = Vec::new();
    let Some(geom) = geometry(poly) else {
        return out;
    };
    match geom.kind {
        ConicKind::Parabola => {
            if let Some((h, k)) = geom.vertex {
                out.push(surd_point((h, k)));
                let focus = if geom.vertical_parabola {
                    (h, k.plus(geom.p).unwrap_or(k))
                } else {
                    (h.plus(geom.p).unwrap_or(h), k)
                };
                out.push(surd_point(focus));
                for step in [-2i128, -1, 1, 2] {
                    let step = Rational::from_int(step);
                    if geom.vertical_parabola {
                        if let Some(y) = parabola_other(poly, h.plus(step).unwrap_or(h), true) {
                            out.push((Surd::of_rational(h.plus(step).unwrap_or(h)), Surd::of_rational(y)));
                        }
                    } else if let Some(x) = parabola_other(poly, k.plus(step).unwrap_or(k), false) {
                        out.push((Surd::of_rational(x), Surd::of_rational(k.plus(step).unwrap_or(k))));
                    }
                }
            }
        }
        _ => {
            if let Some((h, k)) = geom.centre {
                out.push(surd_point((h, k)));
                let major = if geom.horizontal { geom.a_sq } else { geom.b_sq };
                let minor = if geom.horizontal { geom.b_sq } else { geom.a_sq };
                let major_len = Surd::sqrt(major);
                let minor_len = Surd::sqrt(minor);
                let focal_sq = match geom.kind {
                    ConicKind::Ellipse => major.minus(minor).unwrap_or(Rational::ZERO),
                    ConicKind::Hyperbola => major.plus(minor).unwrap_or(Rational::ZERO),
                    ConicKind::Parabola => Rational::ZERO,
                };
                let focal = Surd::sqrt(focal_sq);
                if let (Some(major_len), Some(minor_len), Some(focal)) =
                    (major_len, minor_len, focal)
                {
                    let hs = Surd::of_rational(h);
                    let ks = Surd::of_rational(k);
                    for (len, horiz) in [(major_len, geom.horizontal), (minor_len, !geom.horizontal)] {
                        for s in [Surd::ONE, Surd::ONE.neg().unwrap_or(Surd::ONE)] {
                            let off = len.mul(s).unwrap_or(Surd::ZERO);
                            out.push(if horiz {
                                (hs.add(off).unwrap_or(hs), ks)
                            } else {
                                (hs, ks.add(off).unwrap_or(ks))
                            });
                        }
                    }
                    for s in [Surd::ONE, Surd::ONE.neg().unwrap_or(Surd::ONE)] {
                        let off = focal.mul(s).unwrap_or(Surd::ZERO);
                        out.push(if geom.horizontal {
                            (hs.add(off).unwrap_or(hs), ks)
                        } else {
                            (hs, ks.add(off).unwrap_or(ks))
                        });
                    }
                }
            }
        }
    }
    out
}

/// The other coordinate of a parabola point at a given coordinate, when
/// it is rational.
fn parabola_other(poly: &ConicPoly, at: Rational, vertical: bool) -> Option<Rational> {
    if vertical {
        let a = poly.coeff(2, 0);
        let d = poly.coeff(1, 0);
        let e = poly.coeff(0, 1);
        let f = poly.coeff(0, 0);
        let numer = a
            .times(at.times(at)?)?
            .plus(d.times(at)?)?
            .plus(f)?;
        numer.negated()?.over(e)
    } else {
        let b = poly.coeff(0, 2);
        let e = poly.coeff(0, 1);
        let d = poly.coeff(1, 0);
        let f = poly.coeff(0, 0);
        let numer = b
            .times(at.times(at)?)?
            .plus(e.times(at)?)?
            .plus(f)?;
        numer.negated()?.over(d)
    }
}

/// The difference polynomial of any written two-variable equation the
/// bounded reader accepts, circles included. Lines the reader refuses
/// return `None`.
pub(super) fn equation_poly(text: &str) -> Option<ConicPoly> {
    let (left, right) = split_exact_equality(text)?;
    if contains_forbidden_form(text) {
        return None;
    }
    let left = parse_conic_expr(left).ok()?;
    let right = parse_conic_expr(right).ok()?;
    poly_of(&left).ok()?.sub(&poly_of(&right).ok()?).ok()
}

/// Builds a polynomial from `(x exponent, y exponent, coefficient)`
/// terms; `None` past the work bounds or on overflow.
pub(super) fn poly_from_terms(terms: &[(u32, u32, Rational)]) -> Option<ConicPoly> {
    let mut poly = ConicPoly::zero();
    for (xpow, ypow, value) in terms {
        poly.add_term((*xpow, *ypow), *value).ok()?;
    }
    Some(poly)
}

impl ConicPoly {
    /// Whether each letter appears in this polynomial.
    pub(super) fn variables(&self) -> (bool, bool) {
        (
            self.terms.keys().any(|(xpow, _)| *xpow > 0),
            self.terms.keys().any(|(_, ypow)| *ypow > 0),
        )
    }

    /// The highest total degree of any term.
    pub(super) fn max_degree(&self) -> u32 {
        self.terms
            .keys()
            .map(|(xpow, ypow)| xpow + ypow)
            .max()
            .unwrap_or(0)
    }

    /// The exact value at an algebraic point.
    pub(super) fn evaluate_algebraic(
        &self,
        x: Algebraic,
        y: Algebraic,
    ) -> Option<Algebraic> {
        let mut total = Algebraic::ZERO;
        for (exps, value) in &self.terms {
            let mut term = Algebraic::from_rat(*value);
            term = term.mul(x.pow(i32::try_from(exps.0).ok()?)?)?;
            term = term.mul(y.pow(i32::try_from(exps.1).ok()?)?)?;
            total = total.add(term)?;
        }
        Some(total)
    }
}

/// The difference polynomial of one written conic equation, when the line
/// is an ellipse, hyperbola or parabola claim and not a circle (circles
/// stay with `coord`). An `xy` term or a higher term is claimed and
/// refused, so the line stays grey.
pub(super) fn parse_conic_equation(
    text: &str,
) -> Option<Result<ConicPoly, StepError>> {
    let (left, right) = split_exact_equality(text)?;
    if contains_forbidden_form(text) {
        return None;
    }
    let left = parse_conic_expr(left).ok()?;
    let right = parse_conic_expr(right).ok()?;
    let poly = poly_of(&left).ok()?.sub(&poly_of(&right).ok()?).ok()?;
    let a = poly.coeff(2, 0);
    let b = poly.coeff(0, 2);
    let c = poly.coeff(1, 1);
    let has_higher = poly
        .terms
        .keys()
        .any(|(xpow, ypow)| xpow + ypow > 2);
    if a.is_zero() && b.is_zero() && c.is_zero() {
        return None;
    }
    // A one-variable line is not a conic claim, however many squares it
    // has: both letters must appear.
    let has_x = poly.terms.keys().any(|(xpow, _)| *xpow > 0);
    let has_y = poly.terms.keys().any(|(_, ypow)| *ypow > 0);
    if !has_x || !has_y {
        return None;
    }
    if !c.is_zero() || has_higher {
        return Some(Err(StepError::UnsupportedConic));
    }
    if a == b && !a.is_zero() {
        return None;
    }
    Some(Ok(poly))
}

fn contains_forbidden_form(text: &str) -> bool {
    let lower: String = text.chars().map(|c| c.to_ascii_lowercase()).collect();
    ["sqrt", "sin", "cos", "tan", "log", "ln", "exp", "√", "π", "pi", "theta", "θ", "∞"]
        .iter()
        .any(|word| lower.contains(word))
}

/// An exact surd-valued reader for claim values: rationals and one
/// radical, with `+`, `-`, `*`, `/` and parentheses.
#[derive(Clone, Copy)]
struct SurdReader<'a> {
    bytes: &'a [u8],
    at: usize,
    deep: usize,
}

pub(super) fn parse_surd_text(text: &str) -> Option<Surd> {
    parse_surd_value(text, false)
}

fn parse_surd_value(text: &str, factor_only: bool) -> Option<Surd> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.chars().count() > 512 {
        return None;
    }
    let mut reader = SurdReader {
        bytes: trimmed.as_bytes(),
        at: 0,
        deep: 0,
    };
    let value = if factor_only {
        reader.unary()?
    } else {
        reader.add()?
    };
    reader.space();
    if reader.at != reader.bytes.len() {
        return None;
    }
    Some(value)
}

impl<'a> SurdReader<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(|b| b.is_ascii_whitespace()) {
            self.at += 1;
        }
    }

    fn add(&mut self) -> Option<Surd> {
        let mut left = self.mul()?;
        loop {
            self.space();
            match self.peek() {
                Some(b'+') => {
                    self.at += 1;
                    left = left.add(self.mul()?)?;
                }
                Some(b'-') => {
                    self.at += 1;
                    left = left.sub(self.mul()?)?;
                }
                _ => return Some(left),
            }
        }
    }

    fn mul(&mut self) -> Option<Surd> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(b'*') | Some(b'\xc3') => {
                    // `*` or the first byte of a multiplication sign.
                    if self.peek() == Some(b'\xc3') {
                        self.at += 1;
                        if self.peek() != Some(b'\x97') && self.peek() != Some(b'\xb7') {
                            return None;
                        }
                    }
                    self.at += 1;
                    left = left.mul(self.unary()?)?;
                }
                Some(b'/') => {
                    self.at += 1;
                    left = left.div(self.unary()?)?;
                }
                _ if self.at_factor_start() => {
                    left = left.mul(self.unary()?)?;
                }
                _ => return Some(left),
            }
        }
    }

    fn at_factor_start(&self) -> bool {
        match self.peek() {
            // A digit after a value is a mixed number, not a product.
            Some(b'(') => true,
            Some(b's') => {
                self.bytes[self.at..].starts_with(b"sqrt")
                    || self.bytes[self.at..].starts_with(b"\xe2\x88\x9a")
            }
            Some(0xe2) => self.bytes[self.at..].starts_with(b"\xe2\x88\x9a"),
            _ => false,
        }
    }

    fn unary(&mut self) -> Option<Surd> {
        self.deep += 1;
        if self.deep > MAX_SURD_DEPTH {
            self.deep -= 1;
            return None;
        }
        self.space();
        let out = match self.peek() {
            Some(b'+') => {
                self.at += 1;
                self.unary()
            }
            Some(b'-') => {
                self.at += 1;
                self.unary()?.neg()
            }
            _ => self.primary(),
        };
        self.deep -= 1;
        out
    }

    fn primary(&mut self) -> Option<Surd> {
        self.space();
        if self.bytes[self.at..].starts_with(b"\xe2\x88\x9a") {
            self.at += 3;
            return self.radical();
        }
        if self.bytes[self.at..].starts_with(b"sqrt") {
            self.at += 4;
            return self.radical();
        }
        match self.peek()? {
            b'(' => {
                self.at += 1;
                let out = self.add()?;
                self.space();
                if self.peek() != Some(b')') {
                    return None;
                }
                self.at += 1;
                Some(out)
            }
            b if b.is_ascii_digit() || b == b'.' => self.number().map(Surd::of_rational),
            _ => None,
        }
    }

    fn radical(&mut self) -> Option<Surd> {
        let inside = self.primary()?;
        let radicand = inside.rational()?;
        Surd::sqrt(radicand)
    }

    fn number(&mut self) -> Option<Rational> {
        let (mut n, mut d) = (0i128, 1i128);
        let (mut digits, mut dot, mut places) = (0, false, 0);
        while let Some(b) = self.peek() {
            match b {
                b'0'..=b'9' => {
                    n = n
                        .checked_mul(10)?
                        .checked_add(i128::from(b - b'0'))?;
                    if dot {
                        d = d.checked_mul(10)?;
                        places += 1;
                    }
                    digits += 1;
                    self.at += 1;
                }
                b'.' if !dot => {
                    dot = true;
                    self.at += 1;
                }
                _ => break,
            }
        }
        if digits == 0 || (dot && places == 0) {
            return None;
        }
        Rational::new(n, d)
    }
}

/// Splits at top-level commas.
pub(super) fn split_top_commas(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut current = String::new();
    for c in text.chars() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                out.push(current.trim().to_string());
                current = String::new();
                continue;
            }
            _ => {}
        }
        current.push(c);
    }
    out.push(current.trim().to_string());
    out
}

/// Parses `(x, y)` coordinate pairs from a point list value.
fn parse_points(text: &str) -> Option<Vec<(Surd, Surd)>> {
    let mut out = Vec::new();
    let mut rest = text.trim();
    loop {
        if !rest.starts_with('(') {
            return None;
        }
        let mut depth = 0i32;
        let mut end = None;
        for (i, c) in rest.char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(i + c.len_utf8());
                        break;
                    }
                }
                _ => {}
            }
            if depth < 0 {
                return None;
            }
        }
        let end = end?;
        let inside = &rest[1..end - 1];
        let mut parts = split_top_commas(inside);
        if parts.len() != 2 {
            return None;
        }
        let y_text = parts.pop()?;
        let x_text = parts.pop()?;
        out.push((parse_surd_text(&x_text)?, parse_surd_text(&y_text)?));
        rest = rest[end..].trim();
        if rest.is_empty() {
            return Some(out);
        }
        let stripped = rest.strip_prefix("and ").or_else(|| rest.strip_prefix(','));
        rest = stripped?.trim();
        if out.len() > 8 {
            return None;
        }
    }
}

/// A claimed straight line `var = m * other + b` with exact surd parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct SurdLine {
    pub(super) is_y: bool,
    pub(super) slope: Surd,
    pub(super) intercept: Surd,
}

/// Parses `x = ...` or `y = ...` where the right side is affine in the
/// other variable with surd coefficients.
pub(super) fn parse_surd_line(text: &str) -> Option<SurdLine> {
    let (left, right) = split_exact_equality(text)?;
    let var = left.trim();
    let is_y = match var {
        "y" | "Y" => true,
        "x" | "X" => false,
        _ => return None,
    };
    let other = if is_y { 'x' } else { 'y' };
    let (slope, intercept) = parse_affine(right, other)?;
    SurdLine {
        is_y,
        slope,
        intercept,
    }
    .upright()
}

impl SurdLine {
    /// The one name of this line: `x = ...` only when it is vertical, so
    /// `x = 4/3 y` and `y = 3/4 x` compare equal.
    fn upright(self) -> Option<SurdLine> {
        if self.is_y || self.slope.is_zero() {
            return Some(self);
        }
        Some(SurdLine {
            is_y: true,
            slope: Surd::ONE.div(self.slope)?,
            intercept: self.intercept.neg()?.div(self.slope)?,
        })
    }
}

fn parse_affine(text: &str, var: char) -> Option<(Surd, Surd)> {
    let mut slope = Surd::ZERO;
    let mut intercept = Surd::ZERO;
    let mut rest = text.trim().to_string();
    let mut sign = Surd::ONE;
    loop {
        // One signed term: everything up to the next top-level + or -.
        let bytes: Vec<char> = rest.chars().collect();
        let mut depth = 0i32;
        let mut cut = bytes.len();
        for (i, c) in bytes.iter().enumerate() {
            match c {
                '(' | '[' => depth += 1,
                ')' | ']' => depth -= 1,
                '+' | '-' if depth == 0 && i > 0 => {
                    cut = i;
                    break;
                }
                _ => {}
            }
        }
        let term: String = bytes[..cut].iter().collect();
        let term = term.trim();
        if term.is_empty() {
            return None;
        }
        // Split an optional trailing `* var` or bare `var`.
        let (coeff, has_var) = if let Some(pos) = find_var(term, var) {
            let before: String = term[..pos].trim_end().to_string();
            let after: String = term[pos + var.len_utf8()..].trim().to_string();
            let base = if let Some(coeff) = before.strip_suffix('*') {
                // An explicit product must have a complete scalar operand.
                // Stripping every trailing '*' would silently accept *x and
                // 2**x, which are malformed even before a fraction suffix.
                parse_surd_text(coeff)?
            } else {
                match before.trim() {
                    "" | "+" => Surd::ONE,
                    "-" => Surd::ONE.neg()?,
                    coeff => parse_surd_text(coeff)?,
                }
            };
            let coefficient = if after.is_empty() {
                base
            } else {
                let divisor = after.strip_prefix('/')?;
                // A slash applies to one factor, not an ungrouped product
                // or quotient following it. Refuse those chains rather
                // than changing x/2/3 into x/(2/3).
                base.div(parse_surd_value(divisor, true)?)?
            };
            (coefficient, true)
        } else if term.contains(|c: char| c.is_ascii_alphabetic()) {
            return None;
        } else {
            (parse_surd_text(term)?, false)
        };
        let scaled = coeff.mul(sign)?;
        if has_var {
            slope = slope.add(scaled)?;
        } else {
            intercept = intercept.add(scaled)?;
        }
        let remaining: String = bytes[cut..].iter().collect();
        rest = remaining.trim().to_string();
        if rest.is_empty() {
            return Some((slope, intercept));
        }
        let next = rest.strip_prefix('+').map(|s| (Surd::ONE, s)).or_else(|| {
            rest.strip_prefix('-')
                .and_then(|s| Surd::ONE.neg().map(|neg| (neg, s)))
        })?;
        sign = next.0;
        rest = next.1.trim().to_string();
        if rest.is_empty() {
            return None;
        }
    }
}

fn find_var(text: &str, var: char) -> Option<usize> {
    text.char_indices()
        .find(|(_, c)| *c == var)
        .map(|(i, _)| i)
}

const PROPERTY_WORDS: &[&str] = &[
    "centre",
    "center",
    "vertices",
    "vertex",
    "foci",
    "focus",
    "major axis length",
    "minor axis length",
    "transverse axis length",
    "conjugate axis length",
    "eccentricity",
    "directrices",
    "directrix",
    "asymptotes",
    "asymptote",
];

/// Splits a property claim into its keyword and its written value.
fn split_property(text: &str) -> Option<(&'static str, String)> {
    let lower: String = text
        .trim()
        .chars()
        .map(|c| c.to_ascii_lowercase())
        .collect();
    for word in PROPERTY_WORDS {
        if let Some(rest) = lower.strip_prefix(word) {
            let rest = rest.trim_start();
            if let Some(value) = rest.strip_prefix(':') {
                return Some((word, value.trim().to_string()));
            }
            if let Some(value) = rest.strip_prefix('=') {
                return Some((word, value.trim().to_string()));
            }
        }
    }
    None
}

/// Whether the line is a conic property claim. Every value that can be
/// judged holds a number, so `focus: finish the essay` is only words.
pub fn is_property_claim(text: &str) -> bool {
    split_property(text).is_some_and(|(word, value)| {
        value.contains(|c: char| c.is_ascii_digit())
            || (matches!(word, "asymptote" | "asymptotes" | "directrix" | "directrices")
                && value.split(',').any(names_a_curve))
    })
}

/// Whether either line belongs to this lane: a non-circle conic
/// equation, or a conic property claim.
pub(super) fn is_claim(input: &str) -> bool {
    is_property_claim(input) || parse_conic_equation(input).is_some()
}

fn surd_points_text(points: &[(Surd, Surd)]) -> String {
    points
        .iter()
        .map(|(x, y)| point_text(*x, *y))
        .collect::<Vec<_>>()
        .join(" and ")
}

fn same_point_set(a: &[(Surd, Surd)], b: &[(Surd, Surd)]) -> bool {
    a.len() == b.len() && a.iter().all(|p| b.contains(p)) && b.iter().all(|p| a.contains(p))
}

fn foci_of(geom: &Geometry) -> Option<Vec<(Surd, Surd)>> {
    match geom.kind {
        ConicKind::Parabola => {
            let (h, k) = geom.vertex?;
            let focus = if geom.vertical_parabola {
                (h, k.plus(geom.p)?)
            } else {
                (h.plus(geom.p)?, k)
            };
            Some(vec![surd_point(focus)])
        }
        _ => {
            let (h, k) = geom.centre?;
            let focal_sq = match geom.kind {
                ConicKind::Ellipse => geom.a_sq.minus(geom.b_sq)?,
                ConicKind::Hyperbola => geom.a_sq.plus(geom.b_sq)?,
                ConicKind::Parabola => Rational::ZERO,
            };
            let focal = Surd::sqrt(focal_sq)?;
            let hs = Surd::of_rational(h);
            let ks = Surd::of_rational(k);
            let mk = |off: Surd| -> Option<(Surd, Surd)> {
                if geom.horizontal {
                    Some((hs.add(off)?, ks))
                } else {
                    Some((hs, ks.add(off)?))
                }
            };
            Some(vec![mk(focal)?, mk(focal.neg()?)?])
        }
    }
}

fn vertices_of(geom: &Geometry) -> Option<Vec<(Surd, Surd)>> {
    match geom.kind {
        ConicKind::Parabola => geom.vertex.map(|v| vec![surd_point(v)]),
        _ => {
            let (h, k) = geom.centre?;
            let len = Surd::sqrt(geom.a_sq)?;
            let hs = Surd::of_rational(h);
            let ks = Surd::of_rational(k);
            let mk = |off: Surd| -> Option<(Surd, Surd)> {
                if geom.horizontal {
                    Some((hs.add(off)?, ks))
                } else {
                    Some((hs, ks.add(off)?))
                }
            };
            Some(vec![mk(len)?, mk(len.neg()?)?])
        }
    }
}

fn axis_length(geom: &Geometry, major: bool) -> Option<Surd> {
    match geom.kind {
        ConicKind::Parabola => None,
        _ => Surd::sqrt(if major { geom.a_sq } else { geom.b_sq })
            .and_then(|v| v.mul(Surd::of_rational(Rational::from_int(2)))),
    }
}

fn eccentricity_of(geom: &Geometry) -> Option<Surd> {
    match geom.kind {
        ConicKind::Parabola => Some(Surd::ONE),
        ConicKind::Ellipse => {
            let ratio = geom.b_sq.over(geom.a_sq)?;
            Surd::sqrt(Rational::ONE.minus(ratio)?)
        }
        ConicKind::Hyperbola => {
            let ratio = geom
                .a_sq
                .plus(geom.b_sq)?
                .over(geom.a_sq)?;
            Surd::sqrt(ratio)
        }
    }
}

/// Directrix lines of a central conic: `x = ...` or `y = ...` with a
/// zero slope. Empty for a parabola handled by [`directrix_of`].
fn directrices_of(geom: &Geometry) -> Option<Vec<SurdLine>> {
    match geom.kind {
        ConicKind::Parabola => directrix_of(geom).map(|line| vec![line]),
        _ => {
            let (h, k) = geom.centre?;
            // Offset from the centre is a^2 / c along the major axis;
            // a^2/c = sqrt(a^4 / c^2) with a rational radicand.
            let a_sq = geom.a_sq;
            let c_sq = match geom.kind {
                ConicKind::Ellipse => a_sq.minus(geom.b_sq)?,
                ConicKind::Hyperbola => a_sq.plus(geom.b_sq)?,
                ConicKind::Parabola => return None,
            };
            if c_sq.is_zero() {
                return None;
            }
            let offset = Surd::sqrt(a_sq.times(a_sq)?.over(c_sq)?)?;
            let hs = Surd::of_rational(h);
            let ks = Surd::of_rational(k);
            let mk = |off: Surd| -> Option<SurdLine> {
                if geom.horizontal {
                    Some(SurdLine {
                        is_y: false,
                        slope: Surd::ZERO,
                        intercept: hs.add(off)?,
                    })
                } else {
                    Some(SurdLine {
                        is_y: true,
                        slope: Surd::ZERO,
                        intercept: ks.add(off)?,
                    })
                }
            };
            Some(vec![mk(offset)?, mk(offset.neg()?)?])
        }
    }
}

fn directrix_of(geom: &Geometry) -> Option<SurdLine> {
    if geom.kind != ConicKind::Parabola {
        return None;
    }
    let (h, k) = geom.vertex?;
    if geom.vertical_parabola {
        Some(SurdLine {
            is_y: true,
            slope: Surd::ZERO,
            intercept: Surd::of_rational(k.minus(geom.p)?),
        })
    } else {
        Some(SurdLine {
            is_y: false,
            slope: Surd::ZERO,
            intercept: Surd::of_rational(h.minus(geom.p)?),
        })
    }
}

fn asymptotes_of(geom: &Geometry) -> Option<Vec<SurdLine>> {
    if geom.kind != ConicKind::Hyperbola {
        return None;
    }
    let (h, k) = geom.centre?;
    let slope_mag = Surd::sqrt(geom.b_sq.over(geom.a_sq)?)?;
    let hs = Surd::of_rational(h);
    let ks = Surd::of_rational(k);
    let mk = |m: Surd| -> Option<SurdLine> {
        if geom.horizontal {
            Some(SurdLine {
                is_y: true,
                slope: m,
                intercept: ks.sub(m.mul(hs)?)?,
            })
        } else {
            SurdLine {
                is_y: false,
                slope: m,
                intercept: hs.sub(m.mul(ks)?)?,
            }
            .upright()
        }
    };
    Some(vec![mk(slope_mag)?, mk(slope_mag.neg()?)?])
}

fn line_text(line: SurdLine) -> String {
    let var = if line.is_y { "y" } else { "x" };
    let other = if line.is_y { 'x' } else { 'y' };
    if line.slope.is_zero() {
        format!("{var} = {}", line.intercept.written())
    } else {
        format!(
            "{var} = {} {other} + {}",
            line.slope.written(),
            line.intercept.written()
        )
    }
}

fn lines_text(lines: &[SurdLine]) -> String {
    lines
        .iter()
        .map(|line| line_text(*line))
        .collect::<Vec<_>>()
        .join(" and ")
}

fn same_line_set(a: &[SurdLine], b: &[SurdLine]) -> bool {
    a.len() == b.len() && a.iter().all(|line| b.contains(line)) && b.iter().all(|line| a.contains(line))
}

fn property_actual(
    poly: &ConicPoly,
    word: &str,
) -> Result<PropertyActual, StepError> {
    let geom = geometry(poly).ok_or(StepError::UnsupportedConic)?;
    match word {
        "centre" | "center" => geom
            .centre
            .map(|c| PropertyActual::Points(vec![surd_point(c)]))
            .ok_or(StepError::UnsupportedConic),
        "vertex" => vertices_of(&geom)
            .map(PropertyActual::Points)
            .ok_or(StepError::UnsupportedConic),
        "vertices" => vertices_of(&geom)
            .map(PropertyActual::Points)
            .ok_or(StepError::UnsupportedConic),
        "focus" => foci_of(&geom)
            .map(PropertyActual::Points)
            .ok_or(StepError::UnsupportedConic),
        "foci" => foci_of(&geom)
            .map(PropertyActual::Points)
            .ok_or(StepError::UnsupportedConic),
        "major axis length" | "transverse axis length" => {
            if word == "transverse axis length" && geom.kind != ConicKind::Hyperbola {
                return Err(StepError::UnsupportedConic);
            }
            axis_length(&geom, true)
                .map(PropertyActual::Scalar)
                .ok_or(StepError::UnsupportedConic)
        }
        "minor axis length" | "conjugate axis length" => {
            if word == "conjugate axis length" && geom.kind != ConicKind::Hyperbola {
                return Err(StepError::UnsupportedConic);
            }
            axis_length(&geom, false)
                .map(PropertyActual::Scalar)
                .ok_or(StepError::UnsupportedConic)
        }
        "eccentricity" => eccentricity_of(&geom)
            .map(PropertyActual::Scalar)
            .ok_or(StepError::UnsupportedConic),
        "directrix" => directrices_of(&geom)
            .map(PropertyActual::Lines)
            .ok_or(StepError::UnsupportedConic),
        "directrices" => directrices_of(&geom)
            .map(PropertyActual::Lines)
            .ok_or(StepError::UnsupportedConic),
        "asymptote" | "asymptotes" => match asymptotes_of(&geom) {
            Some(lines) => Ok(PropertyActual::Lines(lines)),
            // A hyperbola always has them; these are only past exact reach.
            None if geom.kind == ConicKind::Hyperbola => Err(StepError::UnsupportedConic),
            None => Ok(PropertyActual::None),
        },
        _ => Err(StepError::UnsupportedConic),
    }
}

enum PropertyActual {
    Points(Vec<(Surd, Surd)>),
    Scalar(Surd),
    Lines(Vec<SurdLine>),
    None,
}

fn wrong_precalc(evidence: PrecalcEvidence) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::Precalc(evidence),
    }
}

/// Whether the points are all four ends of an ellipse's two axes.
fn four_ends(poly: &ConicPoly, claimed: &[(Surd, Surd)], vertices: &[(Surd, Surd)]) -> bool {
    let ellipse = geometry(poly).is_some_and(|g| g.kind == ConicKind::Ellipse);
    let on = |p: &(Surd, Surd)| poly.evaluate(p.0, p.1).is_some_and(|v| v.is_zero());
    let level = |p: &(Surd, Surd)| vertices.iter().any(|v| p.0 == v.0 || p.1 == v.1);
    let centre = |p: &(Surd, Surd)| {
        property_actual(poly, "centre").is_ok_and(|c| matches!(c, PropertyActual::Points(c) if c.iter().any(|c| p.0 == c.0 || p.1 == c.1)))
    };
    ellipse
        && claimed.len() == 4
        && vertices.iter().all(|v| claimed.contains(v))
        && claimed.iter().all(|p| on(p) && (level(p) || centre(p)))
}

fn check_property(
    poly: &ConicPoly,
    word: &str,
    value: &str,
) -> Result<MethodCheck, StepError> {
    let actual = property_actual(poly, word)?;
    let wrong = |actual_text: String, claimed_text: String| -> MethodCheck {
        wrong_precalc(PrecalcEvidence::ConicValue {
            kind: word.to_string(),
            actual: actual_text,
            claimed: claimed_text,
        })
    };
    match (word, &actual) {
        ("centre" | "center", PropertyActual::Points(points)) => {
            let claimed = parse_points(value).ok_or(StepError::UnsupportedConic)?;
            if claimed.len() == 1 && claimed[0] == points[0] {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(surd_points_text(points), surd_points_text(&claimed)))
            }
        }
        ("vertex" | "focus", PropertyActual::Points(points)) => {
            let claimed = parse_points(value).ok_or(StepError::UnsupportedConic)?;
            if claimed.len() == 1 && points.contains(&claimed[0]) {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(surd_points_text(points), surd_points_text(&claimed)))
            }
        }
        ("vertices" | "foci", PropertyActual::Points(points)) => {
            let claimed = parse_points(value).ok_or(StepError::UnsupportedConic)?;
            if same_point_set(&claimed, points) {
                Ok(MethodCheck::Right)
            } else if word == "vertices" && four_ends(poly, &claimed, points) {
                // Some books call all four ends of an ellipse its vertices.
                Err(StepError::UnsupportedConic)
            } else {
                Ok(wrong(surd_points_text(points), surd_points_text(&claimed)))
            }
        }
        ("asymptote" | "directrix", PropertyActual::Lines(lines)) => {
            let claimed = parse_surd_line(value).ok_or(StepError::UnsupportedConic)?;
            if lines.contains(&claimed) {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(lines_text(lines), line_text(claimed)))
            }
        }
        ("asymptotes" | "directrices", PropertyActual::Lines(lines)) => {
            let claimed = split_line_list(value)
                .map(|parts| {
                    parts
                        .iter()
                        .map(|part| parse_surd_line(part))
                        .collect::<Option<Vec<_>>>()
                })
                .ok_or(StepError::UnsupportedConic)?
                .ok_or(StepError::UnsupportedConic)?;
            if same_line_set(&claimed, lines) {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(lines_text(lines), lines_text(&claimed)))
            }
        }
        ("asymptote" | "asymptotes", PropertyActual::None) => {
            let claimed_text = value.to_string();
            Ok(wrong("none".to_string(), claimed_text))
        }
        (_, PropertyActual::Scalar(expected)) => {
            let claimed = parse_surd_text(value).ok_or(StepError::UnsupportedConic)?;
            if claimed == *expected {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(expected.written(), claimed.written()))
            }
        }
        _ => Err(StepError::UnsupportedConic),
    }
}

fn split_line_list(text: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut rest = text.trim();
    loop {
        // One `var = ...` line ends at the next top-level comma or ` and `.
        let mut depth = 0i32;
        let mut cut = rest.len();
        let mut advance = 0usize;
        let chars: Vec<(usize, char)> = rest.char_indices().collect();
        for (idx, (byte_at, c)) in chars.iter().enumerate() {
            match c {
                '(' | '[' => depth += 1,
                ')' | ']' => depth -= 1,
                ',' if depth == 0 => {
                    cut = *byte_at;
                    advance = c.len_utf8();
                    break;
                }
                _ => {
                    if depth == 0
                        && rest[*byte_at..].starts_with(" and ")
                        && idx > 0
                    {
                        cut = *byte_at;
                        advance = 5;
                        break;
                    }
                }
            }
        }
        out.push(rest[..cut].trim().to_string());
        if cut >= rest.len() {
            break;
        }
        rest = rest[cut + advance..].trim();
        if rest.is_empty() || out.len() > 4 {
            return None;
        }
    }
    Some(out)
}

/// Whether two written values for one property word are the same exact
/// value. `None` means a value did not parse.
fn property_values_equal(word: &str, a: &str, b: &str) -> Option<bool> {
    match word {
        "centre" | "center" | "vertex" | "focus" | "vertices" | "foci" => {
            let pa = parse_points(a)?;
            let pb = parse_points(b)?;
            Some(if matches!(word, "vertices" | "foci") {
                same_point_set(&pa, &pb)
            } else {
                pa == pb
            })
        }
        "eccentricity" | "major axis length" | "minor axis length"
        | "transverse axis length" | "conjugate axis length" => {
            Some(parse_surd_text(a)? == parse_surd_text(b)?)
        }
        "asymptote" | "directrix" => {
            Some(parse_surd_line(a)? == parse_surd_line(b)?)
        }
        "asymptotes" | "directrices" => {
            let parse_list = |text: &str| -> Option<Vec<SurdLine>> {
                split_line_list(text).and_then(|parts| {
                    parts
                        .iter()
                        .map(|part| parse_surd_line(part))
                        .collect()
                })
            };
            let la = parse_list(a)?;
            let lb = parse_list(b)?;
            Some(same_line_set(&la, &lb))
        }
        _ => None,
    }
}

/// Whether a line defines a curve, as `y = ...` or `x = ...`.
fn names_a_curve(text: &str) -> bool {
    split_exact_equality(text)
        .is_some_and(|(l, r)| [l, r].iter().any(|side| matches!(side.trim(), "x" | "X" | "y" | "Y")))
}

/// Whether two conics have the same squared terms up to scale.
fn same_squares(a: &ConicPoly, b: &ConicPoly) -> bool {
    let cross = |p: &ConicPoly, q: &ConicPoly| p.coeff(2, 0).times(q.coeff(0, 2));
    matches!((cross(a, b), cross(b, a)), (Some(l), Some(r)) if l == r)
}

/// Whether the line is an equation of an ellipse, hyperbola or parabola.
pub fn is_conic_equation(text: &str) -> bool {
    matches!(parse_conic_equation(text), Some(Ok(_)))
}

/// Whether the line is a circle equation, whose facts this lane leaves grey.
pub fn is_circle_equation(text: &str) -> bool {
    parse_circle_poly(text).is_some()
}

/// Judges a property claim against the conic equation it describes.
pub fn conic_property(equation: &str, claim: &str) -> Result<MethodCheck, StepError> {
    match (parse_conic_equation(equation), split_property(claim)) {
        (Some(Ok(poly)), Some((word, value))) => check_property(&poly, word, &value),
        _ => Err(StepError::UnsupportedConic),
    }
}

/// Checks one conic step: an equation against the conic above it, or a
/// property claim about that conic.
pub(super) fn step_pair(
    previous: &str,
    current: &str,
) -> Result<MethodCheck, StepError> {
    if let Some((word, value)) = split_property(current) {
        let poly = match parse_conic_equation(previous) {
            Some(Ok(poly)) => poly,
            Some(Err(error)) => return Err(error),
            None => {
                // The line above may itself be the same property claim,
                // already proven: a derivation then compares the two
                // values directly. centre and center are one word.
                let same_word = |a: &str, b: &str| {
                    a == b
                        || (matches!(a, "centre" | "center")
                            && matches!(b, "centre" | "center"))
                };
                if let Some((prev_word, prev_value)) = split_property(previous) {
                    if same_word(prev_word, word) {
                        return match property_values_equal(word, &prev_value, &value) {
                            Some(true) => Ok(MethodCheck::Right),
                            // A conic can have two of these: this may be
                            // the other one.
                            Some(false) if matches!(word, "vertex" | "focus" | "asymptote" | "directrix") => {
                                Err(StepError::UnsupportedConic)
                            }
                            Some(false) => Ok(wrong_precalc(PrecalcEvidence::ConicValue {
                                kind: word.to_string(),
                                actual: prev_value,
                                claimed: value,
                            })),
                            None => Err(StepError::UnsupportedConic),
                        };
                    }
                }
                return match parse_circle_poly(previous) {
                    Some(_) => Err(StepError::UnsupportedConic),
                    None => Err(StepError::MixedForms),
                };
            }
        };
        return check_property(&poly, word, &value);
    }
    let current_poly = match parse_conic_equation(current) {
        Some(Ok(poly)) => poly,
        Some(Err(error)) => return Err(error),
        None => return Err(StepError::MixedForms),
    };
    let previous_poly = match parse_conic_equation(previous) {
        Some(Ok(poly)) => poly,
        Some(Err(error)) => return Err(error),
        None => return Err(StepError::MixedForms),
    };
    if polys_proportional(&previous_poly, &current_poly) {
        return Ok(MethodCheck::Right);
    }
    // A different conic under the first may be a wrong rewrite, the second
    // equation of a system or the next graph in a list. Only an equation
    // that kept its squares reads as a rewrite.
    if !same_squares(&previous_poly, &current_poly) {
        return Err(StepError::UnsupportedConic);
    }
    // `y = ...` under `y = ...` is usually the next graph. It is a rewrite
    // when one of them is the other's completed square or factored form,
    // with only the constant gone wrong.
    if names_a_curve(previous) || names_a_curve(current) {
        let same = |x, y| previous_poly.coeff(x, y) == current_poly.coeff(x, y);
        let reworked = previous.contains('(') != current.contains('(');
        if !(reworked && same(2, 0) && same(0, 2) && same(1, 0) && same(0, 1)) {
            return Err(StepError::UnsupportedConic);
        }
    }
    // Find an exact point on exactly one conic.
    let mut candidates = geometry_points(&previous_poly);
    candidates.extend(geometry_points(&current_poly));
    for xi in -8i128..=8 {
        for yi in -8i128..=8 {
            candidates.push((
                Surd::of_rational(Rational::from_int(xi)),
                Surd::of_rational(Rational::from_int(yi)),
            ));
        }
    }
    for (x, y) in candidates {
        let (Some(pv), Some(cv)) = (
            previous_poly.evaluate(x, y),
            current_poly.evaluate(x, y),
        ) else {
            continue;
        };
        if (pv.is_zero() && !cv.is_zero()) || (cv.is_zero() && !pv.is_zero()) {
            return Ok(wrong_precalc(PrecalcEvidence::ConicPoint {
                at: point_text(x, y),
                premise: pv.written(),
                claimed: cv.written(),
            }));
        }
    }
    Err(StepError::UnsupportedConic)
}

/// Whether the text is a circle equation this lane must leave to
/// `coord` (used only to keep a property claim about a circle grey).
fn parse_circle_poly(text: &str) -> Option<ConicPoly> {
    let (left, right) = split_exact_equality(text)?;
    let left = parse_conic_expr(left).ok()?;
    let right = parse_conic_expr(right).ok()?;
    let poly = poly_of(&left).ok()?.sub(&poly_of(&right).ok()?).ok()?;
    let a = poly.coeff(2, 0);
    let b = poly.coeff(0, 2);
    if !a.is_zero() && a == b && poly.coeff(1, 1).is_zero() {
        Some(poly)
    } else {
        None
    }
}
