//! Exact polar and parametric claims at special angles.
//!
//! Point conversions name the point either way: `(r, theta) = (2,
//! pi/3)` against `(x, y) = (1, sqrt(3))`. The reverse accepts every
//! equivalent polar name of the same point, negative radius and whole
//! turns included, because the check is the two exact equations
//! `x = r cos(theta)` and `y = r sin(theta)`.
//!
//! Equation conversions cover the bounded polar families `r = k`,
//! `r = a cos(theta) + b sin(theta)`, `theta = c`, `r cos(theta) = k`
//! and `r sin(theta) = k` against the matching rectangular line or
//! circle. A wrong step is red only at an exact algebraic point on
//! exactly one curve.
//!
//! Parametric elimination reads `x = ... and y = ...` in one parameter
//! `t`: a linear `x` (or `y`) substituted into a quadratic other side,
//! an even quadratic `x` with an even quartic `y`, and the sine/cosine
//! ellipse. Eliminations that widen or narrow the curve stay grey
//! unless the claimed restriction matches the image exactly. No polar
//! area and no parametric calculus live here.

use super::conics::{equation_poly, poly_from_terms, polys_proportional};
use super::*;

/// An exact angle as a rational number of turns.
pub(super) fn parse_turns(text: &str) -> Option<Rational> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.chars().count() > 128 {
        return None;
    }
    let lower: String = trimmed.chars().map(|c| c.to_ascii_lowercase()).collect();
    for suffix in ["degrees", "degree", "deg", "°"] {
        if let Some(head) = lower.strip_suffix(suffix) {
            let degrees = parse_rational_text(head.trim())?;
            return degrees.over(Rational::from_int(360));
        }
    }
    if !lower.contains("pi") {
        // Bare radians are a rational number of turns only at zero.
        let value = parse_rational_text(trimmed)?;
        return value.is_zero().then_some(Rational::ZERO);
    }
    // Optional whole turns: `pi/3 + 2pi`, `2pi - pi/6`.
    let mut total = Rational::ZERO;
    let mut rest = lower.as_str();
    loop {
        let (sign, tail) = if let Some(s) = rest.strip_prefix('-') {
            (Rational::from_int(-1), s.trim_start())
        } else if let Some(s) = rest.strip_prefix('+') {
            (Rational::ONE, s.trim_start())
        } else {
            (Rational::ONE, rest)
        };
        let (term, remaining) = split_turn_term(tail)?;
        let value = term.over(Rational::from_int(2))?;
        total = total.plus(sign.times(value)?)?;
        let remaining = remaining.trim();
        if remaining.is_empty() {
            return Some(total);
        }
        // Another term needs its sign.
        if !remaining.starts_with(['+', '-']) {
            return None;
        }
        rest = remaining;
    }
}

/// One `coef*pi[/den]` or bare rational term of an angle, with the rest
/// of the text after it.
fn split_turn_term(text: &str) -> Option<(Rational, &str)> {
    // A bare rational number (radians) is accepted only with no pi in
    // the whole angle; the caller multiplies by a half turn, so refuse
    // it here by returning a half-turn count of zero only for pi terms.
    let pi_at = text.find("pi")?;
    let before = text[..pi_at].trim().trim_end_matches('*').trim();
    let coef = if before.is_empty() {
        Rational::ONE
    } else {
        parse_rational_text(before)?
    };
    let after = &text[pi_at + 2..];
    let after = after.trim_start();
    if let Some(den_text) = after.strip_prefix('/') {
        let den_end = den_text
            .find(|c: char| !(c.is_ascii_digit() || c == '.'))
            .unwrap_or(den_text.len());
        let den = parse_rational_text(den_text[..den_end].trim())?;
        if den.is_zero() {
            return None;
        }
        Some((coef.over(den)?, &den_text[den_end..]))
    } else {
        Some((coef, after))
    }
}

/// A bounded rational from decimal or fraction text.
fn parse_rational_text(text: &str) -> Option<Rational> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.chars().count() > 128 {
        return None;
    }
    if let Some((num, den)) = trimmed.split_once('/') {
        let n = parse_decimal(num.trim())?;
        let d = parse_decimal(den.trim())?;
        if d.is_zero() {
            return None;
        }
        return n.over(d);
    }
    parse_decimal(trimmed)
}

fn parse_decimal(text: &str) -> Option<Rational> {
    let (sign, body) = if let Some(s) = text.strip_prefix('-') {
        (-1i128, s)
    } else if let Some(s) = text.strip_prefix('+') {
        (1i128, s)
    } else {
        (1i128, text)
    };
    let (mut n, mut d) = (0i128, 1i128);
    let (mut digits, mut dot, mut places) = (0, false, 0);
    for c in body.chars() {
        match c {
            '0'..='9' => {
                n = n.checked_mul(10)?.checked_add(i128::from(c as u32 - '0' as u32))?;
                if dot {
                    d = d.checked_mul(10)?;
                    places += 1;
                }
                digits += 1;
            }
            '.' if !dot => dot = true,
            _ => return None,
        }
    }
    if digits == 0 || (dot && places == 0) {
        return None;
    }
    Rational::new(sign.checked_mul(n)?, d)
}

/// An exact algebraic-valued reader for claim coordinates: rationals
/// and square roots of rationals in the signed basis, with `+`, `-`,
/// `*`, `/` and parentheses.
pub(super) fn parse_algebraic_text(text: &str) -> Option<Algebraic> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.chars().count() > 512 {
        return None;
    }
    let mut reader = AlgReader {
        bytes: trimmed.as_bytes(),
        at: 0,
        deep: 0,
    };
    let value = reader.add()?;
    reader.space();
    if reader.at != reader.bytes.len() {
        return None;
    }
    Some(value)
}

struct AlgReader<'a> {
    bytes: &'a [u8],
    at: usize,
    deep: usize,
}

impl<'a> AlgReader<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(|b| b.is_ascii_whitespace()) {
            self.at += 1;
        }
    }

    fn add(&mut self) -> Option<Algebraic> {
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

    fn mul(&mut self) -> Option<Algebraic> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some(b'*') => {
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
            Some(b's') => self.bytes[self.at..].starts_with(b"sqrt"),
            Some(0xe2) => self.bytes[self.at..].starts_with(b"\xe2\x88\x9a"),
            _ => false,
        }
    }

    fn unary(&mut self) -> Option<Algebraic> {
        self.deep += 1;
        if self.deep > 48 {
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

    fn primary(&mut self) -> Option<Algebraic> {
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
            b if b.is_ascii_digit() || b == b'.' => {
                let end = self
                    .bytes
                    .iter()
                    .skip(self.at)
                    .position(|c| !(c.is_ascii_digit() || *c == b'.'))
                    .map(|p| self.at + p)
                    .unwrap_or(self.bytes.len());
                let text = std::str::from_utf8(&self.bytes[self.at..end]).ok()?;
                self.at = end;
                parse_decimal(text).map(Algebraic::from_rat)
            }
            _ => None,
        }
    }

    fn radical(&mut self) -> Option<Algebraic> {
        let inside = self.primary()?;
        Algebraic::sqrt_rational(inside.rational()?)
    }
}

fn algebraic_text(value: Algebraic) -> String {
    value.display()
}

fn point_alg_text(x: Algebraic, y: Algebraic) -> String {
    format!("({}, {})", algebraic_text(x), algebraic_text(y))
}


/// Sine and cosine at a rational number of true turns. The shared
/// helper counts half-turns, so double first.
pub(super) fn sin_cos(turns: Rational) -> Option<(Algebraic, Algebraic)> {
    special_sin_cos(turns.times(Rational::from_int(2))?)
}

fn wrong_precalc(evidence: PrecalcEvidence) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::Precalc(evidence),
    }
}

/// One labelled point: `(r, theta) = (R, T)` or `(x, y) = (X, Y)`.
enum LabelledPoint {
    Polar { r: Algebraic, turns: Rational },
    Rect { x: Algebraic, y: Algebraic },
}

fn label_of(text: &str) -> Option<&'static str> {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let lower: String = compact.chars().map(|c| c.to_ascii_lowercase()).collect();
    if lower.starts_with("(r,theta)") || lower.starts_with("(r,θ)") {
        Some("polar")
    } else if lower.starts_with("(x,y)") {
        Some("rect")
    } else {
        None
    }
}

fn parse_labelled_point(text: &str) -> Option<LabelledPoint> {
    let kind = label_of(text)?;
    let (left, right) = split_exact_equality(text)?;
    let _ = left;
    let right = right.trim();
    if !right.starts_with('(') || !right.ends_with(')') {
        return None;
    }
    let mut parts = super::conics::split_top_commas(&right[1..right.len() - 1]);
    if parts.len() != 2 {
        return None;
    }
    let second = parts.pop()?;
    let first = parts.pop()?;
    match kind {
        "polar" => Some(LabelledPoint::Polar {
            r: parse_algebraic_text(&first)?,
            turns: parse_turns(&second)?,
        }),
        _ => Some(LabelledPoint::Rect {
            x: parse_algebraic_text(&first)?,
            y: parse_algebraic_text(&second)?,
        }),
    }
}

/// Whether the line is a labelled polar point.
pub(super) fn is_polar_point(text: &str) -> bool {
    label_of(text) == Some("polar") && parse_labelled_point(text).is_some()
}

/// Whether a line is a labelled rectangular point in a point conversion
/// (its partner decides the lane).
fn is_rect_point(text: &str) -> bool {
    label_of(text) == Some("rect") && parse_labelled_point(text).is_some()
}

fn rect_of(point: &LabelledPoint) -> Option<(Algebraic, Algebraic)> {
    match point {
        LabelledPoint::Rect { x, y } => Some((*x, *y)),
        LabelledPoint::Polar { r, turns } => {
            if r.is_zero() {
                return Some((Algebraic::ZERO, Algebraic::ZERO));
            }
            let (sin, cos) = sin_cos(*turns)?;
            Some((r.mul(cos)?, r.mul(sin)?))
        }
    }
}

fn check_point_pair(
    previous: &LabelledPoint,
    current: &LabelledPoint,
) -> Result<MethodCheck, StepError> {
    let prev_rect = rect_of(previous).ok_or(StepError::UnsupportedPolar)?;
    let cur_rect = rect_of(current).ok_or(StepError::UnsupportedPolar)?;
    if prev_rect == cur_rect {
        return Ok(MethodCheck::Right);
    }
    // The second line names a different point. When it is a rectangular
    // name, the exact actual rectangular point is the witness; when it
    // is a polar name, name the point it actually denotes.
    let (point, other) = match current {
        LabelledPoint::Rect { .. } => (
            point_alg_text(cur_rect.0, cur_rect.1),
            point_alg_text(prev_rect.0, prev_rect.1),
        ),
        LabelledPoint::Polar { .. } => (
            point_alg_text(cur_rect.0, cur_rect.1),
            point_alg_text(prev_rect.0, prev_rect.1),
        ),
    };
    Ok(wrong_precalc(PrecalcEvidence::PolarValue {
        actual: other,
        claimed: point,
    }))
}

/// The bounded polar equation families.
#[derive(Clone, Debug, PartialEq)]
enum PolarCurve {
    /// `r = k`: the circle of radius `|k|` about the origin.
    OriginCircle { k: Algebraic },
    /// `r = a cos(theta) + b sin(theta)`: the circle with diameter from
    /// the origin to `(a, b)`.
    DiagCircle { a: Algebraic, b: Algebraic },
    /// `theta = c`: the line through the origin in direction `c`.
    ThroughOrigin { turns: Rational },
    /// `r cos(theta) = k`: the vertical line `x = k`.
    Vertical { k: Algebraic },
    /// `r sin(theta) = k`: the horizontal line `y = k`.
    Horizontal { k: Algebraic },
}

fn theta_token(text: &str) -> bool {
    let lower: String = text.chars().map(|c| c.to_ascii_lowercase()).collect();
    lower.contains("theta") || lower.contains('θ')
}

/// Parses one side of a polar equation as `coef`, `coef*cos(theta)`,
/// `coef*sin(theta)` or a sum of such terms. `None` outside the slice.
fn parse_polar_expr(text: &str) -> Option<(Algebraic, Algebraic, Algebraic)> {
    // Returns (constant, cos coefficient, sin coefficient).
    let mut constant = Algebraic::ZERO;
    let mut cos_coef = Algebraic::ZERO;
    let mut sin_coef = Algebraic::ZERO;
    let mut rest = text.trim().to_string();
    let mut sign = Algebraic::ONE;
    loop {
        // Cut one signed term at the next top-level + or -.
        let chars: Vec<char> = rest.chars().collect();
        let mut depth = 0i32;
        let mut cut = chars.len();
        for (i, c) in chars.iter().enumerate() {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                '+' | '-' if depth == 0 && i > 0 => {
                    cut = i;
                    break;
                }
                _ => {}
            }
            if depth < 0 {
                return None;
            }
        }
        let term: String = chars[..cut].iter().collect::<String>().trim().to_string();
        if term.is_empty() {
            return None;
        }
        let (coef, kind) = parse_polar_term(&term)?;
        let scaled = coef.mul(sign)?;
        match kind {
            0 => constant = constant.add(scaled)?,
            1 => cos_coef = cos_coef.add(scaled)?,
            _ => sin_coef = sin_coef.add(scaled)?,
        }
        let remaining: String = chars[cut..].iter().collect();
        rest = remaining.trim().to_string();
        if rest.is_empty() {
            return Some((constant, cos_coef, sin_coef));
        }
        let next = rest.strip_prefix('+').map(|s| (Algebraic::ONE, s)).or_else(|| {
            rest.strip_prefix('-')
                .and_then(|s| Algebraic::ONE.neg().map(|neg| (neg, s)))
        })?;
        sign = next.0;
        rest = next.1.trim().to_string();
        if rest.is_empty() {
            return None;
        }
    }
}

/// `0` a constant, `1` a cosine term, `2` a sine term.
fn parse_polar_term(text: &str) -> Option<(Algebraic, u8)> {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let lower: String = compact.chars().map(|c| c.to_ascii_lowercase()).collect();
    for (fname, kind) in [("cos(theta)", 1u8), ("cos(θ)", 1), ("sin(theta)", 2), ("sin(θ)", 2)] {
        if let Some(head) = lower.strip_suffix(fname) {
            let head = head.trim_end_matches('*');
            let coef = if head.is_empty() {
                Algebraic::ONE
            } else {
                parse_algebraic_text(head)?
            };
            return Some((coef, kind));
        }
    }
    if lower.contains("cos") || lower.contains("sin") || theta_token(&lower) {
        return None;
    }
    Some((parse_algebraic_text(&compact)?, 0))
}

/// Parses a bounded polar equation. `None` outside the slice.
fn parse_polar_curve(text: &str) -> Option<PolarCurve> {
    let (left, right) = split_exact_equality(text)?;
    let left_compact: String = left
        .trim()
        .chars()
        .filter(|c| !c.is_whitespace())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let right = right.trim();
    match left_compact.as_str() {
        "theta" | "θ" => Some(PolarCurve::ThroughOrigin {
            turns: parse_turns(right)?,
        }),
        "r" => {
            let (constant, cos_coef, sin_coef) = parse_polar_expr(right)?;
            if !constant.is_zero() && (!cos_coef.is_zero() || !sin_coef.is_zero()) {
                None
            } else if !cos_coef.is_zero() || !sin_coef.is_zero() {
                Some(PolarCurve::DiagCircle {
                    a: cos_coef,
                    b: sin_coef,
                })
            } else {
                Some(PolarCurve::OriginCircle { k: constant })
            }
        }
        "r*cos(theta)" | "r*cos(θ)" => {
            let (constant, cos_coef, sin_coef) = parse_polar_expr(right)?;
            if cos_coef.is_zero() && sin_coef.is_zero() {
                Some(PolarCurve::Vertical { k: constant })
            } else {
                None
            }
        }
        "r*sin(theta)" | "r*sin(θ)" => {
            let (constant, cos_coef, sin_coef) = parse_polar_expr(right)?;
            if cos_coef.is_zero() && sin_coef.is_zero() {
                Some(PolarCurve::Horizontal { k: constant })
            } else {
                None
            }
        }
        _ => None,
    }
}


/// Exact membership of an algebraic point in a polar curve.
fn on_curve(curve: &PolarCurve, x: Algebraic, y: Algebraic) -> Option<bool> {
    let rr = x.mul(x)?.add(y.mul(y)?)?;
    Some(match curve {
        PolarCurve::OriginCircle { k } => rr == k.mul(*k)?,
        PolarCurve::DiagCircle { a, b } => rr == a.mul(x)?.add(b.mul(y)?)?,
        PolarCurve::ThroughOrigin { turns } => {
            let (sin, cos) = sin_cos(*turns)?;
            // y cos(c) - x sin(c) = 0
            y.mul(cos)?.sub(x.mul(sin)?)?.is_zero()
        }
        PolarCurve::Vertical { k } => x == *k,
        PolarCurve::Horizontal { k } => y == *k,
    })
}

/// Exact candidate points on a polar curve.
fn curve_points(curve: &PolarCurve) -> Vec<(Algebraic, Algebraic)> {
    let zero = Algebraic::ZERO;
    let mut out = vec![(zero, zero)];
    match curve {
        PolarCurve::OriginCircle { k } => {
            out.push((*k, zero));
            out.push((zero, *k));
        }
        PolarCurve::DiagCircle { a, b } => {
            out.push((*a, zero));
            out.push((zero, *b));
            if let Some(half) = Rational::ONE.over(Rational::from_int(2)) {
                if let (Some(cx), Some(cy)) = (a.mul(Algebraic::from_rat(half)), b.mul(Algebraic::from_rat(half))) {
                    out.push((cx, cy));
                }
            }
        }
        PolarCurve::ThroughOrigin { turns } => {
            if let Some((sin, cos)) = sin_cos(*turns) {
                out.push((cos, sin));
                out.push((cos.neg().unwrap_or(cos), sin.neg().unwrap_or(sin)));
            }
        }
        PolarCurve::Vertical { k } => {
            out.push((*k, Algebraic::ONE));
        }
        PolarCurve::Horizontal { k } => {
            out.push((Algebraic::ONE, *k));
        }
    }
    out
}

/// The rectangular polynomial of a polar curve, when its coefficients
/// are rational. `None` for a through-origin line (its slope may be
/// irrational; membership testing still judges it).
fn rect_poly(curve: &PolarCurve) -> Option<super::conics::ConicPoly> {
    let rat = |value: Algebraic| value.rational();
    match curve {
        PolarCurve::OriginCircle { k } => {
            let k = rat(*k)?;
            let r2 = k.times(k)?;
            poly_from_terms(&[
                (2, 0, Rational::ONE),
                (0, 2, Rational::ONE),
                (0, 0, r2.negated()?),
            ])
        }
        PolarCurve::DiagCircle { a, b } => {
            let a = rat(*a)?;
            let b = rat(*b)?;
            poly_from_terms(&[
                (2, 0, Rational::ONE),
                (0, 2, Rational::ONE),
                (1, 0, a.negated()?),
                (0, 1, b.negated()?),
            ])
        }
        PolarCurve::ThroughOrigin { turns } => {
            // sin(c) x - cos(c) y = 0 with rational coefficients only
            // when both values are rational.
            let (sin, cos) = sin_cos(*turns)?;
            let s = rat(sin)?;
            let c = rat(cos)?;
            poly_from_terms(&[(1, 0, s), (0, 1, c.negated()?)])
        }
        PolarCurve::Vertical { k } => {
            let k = rat(*k)?;
            poly_from_terms(&[(1, 0, Rational::ONE), (0, 0, k.negated()?)])
        }
        PolarCurve::Horizontal { k } => {
            let k = rat(*k)?;
            poly_from_terms(&[(0, 1, Rational::ONE), (0, 0, k.negated()?)])
        }
    }
}

/// Whether a rectangular polynomial is a line or circle curve claim:
/// a degree-one equation using both letters, or a circle.
fn is_rect_curve(text: &str) -> bool {
    let Some(poly) = equation_poly(text) else {
        return false;
    };
    let (has_x, has_y) = poly.variables();
    if poly.max_degree() == 1 {
        // An axis-aligned line (`x = 2`, `y = 0`) is a rectangular
        // claim too; both letters are not required of a line.
        return has_x || has_y;
    }
    if !has_x || !has_y {
        return false;
    }
    poly.max_degree() == 2
        && poly.coeff(2, 0) == poly.coeff(0, 2)
        && !poly.coeff(2, 0).is_zero()
        && poly.coeff(1, 1).is_zero()
}

/// Compares a polar curve with a rectangular equation (either order).
fn check_curve_against_rect(
    curve: &PolarCurve,
    rect_text: &str,
    polar_first: bool,
) -> Result<MethodCheck, StepError> {
    let Some(poly) = equation_poly(rect_text) else {
        return Err(StepError::UnsupportedPolar);
    };
    if let Some(target) = rect_poly(curve) {
        if polys_proportional(&target, &poly) {
            return Ok(MethodCheck::Right);
        }
    }
    // A through-origin line meets a rectangular line exactly when the
    // rectangular line passes through the origin perpendicular to its
    // normal dot the direction: A cos(c) + B sin(c) = 0, in algebraic
    // numbers, whatever the slope.
    if let PolarCurve::ThroughOrigin { turns } = curve {
        if poly.max_degree() <= 1
            && poly.coeff(0, 0).is_zero()
            && (!poly.coeff(1, 0).is_zero() || !poly.coeff(0, 1).is_zero())
        {
            if let Some((sin, cos)) = sin_cos(*turns) {
                let dot = Algebraic::from_rat(poly.coeff(1, 0))
                    .mul(cos)
                    .and_then(|v| {
                        v.add(Algebraic::from_rat(poly.coeff(0, 1)).mul(sin)?)
                    });
                if dot.is_some_and(|v| v.is_zero()) {
                    return Ok(MethodCheck::Right);
                }
            }
        }
    }
    // A line that could be a fact about something else is not a wrong
    // conversion: `r = 4` may name a circle's own radius, and `x = 3` after
    // an angle is usually another length.
    let (has_x, has_y) = poly.variables();
    let round = poly.max_degree() == 2 && poly.coeff(1, 0).is_zero() && poly.coeff(0, 1).is_zero();
    let unclear = match curve {
        PolarCurve::OriginCircle { .. } => !round,
        PolarCurve::DiagCircle { .. } | PolarCurve::ThroughOrigin { .. } => !has_x || !has_y,
        PolarCurve::Vertical { .. } | PolarCurve::Horizontal { .. } => false,
    };
    if unclear {
        return Err(StepError::UnsupportedPolar);
    }
    // Exact witness search: curve candidates, then a rational grid.
    let mut candidates = curve_points(curve);
    for xi in -6i128..=6 {
        for yi in -6i128..=6 {
            candidates.push((
                Algebraic::from_rat(Rational::from_int(xi)),
                Algebraic::from_rat(Rational::from_int(yi)),
            ));
        }
    }
    for (x, y) in candidates {
        let (Some(on_polar), Some(rect_value)) =
            (on_curve(curve, x, y), poly.evaluate_algebraic(x, y))
        else {
            continue;
        };
        let on_rect = rect_value.is_zero();
        if on_polar != on_rect {
            let (premise, claimed) = if polar_first {
                (
                    if on_polar { "on the polar curve" } else { "off the polar curve" },
                    if on_rect { "on the rectangular curve" } else { "off the rectangular curve" },
                )
            } else {
                (
                    if on_rect { "on the rectangular curve" } else { "off the rectangular curve" },
                    if on_polar { "on the polar curve" } else { "off the polar curve" },
                )
            };
            return Ok(wrong_precalc(PrecalcEvidence::PolarPoint {
                at: point_alg_text(x, y),
                premise: premise.to_string(),
                claimed: claimed.to_string(),
            }));
        }
    }
    Err(StepError::UnsupportedPolar)
}

/// Compares two polar curves.
fn check_curve_pair(
    previous: &PolarCurve,
    current: &PolarCurve,
) -> Result<MethodCheck, StepError> {
    if let (Some(a), Some(b)) = (rect_poly(previous), rect_poly(current)) {
        if polys_proportional(&a, &b) {
            return Ok(MethodCheck::Right);
        }
    }
    if let (
        PolarCurve::ThroughOrigin { turns: t1 },
        PolarCurve::ThroughOrigin { turns: t2 },
    ) = (previous, current)
    {
        // Two angles may also be two solutions of one trig equation, so
        // only the same angle is decided.
        return if t1 == t2 { Ok(MethodCheck::Right) } else { Err(StepError::UnsupportedPolar) };
    }
    // `theta = 60°` after `r = 6` is the other half of a point or a sector,
    // and `r = 2` after `r = 4cos(theta)` the value at an angle.
    let number = |curve: &PolarCurve| matches!(curve, PolarCurve::OriginCircle { .. } | PolarCurve::ThroughOrigin { .. });
    let radii = matches!((previous, current), (PolarCurve::OriginCircle { .. }, PolarCurve::OriginCircle { .. }));
    if !radii && (number(previous) || number(current)) {
        return Err(StepError::UnsupportedPolar);
    }
    let mut candidates = curve_points(previous);
    candidates.extend(curve_points(current));
    for xi in -6i128..=6 {
        for yi in -6i128..=6 {
            candidates.push((
                Algebraic::from_rat(Rational::from_int(xi)),
                Algebraic::from_rat(Rational::from_int(yi)),
            ));
        }
    }
    for (x, y) in candidates {
        let (Some(on_prev), Some(on_cur)) =
            (on_curve(previous, x, y), on_curve(current, x, y))
        else {
            continue;
        };
        if on_prev != on_cur {
            return Ok(wrong_precalc(PrecalcEvidence::PolarPoint {
                at: point_alg_text(x, y),
                premise: if on_prev { "on the first curve" } else { "off the first curve" }.to_string(),
                claimed: if on_cur { "on the second curve" } else { "off the second curve" }.to_string(),
            }));
        }
    }
    Err(StepError::UnsupportedPolar)
}

/// A polynomial in the parameter `t`, coefficients low to high.
type TPoly = Vec<Rational>;

fn tpoly_trim(mut poly: TPoly) -> TPoly {
    while poly.len() > 1 && poly[poly.len() - 1].is_zero() {
        poly.pop();
    }
    poly
}

fn tpoly_add(a: &TPoly, b: &TPoly) -> Option<TPoly> {
    let n = a.len().max(b.len());
    if n > 16 {
        return None;
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let av = a.get(i).copied().unwrap_or(Rational::ZERO);
        let bv = b.get(i).copied().unwrap_or(Rational::ZERO);
        out.push(av.plus(bv)?);
    }
    Some(tpoly_trim(out))
}

fn tpoly_neg(a: &TPoly) -> Option<TPoly> {
    a.iter().map(|v| v.negated()).collect::<Option<Vec<_>>>().map(tpoly_trim)
}

fn tpoly_mul(a: &TPoly, b: &TPoly) -> Option<TPoly> {
    if a.len() + b.len() > 17 {
        return None;
    }
    let mut out = vec![Rational::ZERO; a.len() + b.len().saturating_sub(1).max(1)];
    if out.is_empty() {
        out.push(Rational::ZERO);
    }
    for (i, av) in a.iter().enumerate() {
        for (j, bv) in b.iter().enumerate() {
            let term = av.times(*bv)?;
            out[i + j] = out[i + j].plus(term)?;
        }
    }
    Some(tpoly_trim(out))
}

fn tpoly_eval(poly: &TPoly, at: Rational) -> Option<Rational> {
    let mut total = Rational::ZERO;
    let mut power = Rational::ONE;
    for coef in poly {
        total = total.plus(coef.times(power)?)?;
        power = power.times(at)?;
    }
    Some(total)
}

struct TReader {
    s: Vec<char>,
    at: usize,
    deep: usize,
    nodes: usize,
}

impl TReader {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    fn space(&mut self) {
        while self.peek().is_some_and(|c| c.is_whitespace()) {
            self.at += 1;
        }
    }

    fn bump(&mut self) -> Option<()> {
        self.nodes += 1;
        (self.nodes <= 1024).then_some(())
    }

    fn at_factor(&self) -> bool {
        matches!(self.peek(), Some('(' | 't'))
    }

    fn expr(&mut self) -> Option<TPoly> {
        let mut left = self.term()?;
        loop {
            self.space();
            match self.peek() {
                Some('+') => {
                    self.at += 1;
                    left = tpoly_add(&left, &self.term()?)?;
                }
                Some('-') => {
                    self.at += 1;
                    left = tpoly_add(&left, &tpoly_neg(&self.term()?)?)?;
                }
                _ => return Some(left),
            }
        }
    }

    fn term(&mut self) -> Option<TPoly> {
        let mut left = self.unary()?;
        loop {
            self.space();
            match self.peek() {
                Some('*') => {
                    self.at += 1;
                    left = tpoly_mul(&left, &self.unary()?)?;
                }
                Some('/') => {
                    self.at += 1;
                    let divisor = self.unary()?;
                    let divisor = divisor.as_slice();
                    let constant = match divisor {
                        [only] => *only,
                        _ => return None,
                    };
                    if constant.is_zero() {
                        return None;
                    }
                    let scale = Rational::ONE.over(constant)?;
                    left = left
                        .iter()
                        .map(|v| v.times(scale))
                        .collect::<Option<Vec<_>>>()?;
                }
                _ if self.at_factor() => {
                    left = tpoly_mul(&left, &self.unary()?)?;
                }
                _ => return Some(left),
            }
        }
    }

    fn unary(&mut self) -> Option<TPoly> {
        self.deep += 1;
        if self.deep > 48 {
            self.deep -= 1;
            return None;
        }
        self.space();
        let out = match self.peek() {
            Some('+') => {
                self.at += 1;
                self.unary()
            }
            Some('-') => {
                self.at += 1;
                self.unary().and_then(|p| tpoly_neg(&p))
            }
            _ => self.power(),
        };
        self.deep -= 1;
        out
    }

    fn power(&mut self) -> Option<TPoly> {
        let base = self.primary()?;
        self.space();
        if self.peek() != Some('^') {
            return Some(base);
        }
        self.at += 1;
        self.space();
        let paren = self.peek() == Some('(');
        if paren {
            self.at += 1;
        }
        self.space();
        let mut n = 0i64;
        let mut any = false;
        while let Some(v) = self.peek().and_then(|c| c.to_digit(10)) {
            n = n.checked_mul(10)?.checked_add(i64::from(v))?;
            any = true;
            self.at += 1;
        }
        if !any || n > 8 {
            return None;
        }
        if paren {
            self.space();
            if self.peek() != Some(')') {
                return None;
            }
            self.at += 1;
        }
        let mut out = vec![Rational::ONE];
        for _ in 0..n {
            out = tpoly_mul(&out, &base)?;
        }
        Some(out)
    }

    fn primary(&mut self) -> Option<TPoly> {
        self.bump()?;
        self.space();
        if self.peek() == Some('(') {
            self.at += 1;
            let out = self.expr()?;
            self.space();
            if self.peek() != Some(')') {
                return None;
            }
            self.at += 1;
            return Some(out);
        }
        match self.peek()? {
            't' => {
                self.at += 1;
                if self.peek().is_some_and(|c| c.is_ascii_alphanumeric()) {
                    return None;
                }
                Some(vec![Rational::ZERO, Rational::ONE])
            }
            c if c.is_ascii_digit() || c == '.' => {
                let start = self.at;
                let (mut digits, mut dot) = (0, false);
                while let Some(c) = self.peek() {
                    match c {
                        '0'..='9' => {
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
                let text: String = self.s[start..self.at].iter().collect();
                if digits == 0 {
                    return None;
                }
                Some(vec![parse_decimal(&text)?])
            }
            _ => None,
        }
    }
}

fn parse_t_poly(text: &str) -> Option<TPoly> {
    let mut reader = TReader {
        s: text.chars().collect(),
        at: 0,
        deep: 0,
        nodes: 0,
    };
    let out = reader.expr()?;
    reader.space();
    if reader.at != reader.s.len() {
        return None;
    }
    Some(tpoly_trim(out))
}

/// Splits `x = ... and y = ...` (either order) at the top level.
fn parse_parametric_pair(text: &str) -> Option<(String, String)> {
    let mut depth = 0i32;
    let bytes: Vec<(usize, char)> = text.char_indices().collect();
    let mut split_at = None;
    for (idx, (byte_at, c)) in bytes.iter().enumerate() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {
                if depth == 0 && text[*byte_at..].starts_with(" and ") && idx > 0 {
                    split_at = Some((*byte_at, *byte_at + 5));
                    break;
                }
            }
        }
        if depth < 0 {
            return None;
        }
    }
    let (at, after) = split_at?;
    let (left, right) = split_exact_equality(text[..at].trim())?;
    let (left2, right2) = split_exact_equality(text[after..].trim())?;
    let lhs = |s: &str| s.trim().to_ascii_lowercase();
    let mut pair: [Option<String>; 2] = [None, None];
    for (var, rhs) in [(lhs(left), right), (lhs(left2), right2)] {
        let slot = match var.as_str() {
            "x" => 0,
            "y" => 1,
            _ => return None,
        };
        if pair[slot].is_some() {
            return None;
        }
        pair[slot] = Some(rhs.trim().to_string());
    }
    let [first, second] = pair;
    Some((first?, second?))
}

/// Whether the line is one parametric pair in `t`.
pub(super) fn is_parametric_pair(text: &str) -> bool {
    parse_parametric_pair(text)
        .is_some_and(|(x, y)| names_t(&x) || names_t(&y))
}

/// Whether `t` stands alone in the text, not inside `sqrt` or `tan`.
fn names_t(text: &str) -> bool {
    let c: Vec<char> = text.chars().collect();
    let letter = |k: Option<usize>| k.and_then(|k| c.get(k)).is_some_and(|c| c.is_alphabetic());
    (0..c.len()).any(|k| c[k] == 't' && !letter(k.checked_sub(1)) && !letter(Some(k + 1)))
}

/// Parses `coef*cos(t)` / `coef*sin(t)`; returns (coefficient, is_cos).
fn parse_trig_expr(text: &str) -> Option<(Rational, bool)> {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let lower: String = compact.chars().map(|c| c.to_ascii_lowercase()).collect();
    for (fname, is_cos) in [("cos(t)", true), ("sin(t)", false)] {
        if let Some(head) = lower.strip_suffix(fname) {
            let head = head.trim_end_matches('*');
            let coef = if head.is_empty() {
                Rational::ONE
            } else {
                parse_rational_text(head)?
            };
            return Some((coef, is_cos));
        }
    }
    None
}

/// A claimed restriction `x >= h` and whether the bound is strict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Restriction {
    strict: bool,
    ge: bool,
    bound: Rational,
}

fn parse_restriction(text: &str) -> Option<Restriction> {
    let compact: String = text
        .chars()
        .filter(|c| !c.is_whitespace())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let (strict, ge, tail) = [("x>=", false, true), ("x<=", false, false), ("x>", true, true), ("x<", true, false)]
        .into_iter()
        .find_map(|(prefix, strict, ge)| {
            compact
                .strip_prefix(prefix)
                .map(|s| (strict, ge, s))
        })?;
    Some(Restriction {
        strict,
        ge,
        bound: parse_rational_text(tail)?,
    })
}

fn restriction_holds(restriction: &Restriction, x: Rational) -> bool {
    let cmp = x.minus(restriction.bound).map(|d| d.numer().cmp(&0));
    match (restriction.ge, restriction.strict) {
        (true, false) => cmp.is_some_and(|o| o != std::cmp::Ordering::Less),
        (true, true) => cmp.is_some_and(|o| o == std::cmp::Ordering::Greater),
        (false, false) => cmp.is_some_and(|o| o != std::cmp::Ordering::Greater),
        (false, true) => cmp.is_some_and(|o| o == std::cmp::Ordering::Less),
    }
}

/// Splits a claim equation from an optional `, x >= h` restriction.
fn split_claim_restriction(text: &str) -> (String, Option<Restriction>) {
    let mut depth = 0i32;
    for (byte_at, c) in text.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                if let Some(restriction) = parse_restriction(&text[byte_at + 1..]) {
                    return (text[..byte_at].trim().to_string(), Some(restriction));
                }
            }
            _ => {}
        }
        if depth < 0 {
            break;
        }
    }
    if let Some(pos) = find_top_and(text) {
        if let Some(restriction) = parse_restriction(&text[pos + 5..]) {
            return (text[..pos].trim().to_string(), Some(restriction));
        }
    }
    (text.trim().to_string(), None)
}

fn find_top_and(text: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (byte_at, c) in text.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {
                if depth == 0 && text[byte_at..].starts_with(" and ") {
                    return Some(byte_at);
                }
            }
        }
        if depth < 0 {
            return None;
        }
    }
    None
}

/// Composes a polynomial of degree at most two with `(v - b) / a`.
fn compose_affine(poly: &TPoly, b: Rational, a: Rational) -> Option<TPoly> {
    if poly.len() > 3 {
        return None;
    }
    let inv_a = Rational::ONE.over(a)?;
    let affine = vec![b.negated()?.times(inv_a)?, inv_a];
    let mut out = vec![Rational::ZERO];
    let mut power = vec![Rational::ONE];
    for coef in poly {
        let scaled: TPoly = power
            .iter()
            .map(|v| v.times(*coef))
            .collect::<Option<Vec<_>>>()?;
        out = tpoly_add(&out, &scaled)?;
        power = tpoly_mul(&power, &affine)?;
        if power.len() > 3 {
            power.truncate(3);
        }
    }
    out.truncate(3);
    Some(tpoly_trim(out))
}

fn coeff_at(poly: &TPoly, index: usize) -> Rational {
    poly.get(index).copied().unwrap_or(Rational::ZERO)
}

fn check_parametric(
    previous: &str,
    current: &str,
) -> Result<MethodCheck, StepError> {
    let (x_rhs, y_rhs) =
        parse_parametric_pair(previous).ok_or(StepError::UnsupportedPolar)?;
    let (head, restriction) = split_claim_restriction(current);
    let claim_poly = equation_poly(&head).ok_or(StepError::UnsupportedPolar)?;
    if claim_poly.max_degree() > 2 {
        return Err(StepError::UnsupportedPolar);
    }
    let (has_x, has_y) = claim_poly.variables();
    if !has_x && !has_y {
        return Err(StepError::UnsupportedPolar);
    }
    let wrong_at = |x: Algebraic, y: Algebraic| -> Option<MethodCheck> {
        let value = claim_poly.evaluate_algebraic(x, y)?;
        if value.is_zero() {
            return None;
        }
        Some(wrong_precalc(PrecalcEvidence::ParametricPoint {
            at: point_alg_text(x, y),
            premise: "on the parametric curve".to_string(),
            claimed: format!("{} (not zero)", value.display()),
        }))
    };
    // Trig pair: scaled sine/cosine ellipse.
    if let (Some((kx, x_cos)), Some((ky, y_cos))) =
        (parse_trig_expr(&x_rhs), parse_trig_expr(&y_rhs))
    {
        if x_cos != y_cos && !kx.is_zero() && !ky.is_zero() {
            let kx2 = kx.times(kx).ok_or(StepError::UnsupportedPolar)?;
            let ky2 = ky.times(ky).ok_or(StepError::UnsupportedPolar)?;
            let target = poly_from_terms(&[
                (2, 0, ky2),
                (0, 2, kx2),
                (0, 0, kx2.times(ky2).and_then(|v| v.negated()).ok_or(StepError::UnsupportedPolar)?),
            ])
            .ok_or(StepError::UnsupportedPolar)?;
            if polys_proportional(&target, &claim_poly) && restriction.is_none() {
                return Ok(MethodCheck::Right);
            }
            for i in 0..12i128 {
                let turns = Rational::new(i, 12).ok_or(StepError::UnsupportedPolar)?;
                let Some((sin, cos)) = sin_cos(turns) else {
                    continue;
                };
                let fx = if x_cos { cos } else { sin };
                let fy = if y_cos { cos } else { sin };
                let (Some(px), Some(py)) = (
                    fx.mul(Algebraic::from_rat(kx)),
                    fy.mul(Algebraic::from_rat(ky)),
                ) else {
                    continue;
                };
                if let Some(wrong) = wrong_at(px, py) {
                    return Ok(wrong);
                }
            }
            return Err(StepError::UnsupportedPolar);
        }
    }
    let px = parse_t_poly(&x_rhs).ok_or(StepError::UnsupportedPolar)?;
    let py = parse_t_poly(&y_rhs).ok_or(StepError::UnsupportedPolar)?;
    if px.len() > 5 || py.len() > 5 {
        return Err(StepError::UnsupportedPolar);
    }
    // Target polynomial (y - Q(x) or x - P(y)) and its image restriction.
    let neg = |v: Rational| v.negated();
    let mut image_restriction: Option<Restriction> = None;
    let target = if coeff_at(&px, 1) != Rational::ZERO && px.len() <= 2 {
        // x linear.
        let q = compose_affine(&py, coeff_at(&px, 0), coeff_at(&px, 1))
            .ok_or(StepError::UnsupportedPolar)?;
        let mut terms = vec![(0u32, 1u32, Rational::ONE)];
        for (i, coef) in q.iter().enumerate() {
            terms.push((u32::try_from(i).ok().ok_or(StepError::UnsupportedPolar)?, 0, neg(*coef).ok_or(StepError::UnsupportedPolar)?));
        }
        poly_from_terms(&terms).ok_or(StepError::UnsupportedPolar)?
    } else if coeff_at(&py, 1) != Rational::ZERO && py.len() <= 2 {
        // y linear.
        let p = compose_affine(&px, coeff_at(&py, 0), coeff_at(&py, 1))
            .ok_or(StepError::UnsupportedPolar)?;
        let mut terms = vec![(1u32, 0u32, Rational::ONE)];
        for (i, coef) in p.iter().enumerate() {
            terms.push((0, u32::try_from(i).ok().ok_or(StepError::UnsupportedPolar)?, neg(*coef).ok_or(StepError::UnsupportedPolar)?));
        }
        poly_from_terms(&terms).ok_or(StepError::UnsupportedPolar)?
    } else if px.len() <= 3
        && coeff_at(&px, 1).is_zero()
        && !coeff_at(&px, 2).is_zero()
        && py.iter().enumerate().all(|(i, v)| i % 2 == 0 || v.is_zero())
        && py.len() <= 5
    {
        // x = a t^2 + h, y even in t: substitute u = (x - h) / a.
        let (a, h) = (coeff_at(&px, 2), coeff_at(&px, 0));
        let p2 = vec![coeff_at(&py, 0), coeff_at(&py, 2), coeff_at(&py, 4)];
        let q = compose_affine(&p2, h, a).ok_or(StepError::UnsupportedPolar)?;
        image_restriction = Some(Restriction {
            strict: false,
            ge: a.numer() > 0,
            bound: h,
        });
        let mut terms = vec![(0u32, 1u32, Rational::ONE)];
        for (i, coef) in q.iter().enumerate() {
            terms.push((u32::try_from(i).ok().ok_or(StepError::UnsupportedPolar)?, 0, neg(*coef).ok_or(StepError::UnsupportedPolar)?));
        }
        poly_from_terms(&terms).ok_or(StepError::UnsupportedPolar)?
    } else {
        return Err(StepError::UnsupportedPolar);
    };
    if polys_proportional(&target, &claim_poly) {
        if restriction == image_restriction {
            return Ok(MethodCheck::Right);
        }
        // A widened or narrowed elimination is grey, never red or green.
        return Err(StepError::UnsupportedPolar);
    }
    // A wrong polynomial is red at a parameter point inside any claimed
    // restriction.
    for ti in -6i128..=6 {
        let t = Rational::from_int(ti);
        let (Some(xv), Some(yv)) = (tpoly_eval(&px, t), tpoly_eval(&py, t)) else {
            continue;
        };
        if let Some(restriction) = restriction {
            if !restriction_holds(&restriction, xv) {
                continue;
            }
        }
        if let Some(wrong) = wrong_at(Algebraic::from_rat(xv), Algebraic::from_rat(yv)) {
            return Ok(wrong);
        }
    }
    Err(StepError::UnsupportedPolar)
}

/// Whether this ordered pair belongs to the polar lane.
pub(super) fn claims_pair(previous: &str, current: &str) -> bool {
    if label_of(previous) == Some("polar") || label_of(current) == Some("polar") {
        return true;
    }
    // The same rectangular point named twice is this lane's premise
    // shape, so a derivation can start from it exactly as from a polar
    // name; differing rectangular names keep their existing lanes.
    if label_of(previous) == Some("rect")
        && label_of(current) == Some("rect")
        && match (parse_labelled_point(previous), parse_labelled_point(current)) {
            (Some(a), Some(b)) => rect_of(&a) == rect_of(&b) && rect_of(&a).is_some(),
            _ => false,
        }
    {
        return true;
    }
    if label_of(previous) == Some("rect") && label_of(current) == Some("polar") {
        return true;
    }
    if label_of(current) == Some("rect") && label_of(previous) == Some("polar") {
        return true;
    }
    if is_parametric_pair(previous) {
        return true;
    }
    let prev_eq = parse_polar_curve(previous).is_some();
    let cur_eq = parse_polar_curve(current).is_some();
    // `r = 4` beside `r = -4` is algebra in `r` unless an angle says polar.
    let polar = theta_token(previous) || theta_token(current) || previous.trim() == current.trim();
    (prev_eq && cur_eq && polar)
        || (prev_eq && is_rect_curve(current))
        || (cur_eq && is_rect_curve(previous))
}

/// Whether a line belongs in a derivation chain for this lane.
pub fn is_relation_line(text: &str) -> bool {
    is_polar_point(text)
        || is_rect_point(text)
        || is_parametric_pair(text)
        || (theta_token(text) && parse_polar_curve(text).is_some())
}

/// Checks one polar or parametric step.
pub(super) fn step_pair(
    previous: &str,
    current: &str,
) -> Result<MethodCheck, StepError> {
    let prev_label = label_of(previous);
    let cur_label = label_of(current);
    if prev_label.is_some() || cur_label.is_some() {
        if prev_label == Some("rect") && cur_label == Some("rect") {
            // claims_pair admits only identical rectangular names.
            return match (parse_labelled_point(previous), parse_labelled_point(current)) {
                (Some(a), Some(b)) => check_point_pair(&a, &b),
                _ => Err(StepError::MixedForms),
            };
        }
        let prev_point = parse_labelled_point(previous);
        let cur_point = parse_labelled_point(current);
        return match (prev_point, cur_point) {
            (Some(p), Some(c)) => check_point_pair(&p, &c),
            _ if prev_label == Some("polar") || cur_label == Some("polar") => {
                Err(StepError::UnsupportedPolar)
            }
            _ => Err(StepError::MixedForms),
        };
    }
    if is_parametric_pair(previous) {
        // The same parametric text names the same curve.
        if previous.trim() == current.trim() {
            return Ok(MethodCheck::Right);
        }
        return check_parametric(previous, current);
    }
    let prev_curve = parse_polar_curve(previous);
    let cur_curve = parse_polar_curve(current);
    match (prev_curve, cur_curve) {
        (Some(p), Some(c)) => check_curve_pair(&p, &c),
        (Some(p), None) => check_curve_against_rect(&p, current, true),
        (None, Some(c)) => check_curve_against_rect(&c, previous, false),
        (None, None) => Err(StepError::MixedForms),
    }
}
