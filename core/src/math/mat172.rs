//! Exact Wake Tech MAT-172 (Precalculus Trigonometry) checker lane.
//!
//! Covers self-contained claims for the MAT-172 curriculum topics not already
//! owned by another lane (`trig`, `trig_solutions`, `trig_two`, `vectors`,
//! `coord`, `complex`):
//!
//! - Degree <-> radian angle conversions:
//!   `30 deg = pi/6 rad`, `pi/4 = 45°`, `180 deg = pi`
//! - Polar <-> rectangular coordinate conversions:
//!   `polar (2, pi/3) = (1, sqrt(3))`, `rectangular (1, 1) = (sqrt(2), pi/4)`
//! - Complex trig/polar form and De Moivre's Theorem:
//!   `polar form of 1 + i = sqrt(2) cis(pi/4)`
//!   `polar form of 1 + i = sqrt(2)(cos(pi/4) + i*sin(pi/4))`
//!   `demoivre (2*cis(pi/6))^3 = 8*cis(pi/2)`
//!   `demoivre (2*(cos(pi/6) + i*sin(pi/6)))^3 = 8i`
//! - Right and oblique triangles (exact, zero-float):
//!   `law of sines a=4, A=pi/6, B=pi/2 -> b=8`
//!   `law of cosines a=3, b=4, C=pi/3 -> c=sqrt(13)`
//!   `law of cosines a=5, b=6, c=7 -> cos(C)=1/5`
//!   `triangle area a=6, b=8, C=pi/6 -> 12`
//!   `heron a=3, b=4, c=5 -> 6`
//! - Extended vector operations:
//!   `unit([3, 4]) = [3/5, 4/5]`
//!   `proj([3, 4], [1, 0]) = [3, 0]`
//!   `orthogonal([1, 2], [-2, 1])` / `orthogonal([1, 2], [-2, 1]) = false`
//!   `parallel([1, 2], [3, 6])` / `parallel([1, 2], [3, 6]) = false`
//!   `angle between [1, 0] and [0, 1] = pi/2`
//! - Conic sections (parabolas, ellipses, hyperbolas, circles):
//!   `conic x^2/9 + y^2/4 = 1 -> 4x^2 + 9y^2 = 36`
//!   `center of x^2/9 + y^2/4 = 1 = (0, 0)`
//!   `vertex of y = (x - 2)^2 - 1 = (2, -1)`
//! - Parametric equations (eliminating the parameter):
//!   `parametric x = t + 1, y = t^2 -> y = (x - 1)^2`
//!   `parametric x = 2*cos(t), y = 3*sin(t) -> x^2/4 + y^2/9 = 1`
//!   `parametric x = sec(t), y = tan(t) -> x^2 - y^2 = 1`
//!
//! All arithmetic is exact in `Rational` or `Algebraic` (`Q(sqrt(2), sqrt(3))`).
//! Nothing is ever a float; unsupported angles, radicals or syntax fail closed
//! to `Err(StepError::...)` (grey).

use super::evidence::IntegralEvidence;
use super::methods::MethodCheck;
use super::*;

/// Maximum polynomial degree permitted for parametric and conic checks.
const MAX_DEG: usize = 4;
/// Maximum exponent magnitude allowed in De Moivre's Theorem.
const MAX_DEMOIVRE_EXP: i32 = 12;

/// Whether a line belongs to the MAT-172 self-contained lane.
pub fn is_claim(input: &str) -> bool {
    let s = input.trim();
    if s.is_empty() {
        return false;
    }
    let lower = s.to_ascii_lowercase();
    if lower.starts_with("polar form of ")
        || lower.starts_with("polar(")
        || lower.starts_with("polar (")
        || lower.starts_with("rectangular(")
        || lower.starts_with("rectangular (")
        || lower.starts_with("rect(")
        || lower.starts_with("rect (")
        || lower.starts_with("demoivre ")
        || lower.starts_with("demoivre(")
        || lower.starts_with("de moivre ")
        || lower.starts_with("law of sines ")
        || lower.starts_with("law of cosines ")
        || lower.starts_with("triangle area ")
        || lower.starts_with("heron ")
        || lower.starts_with("unit(")
        || lower.starts_with("unit (")
        || lower.starts_with("proj(")
        || lower.starts_with("proj (")
        || lower.starts_with("orthogonal(")
        || lower.starts_with("orthogonal (")
        || lower.starts_with("parallel(")
        || lower.starts_with("parallel (")
        || lower.starts_with("angle between ")
        || lower.starts_with("conic ")
        || lower.starts_with("center of ")
        || lower.starts_with("vertex of ")
        || lower.starts_with("parametric ")
    {
        return true;
    }
    // Degree <-> radian conversion: must have an equality and no trig word,
    // plus at least one explicit degree marker or `rad` marker.
    if !has_trig_word(s)
        && !lower.contains("limit")
        && !lower.contains("lim ")
        && !s.contains("d/dx")
        && (lower.contains("deg") || s.contains('°') || has_word(&lower, "rad"))
        && split_exact_equality(s).is_some()
        && is_angle_conversion_shape(s)
    {
        return true;
    }
    false
}

/// Checks one self-contained MAT-172 claim.
pub fn claim(input: &str) -> Result<MethodCheck, StepError> {
    let s = input.trim();
    if s.len() > MAX_LINE_BYTES {
        return Err(StepError::Overflow);
    }
    let lower = s.to_ascii_lowercase();
    if lower.starts_with("polar form of ") {
        return check_polar_form(s);
    }
    if lower.starts_with("polar(") || lower.starts_with("polar (") {
        return check_polar_to_rect(s);
    }
    if lower.starts_with("rectangular(")
        || lower.starts_with("rectangular (")
        || lower.starts_with("rect(")
        || lower.starts_with("rect (")
    {
        return check_rect_to_polar(s);
    }
    if lower.starts_with("demoivre ")
        || lower.starts_with("demoivre(")
        || lower.starts_with("de moivre ")
    {
        return check_demoivre(s);
    }
    if lower.starts_with("law of sines ") {
        return check_law_of_sines(s);
    }
    if lower.starts_with("law of cosines ") {
        return check_law_of_cosines(s);
    }
    if lower.starts_with("triangle area ") {
        return check_triangle_area(s);
    }
    if lower.starts_with("heron ") {
        return check_heron(s);
    }
    if lower.starts_with("unit(") || lower.starts_with("unit (") {
        return check_unit_vector(s);
    }
    if lower.starts_with("proj(") || lower.starts_with("proj (") {
        return check_proj_vector(s);
    }
    if lower.starts_with("orthogonal(") || lower.starts_with("orthogonal (") {
        return check_orthogonal(s);
    }
    if lower.starts_with("parallel(") || lower.starts_with("parallel (") {
        return check_parallel(s);
    }
    if lower.starts_with("angle between ") {
        return check_angle_between(s);
    }
    if lower.starts_with("conic ") {
        return check_conic(s);
    }
    if lower.starts_with("center of ") {
        return check_conic_center(s);
    }
    if lower.starts_with("vertex of ") {
        return check_conic_vertex(s);
    }
    if lower.starts_with("parametric ") {
        return check_parametric(s);
    }
    if is_angle_conversion_shape(s) {
        return check_angle_conversion(s);
    }
    Err(StepError::TrigForm)
}

fn wrong(expected: impl Into<String>, claimed: impl Into<String>) -> MethodCheck {
    MethodCheck::Wrong {
        evidence: IntegralEvidence::TwoVariable {
            expected: expected.into(),
            claimed: claimed.into(),
        },
    }
}

fn has_word(lower: &str, word: &str) -> bool {
    let bytes = lower.as_bytes();
    let w = word.as_bytes();
    let mut i = 0;
    while i + w.len() <= bytes.len() {
        if &bytes[i..i + w.len()] == w {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphabetic();
            let after_ok = i + w.len() == bytes.len() || !bytes[i + w.len()].is_ascii_alphabetic();
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Strips a case-insensitive ASCII prefix from `s`.
fn strip_ci_prefix<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
    let p_len = prefix.len();
    if s.len() >= p_len && s.is_char_boundary(p_len) && s[..p_len].eq_ignore_ascii_case(prefix) {
        Some(s[p_len..].trim())
    } else {
        None
    }
}

/// Splits on `->` or `=>` (outside parentheses).
fn split_arrow(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let bytes = s.as_bytes();
    for i in 0..bytes.len() {
        match bytes[i] {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            b'-' | b'=' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'>' => {
                let left = s[..i].trim();
                let right = s[i + 2..].trim();
                if !left.is_empty() && !right.is_empty() {
                    return Some((left, right));
                }
            }
            _ => {}
        }
    }
    // Also accept Unicode arrow `→`.
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            '→' if depth == 0 => {
                let left = s[..idx].trim();
                let right = s[idx + ch.len_utf8()..].trim();
                if !left.is_empty() && !right.is_empty() {
                    return Some((left, right));
                }
            }
            _ => {}
        }
    }
    None
}

/// Splits top-level comma- or semicolon-separated items.
fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            c if c == sep && depth == 0 => {
                let part = s[start..idx].trim();
                if !part.is_empty() {
                    out.push(part);
                }
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

/// Finds the matching closing delimiter for an opening delimiter at byte 0.
fn strip_outer_delim(s: &str, open: char, close: char) -> Option<&str> {
    let s = s.trim();
    if !s.starts_with(open) || !s.ends_with(close) {
        return None;
    }
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        if ch == open {
            depth += 1;
        } else if ch == close {
            depth -= 1;
            if depth == 0 {
                return if i + ch.len_utf8() == s.len() {
                    Some(&s[open.len_utf8()..i])
                } else {
                    None
                };
            }
        }
    }
    None
}

/// Evaluates a constant expression to exact `Algebraic` in `Q(sqrt(2), sqrt(3))`.
fn eval_alg(expr: &Expr) -> Result<Algebraic, StepError> {
    match expr {
        Expr::Number(r) => Ok(Algebraic::from_rat(*r)),
        Expr::Neg(a) => eval_alg(a)?.neg().ok_or(StepError::Overflow),
        Expr::Add(a, b) => eval_alg(a)?.add(eval_alg(b)?).ok_or(StepError::Overflow),
        Expr::Sub(a, b) => eval_alg(a)?.sub(eval_alg(b)?).ok_or(StepError::Overflow),
        Expr::Mul(a, b) => eval_alg(a)?.mul(eval_alg(b)?).ok_or(StepError::Overflow),
        Expr::Div(a, b) => {
            let denom = eval_alg(b)?;
            if denom.is_zero() {
                return Err(StepError::Undefined);
            }
            eval_alg(a)?.div(denom).ok_or(StepError::Overflow)
        }
        Expr::Pow(a, exp) => {
            let base = eval_alg(a)?;
            if base.is_zero() && *exp <= 0 {
                return Err(StepError::Undefined);
            }
            base.pow(*exp).ok_or(StepError::Overflow)
        }
        Expr::Sqrt(a) => {
            let inner = eval_alg(a)?;
            let r = inner.rational().ok_or(StepError::UnsupportedTrig)?;
            if r.numer() < 0 {
                return Err(StepError::UnsupportedTrig);
            }
            Algebraic::sqrt_rational(r).ok_or(StepError::UnsupportedTrig)
        }
        Expr::Exp(a, b) => {
            let base = eval_alg(a)?;
            let exp = eval_alg(b)?
                .rational()
                .ok_or(StepError::UnsupportedTrig)?;
            if exp.denom() == 1 {
                let n = i32::try_from(exp.numer()).map_err(|_| StepError::Overflow)?;
                if base.is_zero() && n <= 0 {
                    return Err(StepError::Undefined);
                }
                base.pow(n).ok_or(StepError::Overflow)
            } else if exp == Rational::new(1, 2).unwrap() {
                let r = base.rational().ok_or(StepError::UnsupportedTrig)?;
                Algebraic::sqrt_rational(r).ok_or(StepError::UnsupportedTrig)
            } else {
                Err(StepError::UnsupportedTrig)
            }
        }
        Expr::Sin(arg) => {
            let turns = eval_angle_turns_expr(arg)?;
            let (s, _) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
            Ok(s)
        }
        Expr::Cos(arg) => {
            let turns = eval_angle_turns_expr(arg)?;
            let (_, c) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
            Ok(c)
        }
        Expr::Tan(arg) => {
            let turns = eval_angle_turns_expr(arg)?;
            let (s, c) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
            if c.is_zero() {
                return Err(StepError::Undefined);
            }
            s.div(c).ok_or(StepError::Overflow)
        }
        _ => Err(StepError::UnsupportedTrig),
    }
}

/// Evaluates an expression text to `Algebraic` after normalizing Unicode math symbols.
fn parse_alg(text: &str) -> Result<Algebraic, StepError> {
    let norm = normalize_text(text);
    let expr = parse(&norm).map_err(|_| StepError::TrigForm)?;
    eval_alg(&expr)
}

/// Normalizes common MAT-172 spellings for the shared parser.
fn normalize_text(text: &str) -> String {
    text.replace('π', "pi")
        .replace(['−', '–'], "-")
        .replace(['×', '·'], "*")
        .replace('√', "sqrt ")
        .trim()
        .to_string()
}

/// Parses an angle as exact half-turns (`turns = rad / pi = deg / 180`).
/// Supports `deg`, `degrees`, `degree`, `°`, `rad`, `radians`, `radian`, and
/// bare expressions involving `pi` or `0`.
fn parse_angle_turns(text: &str) -> Result<(Rational, AngleUnit), StepError> {
    let s = normalize_text(text);
    let s = s.trim();
    if s.is_empty() {
        return Err(StepError::TrigForm);
    }
    let lower = s.to_ascii_lowercase();
    let (body, explicit_unit) = if let Some(b) = s.strip_suffix('°') {
        (b.trim(), Some(AngleUnit::Degrees))
    } else if let Some(b) = strip_ci_suffix(&lower, "degrees") {
        (s[..b.len()].trim(), Some(AngleUnit::Degrees))
    } else if let Some(b) = strip_ci_suffix(&lower, "degree") {
        (s[..b.len()].trim(), Some(AngleUnit::Degrees))
    } else if let Some(b) = strip_ci_suffix(&lower, "deg") {
        (s[..b.len()].trim(), Some(AngleUnit::Degrees))
    } else if let Some(b) = strip_ci_suffix(&lower, "radians") {
        (s[..b.len()].trim(), Some(AngleUnit::Radians))
    } else if let Some(b) = strip_ci_suffix(&lower, "radian") {
        (s[..b.len()].trim(), Some(AngleUnit::Radians))
    } else if let Some(b) = strip_ci_suffix(&lower, "rad") {
        (s[..b.len()].trim(), Some(AngleUnit::Radians))
    } else {
        (s, None)
    };
    let body = body.trim().trim_end_matches('*').trim();
    let expr = parse(body).map_err(|_| StepError::TrigForm)?;
    let (pi_coeff, const_part) = linear_in_pi(&expr)?;
    match explicit_unit {
        Some(AngleUnit::Degrees) => {
            if !pi_coeff.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            let turns = const_part
                .over(Rational::from_int(180))
                .ok_or(StepError::Overflow)?;
            Ok((turns, AngleUnit::Degrees))
        }
        Some(AngleUnit::Radians) => {
            if !const_part.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok((pi_coeff, AngleUnit::Radians))
        }
        None => {
            if !const_part.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok((pi_coeff, AngleUnit::Radians))
        }
    }
}

fn strip_ci_suffix<'a>(s: &'a str, suffix: &str) -> Option<&'a str> {
    if s.len() >= suffix.len()
        && s.is_char_boundary(s.len() - suffix.len())
        && s[s.len() - suffix.len()..].eq_ignore_ascii_case(suffix)
    {
        let prefix = &s[..s.len() - suffix.len()];
        if prefix.is_empty() || !prefix.as_bytes()[prefix.len() - 1].is_ascii_alphabetic() {
            return Some(prefix);
        }
    }
    None
}

/// Evaluates an `Expr` angle inside `sin(...)`/`cos(...)` to exact half-turns.
fn eval_angle_turns_expr(expr: &Expr) -> Result<Rational, StepError> {
    match expr {
        Expr::Angle(inner, AngleUnit::Degrees) => {
            let (pi_c, c) = linear_in_pi(inner)?;
            if !pi_c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            c.over(Rational::from_int(180)).ok_or(StepError::Overflow)
        }
        Expr::Angle(inner, AngleUnit::Radians) => {
            let (pi_c, c) = linear_in_pi(inner)?;
            if !c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok(pi_c)
        }
        _ => {
            let (pi_c, c) = linear_in_pi(expr)?;
            if !c.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            Ok(pi_c)
        }
    }
}

/// Decomposes an expression into `pi_coeff * pi + const_part`.
fn linear_in_pi(expr: &Expr) -> Result<(Rational, Rational), StepError> {
    match expr {
        Expr::Number(r) => Ok((Rational::ZERO, *r)),
        Expr::Pi => Ok((Rational::ONE, Rational::ZERO)),
        Expr::Neg(a) => {
            let (p, c) = linear_in_pi(a)?;
            Ok((
                p.negated().ok_or(StepError::Overflow)?,
                c.negated().ok_or(StepError::Overflow)?,
            ))
        }
        Expr::Add(a, b) => {
            let (pa, ca) = linear_in_pi(a)?;
            let (pb, cb) = linear_in_pi(b)?;
            Ok((
                pa.plus(pb).ok_or(StepError::Overflow)?,
                ca.plus(cb).ok_or(StepError::Overflow)?,
            ))
        }
        Expr::Sub(a, b) => {
            let (pa, ca) = linear_in_pi(a)?;
            let (pb, cb) = linear_in_pi(b)?;
            Ok((
                pa.minus(pb).ok_or(StepError::Overflow)?,
                ca.minus(cb).ok_or(StepError::Overflow)?,
            ))
        }
        Expr::Mul(a, b) => {
            let (pa, ca) = linear_in_pi(a)?;
            let (pb, cb) = linear_in_pi(b)?;
            if !pa.is_zero() && !pb.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            let p = pa
                .times(cb)
                .ok_or(StepError::Overflow)?
                .plus(pb.times(ca).ok_or(StepError::Overflow)?)
                .ok_or(StepError::Overflow)?;
            let c = ca.times(cb).ok_or(StepError::Overflow)?;
            Ok((p, c))
        }
        Expr::Div(a, b) => {
            let (pa, ca) = linear_in_pi(a)?;
            let (pb, cb) = linear_in_pi(b)?;
            if !pb.is_zero() {
                return Err(StepError::UnsupportedTrig);
            }
            if cb.is_zero() {
                return Err(StepError::Undefined);
            }
            Ok((
                pa.over(cb).ok_or(StepError::Overflow)?,
                ca.over(cb).ok_or(StepError::Overflow)?,
            ))
        }
        _ => Err(StepError::UnsupportedTrig),
    }
}

/// Checks if `s` looks like a degree <-> radian conversion line (for `is_claim`).
fn is_angle_conversion_shape(s: &str) -> bool {
    let Some((lhs, rhs)) = split_exact_equality(s) else {
        return false;
    };
    let lhs = lhs.trim();
    let rhs = rhs.trim();
    let has_deg = |t: &str| {
        let l = t.to_ascii_lowercase();
        t.contains('°') || l.contains("deg")
    };
    let has_rad = |t: &str| {
        let l = t.to_ascii_lowercase();
        has_word(&l, "rad") || has_word(&l, "radian") || has_word(&l, "radians")
    };
    let is_angle_side = |t: &str| parse_angle_turns(t).is_ok();
    ((has_deg(lhs) || has_rad(lhs)) && is_angle_side(lhs) && is_angle_side(rhs))
        || ((has_deg(rhs) || has_rad(rhs)) && is_angle_side(lhs) && is_angle_side(rhs))
}

fn check_angle_conversion(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let (lt, lu) = parse_angle_turns(lhs)?;
    let (rt, _) = parse_angle_turns(rhs)?;
    if lt == rt {
        return Ok(MethodCheck::Right);
    }
    let expected = match lu {
        AngleUnit::Degrees => TrigAngle {
            turns: lt,
            unit: AngleUnit::Radians,
        }
        .display(),
        AngleUnit::Radians => TrigAngle {
            turns: lt,
            unit: AngleUnit::Degrees,
        }
        .display(),
    };
    Ok(wrong(expected, rhs.trim()))
}

fn parse_pair_parens(s: &str) -> Result<(&str, &str), StepError> {
    let inner = strip_outer_delim(s, '(', ')').ok_or(StepError::TrigForm)?;
    let parts = split_top_level(inner, ',');
    if parts.len() != 2 {
        return Err(StepError::TrigForm);
    }
    Ok((parts[0], parts[1]))
}

/// `polar (r, theta) = (x, y)`
fn check_polar_to_rect(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let rest = strip_ci_prefix(lhs, "polar").ok_or(StepError::TrigForm)?;
    let (r_s, t_s) = parse_pair_parens(rest)?;
    let (x_s, y_s) = parse_pair_parens(rhs)?;
    let r = parse_alg(r_s)?;
    let (turns, _) = parse_angle_turns(t_s)?;
    let (sin_t, cos_t) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    let x_exp = r.mul(cos_t).ok_or(StepError::Overflow)?;
    let y_exp = r.mul(sin_t).ok_or(StepError::Overflow)?;
    let x_act = parse_alg(x_s)?;
    let y_act = parse_alg(y_s)?;
    if x_exp == x_act && y_exp == y_act {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(
            format!("({}, {})", x_exp.display(), y_exp.display()),
            format!("({}, {})", x_act.display(), y_act.display()),
        ))
    }
}

/// `rectangular (x, y) = (r, theta)` (accepts negative `r` and coterminal angles).
fn check_rect_to_polar(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let rest = strip_ci_prefix(lhs, "rectangular")
        .or_else(|| strip_ci_prefix(lhs, "rect"))
        .ok_or(StepError::TrigForm)?;
    let (x_s, y_s) = parse_pair_parens(rest)?;
    let (r_s, t_s) = parse_pair_parens(rhs)?;
    let x = parse_alg(x_s)?;
    let y = parse_alg(y_s)?;
    let r = parse_alg(r_s)?;
    let (turns, _) = parse_angle_turns(t_s)?;
    let (sin_t, cos_t) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    let x_from = r.mul(cos_t).ok_or(StepError::Overflow)?;
    let y_from = r.mul(sin_t).ok_or(StepError::Overflow)?;
    if x_from == x && y_from == y {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(
            format!("({}, {})", x.display(), y.display()),
            format!("({}, {})", x_from.display(), y_from.display()),
        ))
    }
}

/// Parses `a + bi` into `(re, im)` in exact `Algebraic`.
fn parse_complex_alg(text: &str) -> Result<(Algebraic, Algebraic), StepError> {
    let s = normalize_text(text).replace(' ', "");
    if s.is_empty() {
        return Err(StepError::TrigForm);
    }
    // Split at top-level `+` or `-` (after index 0).
    let mut terms: Vec<&str> = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'+' | b'-' if depth == 0 && i > start => {
                // Skip unary sign right after `^` or `*` or `/`.
                let prev = bytes[i - 1];
                if !matches!(prev, b'^' | b'*' | b'/') {
                    terms.push(&s[start..i]);
                    start = i;
                }
            }
            _ => {}
        }
    }
    terms.push(&s[start..]);

    let mut re = Algebraic::ZERO;
    let mut im = Algebraic::ZERO;
    for term in terms {
        let t = term.trim();
        if t.is_empty() {
            continue;
        }
        // Check if term contains imaginary unit `i`.
        if let Some(pos) = find_top_level_i(t) {
            let before = t[..pos].trim_end_matches('*');
            let after = t[pos + 1..].trim_start_matches('*');
            let coeff = match (before, after) {
                ("", "") | ("+", "") => Algebraic::ONE,
                ("-", "") => Algebraic::ONE.neg().ok_or(StepError::Overflow)?,
                (b, "") => parse_alg(b)?,
                ("", a) | ("+", a) => parse_alg(a)?,
                ("-", a) => parse_alg(a)?.neg().ok_or(StepError::Overflow)?,
                (b, a) => parse_alg(b)?.mul(parse_alg(a)?).ok_or(StepError::Overflow)?,
            };
            im = im.add(coeff).ok_or(StepError::Overflow)?;
        } else {
            let val = parse_alg(t)?;
            re = re.add(val).ok_or(StepError::Overflow)?;
        }
    }
    Ok((re, im))
}

fn find_top_level_i(t: &str) -> Option<usize> {
    let bytes = t.as_bytes();
    let mut depth = 0usize;
    let mut found = None;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'i' if depth == 0 => {
                let prev_alpha = i > 0 && bytes[i - 1].is_ascii_alphabetic();
                let next_alpha = i + 1 < bytes.len() && bytes[i + 1].is_ascii_alphabetic();
                if !prev_alpha && !next_alpha {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(i);
                }
            }
            _ => {}
        }
    }
    found
}

/// Parses polar complex form: `r*cis(t)`, `r cis(t)`, `cis(t)`, or `r(cos(t) + i*sin(t))`.
/// Returns `(r, turns)`.
fn parse_cis(text: &str) -> Result<(Algebraic, Rational), StepError> {
    let s = normalize_text(text);
    let s = s.trim();
    let lower = s.to_ascii_lowercase();
    if let Some(pos) = lower.find("cis(") {
        let r_part = s[..pos].trim().trim_end_matches('*').trim();
        let rest = &s[pos + 3..];
        let angle_str = strip_outer_delim(rest, '(', ')').ok_or(StepError::TrigForm)?;
        let r = if r_part.is_empty() {
            Algebraic::ONE
        } else {
            parse_alg(r_part)?
        };
        let (turns, _) = parse_angle_turns(angle_str)?;
        return Ok((r, turns));
    }
    // Form: `r*(cos(t) + i*sin(t))` or `r(cos(t) + i*sin(t))` or `cos(t) + i*sin(t)`.
    if lower.contains("cos(") && lower.contains("sin(") {
        let (r, inner) = if let Some(open) = trailing_paren_open(s) {
            let before = s[..open].trim().trim_end_matches('*').trim();
            if before.is_empty()
                || before.eq_ignore_ascii_case("cos")
                || before.eq_ignore_ascii_case("sin")
            {
                (Algebraic::ONE, s)
            } else {
                let inside = &s[open + 1..s.len() - 1];
                (parse_alg(before)?, inside)
            }
        } else {
            (Algebraic::ONE, s)
        };
        let inner_clean = inner.replace(' ', "");
        let lower_in = inner_clean.to_ascii_lowercase();
        let (cos_part, sin_part) = lower_in.split_once('+').ok_or(StepError::TrigForm)?;
        if !cos_part.starts_with("cos(") || !cos_part.ends_with(')') {
            return Err(StepError::TrigForm);
        }
        let cos_arg = &cos_part[4..cos_part.len() - 1];
        let sin_clean = sin_part
            .strip_prefix("i*")
            .or_else(|| sin_part.strip_prefix('i'))
            .or_else(|| sin_part.strip_suffix("*i"))
            .or_else(|| sin_part.strip_suffix('i'))
            .ok_or(StepError::TrigForm)?;
        if !sin_clean.starts_with("sin(") || !sin_clean.ends_with(')') {
            return Err(StepError::TrigForm);
        }
        let sin_arg = &sin_clean[4..sin_clean.len() - 1];
        let (t1, _) = parse_angle_turns(cos_arg)?;
        let (t2, _) = parse_angle_turns(sin_arg)?;
        if t1 != t2 {
            return Err(StepError::UnsupportedTrig);
        }
        return Ok((r, t1));
    }
    Err(StepError::TrigForm)
}

fn trailing_paren_open(s: &str) -> Option<usize> {
    if !s.ends_with(')') {
        return None;
    }
    let mut depth = 0usize;
    for (i, ch) in s.char_indices().rev() {
        match ch {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Evaluates `text` to `(value_squared, is_positive)` for exact lengths like `sqrt(13)`.
fn parse_length_sq(text: &str) -> Result<(Algebraic, bool), StepError> {
    if let Ok(v) = parse_alg(text) {
        let sq = v.mul(v).ok_or(StepError::Overflow)?;
        let pos = alg_pos(v).ok_or(StepError::Overflow)?;
        return Ok((sq, pos));
    }
    let norm = normalize_text(text);
    let expr = parse(&norm).map_err(|_| StepError::TrigForm)?;
    if let Expr::Sqrt(inner) = expr {
        let v = eval_alg(&inner)?;
        let pos = alg_pos(v).ok_or(StepError::Overflow)?;
        return Ok((v, pos));
    }
    Err(StepError::UnsupportedTrig)
}

fn format_complex(re: Algebraic, im: Algebraic) -> String {
    match (re.is_zero(), im.is_zero()) {
        (true, true) => "0".into(),
        (false, true) => re.display(),
        (true, false) => {
            if im == Algebraic::ONE {
                "i".into()
            } else if im == Algebraic::ONE.neg().unwrap() {
                "-i".into()
            } else {
                format!("{}i", im.display())
            }
        }
        (false, false) => {
            let im_neg = im.rational().is_some_and(|r| r.numer() < 0);
            if im_neg {
                let pos = im.neg().unwrap_or(im);
                let tail = if pos == Algebraic::ONE {
                    "i".into()
                } else {
                    format!("{}i", pos.display())
                };
                format!("{} - {tail}", re.display())
            } else {
                let tail = if im == Algebraic::ONE {
                    "i".into()
                } else {
                    format!("{}i", im.display())
                };
                format!("{} + {tail}", re.display())
            }
        }
    }
}

/// Checks `r >= 0` for exact `Algebraic` in `Q(sqrt(2), sqrt(3))`.
fn alg_nonneg(val: Algebraic) -> Option<bool> {
    val.sign().map(|ord| ord != Ordering::Less)
}

/// `polar form of a + bi = r cis(theta)`
fn check_polar_form(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let z_str = strip_ci_prefix(lhs, "polar form of").ok_or(StepError::TrigForm)?;
    let (re, im) = parse_complex_alg(z_str)?;
    let (r, turns) = parse_cis(rhs)?;
    let nonneg = alg_nonneg(r).ok_or(StepError::UnsupportedTrig)?;
    if !nonneg {
        return Err(StepError::UnsupportedTrig);
    }
    let (sin_t, cos_t) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    let re_from = r.mul(cos_t).ok_or(StepError::Overflow)?;
    let im_from = r.mul(sin_t).ok_or(StepError::Overflow)?;
    if re_from == re && im_from == im {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(
            format_complex(re, im),
            format_complex(re_from, im_from),
        ))
    }
}

/// `demoivre (r*cis(theta))^n = R*cis(phi)` or `= a + bi`
fn check_demoivre(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let body = strip_ci_prefix(lhs, "demoivre")
        .or_else(|| strip_ci_prefix(lhs, "de moivre"))
        .ok_or(StepError::TrigForm)?;
    let (base_part, exp_part) = body.rsplit_once('^').ok_or(StepError::TrigForm)?;
    let base_inner = strip_outer_delim(base_part.trim(), '(', ')').ok_or(StepError::TrigForm)?;
    let n_str = strip_outer_delim(exp_part.trim(), '(', ')').unwrap_or(exp_part.trim());
    let n: i32 = n_str.parse().map_err(|_| StepError::TrigForm)?;
    if !(-MAX_DEMOIVRE_EXP..=MAX_DEMOIVRE_EXP).contains(&n) {
        return Err(StepError::Overflow);
    }
    let (r, turns) = parse_cis(base_inner)?;
    if r.is_zero() && n <= 0 {
        return Err(StepError::Undefined);
    }
    let r_n = r.pow(n).ok_or(StepError::Overflow)?;
    let total_turns = turns
        .times(Rational::from_int(i128::from(n)))
        .ok_or(StepError::Overflow)?;
    let (sin_nt, cos_nt) = special_sin_cos(total_turns).ok_or(StepError::UnsupportedTrig)?;
    let exp_re = r_n.mul(cos_nt).ok_or(StepError::Overflow)?;
    let exp_im = r_n.mul(sin_nt).ok_or(StepError::Overflow)?;

    if let Ok((r_rhs, t_rhs)) = parse_cis(rhs) {
        let (sin_r, cos_r) = special_sin_cos(t_rhs).ok_or(StepError::UnsupportedTrig)?;
        let act_re = r_rhs.mul(cos_r).ok_or(StepError::Overflow)?;
        let act_im = r_rhs.mul(sin_r).ok_or(StepError::Overflow)?;
        if exp_re == act_re && exp_im == act_im {
            return Ok(MethodCheck::Right);
        }
        return Ok(wrong(
            format_complex(exp_re, exp_im),
            format_complex(act_re, act_im),
        ));
    }
    let (act_re, act_im) = parse_complex_alg(rhs)?;
    if exp_re == act_re && exp_im == act_im {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(
            format_complex(exp_re, exp_im),
            format_complex(act_re, act_im),
        ))
    }
}

/// Parses key=value assignments such as `a=4, A=pi/6, B=pi/2`.
fn parse_kv_map(s: &str) -> Result<Vec<(String, String)>, StepError> {
    let mut out = Vec::new();
    for item in split_top_level(s, ',') {
        let (k, v) = item.split_once('=').ok_or(StepError::TrigForm)?;
        let k = k.trim();
        let v = v.trim();
        if k.is_empty() || v.is_empty() {
            return Err(StepError::TrigForm);
        }
        out.push((k.to_string(), v.to_string()));
    }
    if out.is_empty() {
        return Err(StepError::TrigForm);
    }
    Ok(out)
}

fn find_kv<'a>(map: &'a [(String, String)], key: &str) -> Option<&'a str> {
    map.iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v.as_str())
}

fn alg_pos(val: Algebraic) -> Option<bool> {
    val.sign().map(|ord| ord == Ordering::Greater)
}

fn has_duplicate_keys(map: &[(String, String)]) -> bool {
    for i in 0..map.len() {
        for j in (i + 1)..map.len() {
            if map[i].0 == map[j].0 {
                return true;
            }
        }
    }
    false
}

fn angle_in_triangle(turns: Rational) -> bool {
    turns.numer() > 0 && turns.numer() < turns.denom()
}

/// `law of sines a=4, A=pi/6, B=pi/2 -> b=8`
fn check_law_of_sines(s: &str) -> Result<MethodCheck, StepError> {
    let rest = strip_ci_prefix(s, "law of sines").ok_or(StepError::TrigForm)?;
    let (givens_s, claim_s) = split_arrow(rest).ok_or(StepError::TrigForm)?;
    let givens = parse_kv_map(givens_s)?;
    let claim_kv = parse_kv_map(claim_s)?;
    if has_duplicate_keys(&givens) || has_duplicate_keys(&claim_kv) {
        return Err(StepError::TrigForm);
    }
    let valid_key = |k: &str| matches!(k, "a" | "b" | "c" | "A" | "B" | "C");
    if !givens.iter().all(|(k, _)| valid_key(k)) || !claim_kv.iter().all(|(k, _)| valid_key(k)) {
        return Err(StepError::TrigForm);
    }
    // If a claimed key was already given, both values must agree.
    for (ck, cv) in &claim_kv {
        if let Some(gv) = find_kv(&givens, ck) {
            if matches!(ck.as_str(), "a" | "b" | "c") {
                let a = parse_alg(gv)?;
                let b = parse_alg(cv)?;
                if a != b {
                    return Ok(wrong(format!("{ck} = {}", a.display()), format!("{ck} = {}", b.display())));
                }
            } else {
                let (ta, _) = parse_angle_turns(gv)?;
                let (tb, _) = parse_angle_turns(cv)?;
                if ta != tb {
                    return Ok(wrong(
                        format!("{ck} = {}", TrigAngle { turns: ta, unit: AngleUnit::Radians }.display()),
                        format!("{ck} = {}", TrigAngle { turns: tb, unit: AngleUnit::Radians }.display()),
                    ));
                }
            }
        }
    }
    let mut map = givens;
    for (ck, cv) in &claim_kv {
        if find_kv(&map, ck).is_none() {
            map.push((ck.clone(), cv.clone()));
        }
    }

    let pairs = [("a", "A"), ("b", "B"), ("c", "C")];
    let mut complete: Vec<(&str, &str, Algebraic, Rational)> = Vec::new();
    let mut angles_sum = Rational::ZERO;
    let mut angle_count = 0usize;
    for &(side_k, ang_k) in &pairs {
        let side = find_kv(&map, side_k).map(parse_alg).transpose()?;
        let ang = find_kv(&map, ang_k).map(parse_angle_turns).transpose()?;
        if let Some(sv) = side {
            if !alg_pos(sv).ok_or(StepError::Overflow)? {
                return Ok(wrong("positive side length", format!("{side_k} = {}", sv.display())));
            }
        }
        if let Some((t, _)) = ang {
            if !angle_in_triangle(t) {
                return Ok(wrong(
                    "triangle angle between 0 and pi",
                    format!("{ang_k} = {}", TrigAngle { turns: t, unit: AngleUnit::Radians }.display()),
                ));
            }
            angles_sum = angles_sum.plus(t).ok_or(StepError::Overflow)?;
            angle_count += 1;
        }
        if let (Some(sv), Some((t, _))) = (side, ang) {
            complete.push((side_k, ang_k, sv, t));
        }
    }
    if angle_count == 2 && angles_sum.numer() >= angles_sum.denom() {
        return Ok(wrong(
            "angles summing to less than pi",
            TrigAngle {
                turns: angles_sum,
                unit: AngleUnit::Radians,
            }
            .display(),
        ));
    }
    if angle_count == 3 && angles_sum != Rational::ONE {
        return Ok(wrong(
            "angles summing to pi",
            TrigAngle {
                turns: angles_sum,
                unit: AngleUnit::Radians,
            }
            .display(),
        ));
    }
    if complete.len() < 2 {
        return Err(StepError::UnsupportedTrig);
    }
    // Every key in the claim must be checked by a complete law-of-sines pair
    // (or by the 3-angle sum when all three angles are present).
    for (ck, _) in &claim_kv {
        let in_pair = complete.iter().any(|(sk, ak, _, _)| *sk == ck || *ak == ck);
        let in_three_angles = angle_count == 3 && matches!(ck.as_str(), "A" | "B" | "C");
        if !in_pair && !in_three_angles {
            return Err(StepError::UnsupportedTrig);
        }
    }
    for i in 0..complete.len() {
        for j in (i + 1)..complete.len() {
            let (s1, _, v1, t1) = complete[i];
            let (s2, _, v2, t2) = complete[j];
            let (sin1, _) = special_sin_cos(t1).ok_or(StepError::UnsupportedTrig)?;
            let (sin2, _) = special_sin_cos(t2).ok_or(StepError::UnsupportedTrig)?;
            let lhs = v1.mul(sin2).ok_or(StepError::Overflow)?;
            let rhs = v2.mul(sin1).ok_or(StepError::Overflow)?;
            if lhs != rhs {
                let expected = v1.mul(sin2).and_then(|n| n.div(sin1)).ok_or(StepError::Overflow)?;
                return Ok(wrong(
                    format!("{s2} = {}", expected.display()),
                    format!("{s2} = {}", v2.display()),
                ));
            }
            let _ = s1;
        }
    }
    Ok(MethodCheck::Right)
}

/// `law of cosines a=3, b=4, C=pi/3 -> c=sqrt(13)` or `a=5, b=6, c=7 -> cos(C)=1/5`
fn check_law_of_cosines(s: &str) -> Result<MethodCheck, StepError> {
    let rest = strip_ci_prefix(s, "law of cosines").ok_or(StepError::TrigForm)?;
    let (givens_s, claim_s) = split_arrow(rest).ok_or(StepError::TrigForm)?;
    let givens = parse_kv_map(givens_s)?;
    let claim_kv = parse_kv_map(claim_s)?;
    if has_duplicate_keys(&givens) || has_duplicate_keys(&claim_kv) {
        return Err(StepError::TrigForm);
    }
    let valid_key = |k: &str| {
        matches!(
            k,
            "a" | "b" | "c" | "A" | "B" | "C" | "cos(A)" | "cos(B)" | "cos(C)"
        )
    };
    if !givens.iter().all(|(k, _)| valid_key(k)) || !claim_kv.iter().all(|(k, _)| valid_key(k)) {
        return Err(StepError::TrigForm);
    }
    // If a claimed key was already given, both values must agree.
    for (ck, cv) in &claim_kv {
        if let Some(gv) = find_kv(&givens, ck) {
            if matches!(ck.as_str(), "a" | "b" | "c") {
                let (ga, g_pos) = parse_length_sq(gv)?;
                let (ca, c_pos) = parse_length_sq(cv)?;
                if !g_pos || !c_pos || ga != ca {
                    return Ok(wrong(format!("{ck} = {gv}"), format!("{ck} = {cv}")));
                }
            } else if matches!(ck.as_str(), "A" | "B" | "C") {
                let (ta, _) = parse_angle_turns(gv)?;
                let (tb, _) = parse_angle_turns(cv)?;
                if ta != tb {
                    return Ok(wrong(format!("{ck} = {gv}"), format!("{ck} = {cv}")));
                }
            } else {
                let a = parse_alg(gv)?;
                let b = parse_alg(cv)?;
                if a != b {
                    return Ok(wrong(format!("{ck} = {}", a.display()), format!("{ck} = {}", b.display())));
                }
            }
        }
    }
    let mut map = givens;
    for (ck, cv) in &claim_kv {
        if find_kv(&map, ck).is_none() {
            map.push((ck.clone(), cv.clone()));
        }
    }

    let triples = [
        ("a", "b", "c", "C"),
        ("b", "c", "a", "A"),
        ("c", "a", "b", "B"),
    ];
    for (k1, k2, ko, ka) in triples {
        let (Some(s1), Some(s2), Some(so)) =
            (find_kv(&map, k1), find_kv(&map, k2), find_kv(&map, ko))
        else {
            continue;
        };
        let cos_key = format!("cos({ka})");
        let (a_sq, a_pos) = parse_length_sq(s1)?;
        let (b_sq, b_pos) = parse_length_sq(s2)?;
        let (c_sq_claimed, c_pos) = parse_length_sq(so)?;
        if !a_pos || !b_pos || !c_pos {
            return Ok(wrong("positive side lengths", claim_s.trim()));
        }
        let two = Algebraic::from_rat(Rational::from_int(2));
        let ab_sq = a_sq.mul(b_sq).ok_or(StepError::Overflow)?;
        let ab_opt = parse_alg(s1)
            .ok()
            .zip(parse_alg(s2).ok())
            .and_then(|(av, bv)| av.mul(bv))
            .or_else(|| ab_sq.rational().and_then(Algebraic::sqrt_rational));

        if let Some(cos_s) = find_kv(&map, &cos_key) {
            if !claim_kv
                .iter()
                .all(|(ck, _)| ck == k1 || ck == k2 || ck == ko || ck == &cos_key)
            {
                return Err(StepError::UnsupportedTrig);
            }
            let ab = ab_opt.ok_or(StepError::UnsupportedTrig)?;
            let rhs_num = a_sq.add(b_sq).and_then(|xy| xy.sub(c_sq_claimed)).ok_or(StepError::Overflow)?;
            let denom = two.mul(ab).ok_or(StepError::Overflow)?;
            let cos_actual = rhs_num.div(denom).ok_or(StepError::Overflow)?;
            let cos_claimed = parse_alg(cos_s)?;
            // Exact strict triangle inequality for all algebraic positive sides:
            // -1 < cos(angle) < 1  <=>  1 - cos(angle)^2 > 0.
            let one_minus_sq = Algebraic::ONE
                .sub(cos_actual.mul(cos_actual).ok_or(StepError::Overflow)?)
                .ok_or(StepError::Overflow)?;
            if !alg_pos(one_minus_sq).ok_or(StepError::Overflow)? {
                return Ok(wrong("valid triangle sides", claim_s.trim()));
            }
            return if cos_actual == cos_claimed {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(
                    format!("{cos_key} = {}", cos_actual.display()),
                    format!("{cos_key} = {}", cos_claimed.display()),
                ))
            };
        }

        if let Some(ang_s) = find_kv(&map, ka) {
            if !claim_kv
                .iter()
                .all(|(ck, _)| ck == k1 || ck == k2 || ck == ko || ck == ka)
            {
                return Err(StepError::UnsupportedTrig);
            }
            let ab = ab_opt.ok_or(StepError::UnsupportedTrig)?;
            let (t, _) = parse_angle_turns(ang_s)?;
            if !angle_in_triangle(t) {
                return Ok(wrong("triangle angle between 0 and pi", ang_s));
            }
            let (_, cos_t) = special_sin_cos(t).ok_or(StepError::UnsupportedTrig)?;
            let c_sq_expected = a_sq
                .add(b_sq)
                .and_then(|xy| two.mul(ab).and_then(|d| d.mul(cos_t)).and_then(|d| xy.sub(d)))
                .ok_or(StepError::Overflow)?;
            return if c_sq_expected == c_sq_claimed {
                Ok(MethodCheck::Right)
            } else {
                let exp_text = c_sq_expected
                    .rational()
                    .and_then(Algebraic::sqrt_rational)
                    .map(|v| format!("{ko} = {}", v.display()))
                    .unwrap_or_else(|| format!("{ko}^2 = {}", c_sq_expected.display()));
                Ok(wrong(exp_text, format!("{ko} = {}", so.trim())))
            };
        }
    }
    Err(StepError::UnsupportedTrig)
}

/// `triangle area a=6, b=8, C=pi/6 -> 12`
fn check_triangle_area(s: &str) -> Result<MethodCheck, StepError> {
    let rest = strip_ci_prefix(s, "triangle area").ok_or(StepError::TrigForm)?;
    let (givens_s, claim_s) = split_arrow(rest).ok_or(StepError::TrigForm)?;
    let map = parse_kv_map(givens_s)?;
    // This formula supports exactly two sides and their included angle.
    // Additional givens cannot be ignored; they may contradict the triangle.
    if map.len() != 3
        || has_duplicate_keys(&map)
        || !map
            .iter()
            .all(|(k, _)| matches!(k.as_str(), "a" | "b" | "c" | "A" | "B" | "C"))
    {
        return Err(StepError::TrigForm);
    }
    let claimed = parse_alg(claim_s)?;
    let triples = [
        ("a", "b", "C"),
        ("b", "c", "A"),
        ("c", "a", "B"),
    ];
    for (k1, k2, ka) in triples {
        if let (Some(s1), Some(s2), Some(ang_s)) =
            (find_kv(&map, k1), find_kv(&map, k2), find_kv(&map, ka))
        {
            let a = parse_alg(s1)?;
            let b = parse_alg(s2)?;
            if !alg_pos(a).ok_or(StepError::Overflow)? || !alg_pos(b).ok_or(StepError::Overflow)? {
                return Ok(wrong("positive side lengths", claim_s.trim()));
            }
            let (t, _) = parse_angle_turns(ang_s)?;
            if !angle_in_triangle(t) {
                return Ok(wrong("triangle angle between 0 and pi", ang_s));
            }
            let (sin_t, _) = special_sin_cos(t).ok_or(StepError::UnsupportedTrig)?;
            let half = Algebraic::from_rat(Rational::new(1, 2).unwrap());
            let actual = half
                .mul(a)
                .and_then(|x| x.mul(b))
                .and_then(|x| x.mul(sin_t))
                .ok_or(StepError::Overflow)?;
            return if actual == claimed {
                Ok(MethodCheck::Right)
            } else {
                Ok(wrong(actual.display(), claimed.display()))
            };
        }
    }
    Err(StepError::UnsupportedTrig)
}

/// `heron a=3, b=4, c=5 -> 6`
fn check_heron(s: &str) -> Result<MethodCheck, StepError> {
    let rest = strip_ci_prefix(s, "heron").ok_or(StepError::TrigForm)?;
    let (givens_s, claim_s) = split_arrow(rest).ok_or(StepError::TrigForm)?;
    let map = parse_kv_map(givens_s)?;
    if has_duplicate_keys(&map) || !map.iter().all(|(k, _)| matches!(k.as_str(), "a" | "b" | "c"))
    {
        return Err(StepError::TrigForm);
    }
    let a = parse_alg(find_kv(&map, "a").ok_or(StepError::TrigForm)?)?
        .rational()
        .ok_or(StepError::UnsupportedTrig)?;
    let b = parse_alg(find_kv(&map, "b").ok_or(StepError::TrigForm)?)?
        .rational()
        .ok_or(StepError::UnsupportedTrig)?;
    let c = parse_alg(find_kv(&map, "c").ok_or(StepError::TrigForm)?)?
        .rational()
        .ok_or(StepError::UnsupportedTrig)?;
    let claimed = parse_alg(claim_s)?;
    if a.numer() <= 0 || b.numer() <= 0 || c.numer() <= 0 {
        return Ok(wrong("positive side lengths", claim_s.trim()));
    }
    let ab = a.plus(b).ok_or(StepError::Overflow)?;
    let ac = a.plus(c).ok_or(StepError::Overflow)?;
    let bc = b.plus(c).ok_or(StepError::Overflow)?;
    let ok_tri = compare(ab, c).ok() == Some(Ordering::Greater)
        && compare(ac, b).ok() == Some(Ordering::Greater)
        && compare(bc, a).ok() == Some(Ordering::Greater);
    if !ok_tri {
        return Ok(wrong("valid triangle sides", claim_s.trim()));
    }
    // 16 * Area^2 = (a+b+c)(-a+b+c)(a-b+c)(a+b-c)
    let p0 = ab.plus(c).ok_or(StepError::Overflow)?;
    let p1 = bc.minus(a).ok_or(StepError::Overflow)?;
    let p2 = ac.minus(b).ok_or(StepError::Overflow)?;
    let p3 = ab.minus(c).ok_or(StepError::Overflow)?;
    let area_sq = p0
        .times(p1)
        .and_then(|x| x.times(p2))
        .and_then(|x| x.times(p3))
        .and_then(|x| x.over(Rational::from_int(16)))
        .ok_or(StepError::Overflow)?;
    let claimed_sq = claimed.mul(claimed).ok_or(StepError::Overflow)?;
    let nonneg = alg_nonneg(claimed).ok_or(StepError::UnsupportedTrig)?;
    if nonneg && claimed_sq == Algebraic::from_rat(area_sq) {
        Ok(MethodCheck::Right)
    } else {
        let exp = Algebraic::sqrt_rational(area_sq)
            .map(|v| v.display())
            .unwrap_or_else(|| format!("sqrt({})", rational_text(area_sq)));
        Ok(wrong(exp, claimed.display()))
    }
}

/// Parses a vector `[a, b, ...]` or `(a, b, ...)` of exact `Algebraic` entries (up to 5).
fn parse_alg_vec(text: &str) -> Result<Vec<Algebraic>, StepError> {
    let inner = strip_outer_delim(text, '[', ']')
        .or_else(|| strip_outer_delim(text, '(', ')'))
        .ok_or(StepError::TrigForm)?;
    let parts = split_top_level(inner, ',');
    if parts.is_empty() || parts.len() > 5 {
        return Err(StepError::UnsupportedTrig);
    }
    parts.into_iter().map(parse_alg).collect()
}

fn format_vec(v: &[Algebraic]) -> String {
    let parts: Vec<String> = v.iter().map(|c| c.display()).collect();
    format!("[{}]", parts.join(", "))
}

fn dot_alg(u: &[Algebraic], v: &[Algebraic]) -> Result<Algebraic, StepError> {
    if u.len() != v.len() {
        return Err(StepError::UnsupportedTrig);
    }
    let mut sum = Algebraic::ZERO;
    for (a, b) in u.iter().zip(v.iter()) {
        let p = a.mul(*b).ok_or(StepError::Overflow)?;
        sum = sum.add(p).ok_or(StepError::Overflow)?;
    }
    Ok(sum)
}

/// `unit([3, 4]) = [3/5, 4/5]`
fn check_unit_vector(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let rest = strip_ci_prefix(lhs, "unit").ok_or(StepError::TrigForm)?;
    let inner = strip_outer_delim(rest, '(', ')').ok_or(StepError::TrigForm)?;
    let u = parse_alg_vec(inner)?;
    let w = parse_alg_vec(rhs)?;
    if u.len() != w.len() {
        return Err(StepError::UnsupportedTrig);
    }
    let u_sq = dot_alg(&u, &u)?;
    if u_sq.is_zero() {
        return Err(StepError::Undefined);
    }
    let w_sq = dot_alg(&w, &w)?;
    let uv = dot_alg(&u, &w)?;
    // Exact necessary & sufficient conditions for w = u / |u|:
    // 1. |w|^2 == 1
    // 2. u . w > 0
    // 3. w_i * |u| has same square as u_i and w is parallel to u: u_i * w_j == u_j * w_i
    let mut parallel = true;
    for i in 0..u.len() {
        for j in (i + 1)..u.len() {
            let l = u[i].mul(w[j]).ok_or(StepError::Overflow)?;
            let r = u[j].mul(w[i]).ok_or(StepError::Overflow)?;
            if l != r {
                parallel = false;
            }
        }
    }
    let same_dir = alg_pos(uv).ok_or(StepError::Overflow)?;
    if w_sq == Algebraic::ONE && parallel && same_dir {
        Ok(MethodCheck::Right)
    } else {
        let exp = u_sq
            .rational()
            .and_then(Algebraic::sqrt_rational)
            .and_then(|norm| {
                u.iter()
                    .map(|c| c.div(norm))
                    .collect::<Option<Vec<_>>>()
            })
            .map(|v| format_vec(&v))
            .unwrap_or_else(|| "a unit vector in the direction of u".into());
        Ok(wrong(exp, format_vec(&w)))
    }
}

/// `proj([3, 4], [1, 0]) = [3, 0]`
fn check_proj_vector(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let rest = strip_ci_prefix(lhs, "proj").ok_or(StepError::TrigForm)?;
    let inner = strip_outer_delim(rest, '(', ')').ok_or(StepError::TrigForm)?;
    let args = split_top_level(inner, ',');
    if args.len() != 2 {
        return Err(StepError::TrigForm);
    }
    let u = parse_alg_vec(args[0])?;
    let v = parse_alg_vec(args[1])?;
    let claimed = parse_alg_vec(rhs)?;
    if u.len() != v.len() || u.len() != claimed.len() {
        return Err(StepError::UnsupportedTrig);
    }
    let vv = dot_alg(&v, &v)?;
    if vv.is_zero() {
        return Err(StepError::Undefined);
    }
    let scale = dot_alg(&u, &v)?.div(vv).ok_or(StepError::Overflow)?;
    let expected: Vec<Algebraic> = v
        .iter()
        .map(|c| c.mul(scale).ok_or(StepError::Overflow))
        .collect::<Result<_, _>>()?;
    if expected == claimed {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(format_vec(&expected), format_vec(&claimed)))
    }
}

fn parse_bool_claim(s: &str) -> Result<Option<bool>, StepError> {
    if let Some((lhs, rhs)) = split_exact_equality(s) {
        let b = match rhs.trim().to_ascii_lowercase().as_str() {
            "true" | "yes" => true,
            "false" | "no" => false,
            _ => return Err(StepError::TrigForm),
        };
        let _ = lhs;
        Ok(Some(b))
    } else {
        Ok(None)
    }
}

/// `orthogonal([1, 2], [-2, 1])` or `= true` / `= false`
fn check_orthogonal(s: &str) -> Result<MethodCheck, StepError> {
    let claimed = parse_bool_claim(s)?.unwrap_or(true);
    let lhs = split_exact_equality(s).map_or(s, |(l, _)| l);
    let rest = strip_ci_prefix(lhs, "orthogonal").ok_or(StepError::TrigForm)?;
    let inner = strip_outer_delim(rest, '(', ')').ok_or(StepError::TrigForm)?;
    let args = split_top_level(inner, ',');
    if args.len() != 2 {
        return Err(StepError::TrigForm);
    }
    let u = parse_alg_vec(args[0])?;
    let v = parse_alg_vec(args[1])?;
    let actual = dot_alg(&u, &v)?.is_zero();
    if actual == claimed {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(actual.to_string(), claimed.to_string()))
    }
}

/// `parallel([1, 2], [3, 6])` or `= true` / `= false`
fn check_parallel(s: &str) -> Result<MethodCheck, StepError> {
    let claimed = parse_bool_claim(s)?.unwrap_or(true);
    let lhs = split_exact_equality(s).map_or(s, |(l, _)| l);
    let rest = strip_ci_prefix(lhs, "parallel").ok_or(StepError::TrigForm)?;
    let inner = strip_outer_delim(rest, '(', ')').ok_or(StepError::TrigForm)?;
    let args = split_top_level(inner, ',');
    if args.len() != 2 {
        return Err(StepError::TrigForm);
    }
    let u = parse_alg_vec(args[0])?;
    let v = parse_alg_vec(args[1])?;
    if u.len() != v.len() {
        return Err(StepError::UnsupportedTrig);
    }
    if dot_alg(&u, &u)?.is_zero() || dot_alg(&v, &v)?.is_zero() {
        return Err(StepError::UnsupportedTrig);
    }
    let mut actual = true;
    for i in 0..u.len() {
        for j in (i + 1)..u.len() {
            let l = u[i].mul(v[j]).ok_or(StepError::Overflow)?;
            let r = u[j].mul(v[i]).ok_or(StepError::Overflow)?;
            if l != r {
                actual = false;
            }
        }
    }
    if actual == claimed {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(actual.to_string(), claimed.to_string()))
    }
}

/// `angle between [1, 0] and [0, 1] = pi/2`
fn check_angle_between(s: &str) -> Result<MethodCheck, StepError> {
    let (lhs, rhs) = split_exact_equality(s).ok_or(StepError::TrigForm)?;
    let rest = strip_ci_prefix(lhs, "angle between").ok_or(StepError::TrigForm)?;
    let lower = rest.to_ascii_lowercase();
    let idx = lower.find(" and ").ok_or(StepError::TrigForm)?;
    let u = parse_alg_vec(rest[..idx].trim())?;
    let v = parse_alg_vec(rest[idx + 5..].trim())?;
    let uu = dot_alg(&u, &u)?;
    let vv = dot_alg(&v, &v)?;
    if uu.is_zero() || vv.is_zero() {
        return Err(StepError::Undefined);
    }
    let uv = dot_alg(&u, &v)?;
    let (turns, unit) = parse_angle_turns(rhs)?;
    if turns.numer() < 0 || turns.numer() > turns.denom() {
        return Ok(wrong("an angle between 0 and pi", rhs.trim()));
    }
    let (_, cos_t) = special_sin_cos(turns).ok_or(StepError::UnsupportedTrig)?;
    let lhs_sq = uv.mul(uv).ok_or(StepError::Overflow)?;
    let rhs_sq = uu
        .mul(vv)
        .and_then(|x| x.mul(cos_t))
        .and_then(|x| x.mul(cos_t))
        .ok_or(StepError::Overflow)?;
    let s_uv = uv.sign().ok_or(StepError::Overflow)?;
    let s_cos = cos_t.sign().ok_or(StepError::Overflow)?;
    let sign_match = s_uv == s_cos;
    if sign_match && lhs_sq == rhs_sq {
        Ok(MethodCheck::Right)
    } else {
        let _ = unit;
        Ok(wrong(
            format!("cos(theta) = {}", cos_t.display()),
            format!("angle {} does not satisfy u·v = |u||v|cos(theta)", rhs.trim()),
        ))
    }
}

/// Exact bivariate polynomial over `Q`, bounded by `MAX_DEG` in total degree.
/// Terms are stored as `(deg_x, deg_y) -> coeff`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly2 {
    terms: std::collections::BTreeMap<(usize, usize), Rational>,
}

impl Poly2 {
    fn zero() -> Self {
        Self {
            terms: std::collections::BTreeMap::new(),
        }
    }

    fn constant(r: Rational) -> Self {
        let mut p = Self::zero();
        if !r.is_zero() {
            p.terms.insert((0, 0), r);
        }
        p
    }

    fn var_x() -> Self {
        let mut p = Self::zero();
        p.terms.insert((1, 0), Rational::ONE);
        p
    }

    fn var_y() -> Self {
        let mut p = Self::zero();
        p.terms.insert((0, 1), Rational::ONE);
        p
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn add_term(&mut self, dx: usize, dy: usize, c: Rational) -> Result<(), StepError> {
        if dx + dy > MAX_DEG {
            return Err(StepError::Overflow);
        }
        if c.is_zero() {
            return Ok(());
        }
        let next = self
            .terms
            .get(&(dx, dy))
            .copied()
            .unwrap_or(Rational::ZERO)
            .plus(c)
            .ok_or(StepError::Overflow)?;
        if next.is_zero() {
            self.terms.remove(&(dx, dy));
        } else {
            self.terms.insert((dx, dy), next);
        }
        Ok(())
    }

    fn add(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (&(dx, dy), &c) in &other.terms {
            out.add_term(dx, dy, c)?;
        }
        Ok(out)
    }

    fn sub(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = self.clone();
        for (&(dx, dy), &c) in &other.terms {
            out.add_term(dx, dy, c.negated().ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn neg(&self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (&(dx, dy), &c) in &self.terms {
            out.add_term(dx, dy, c.negated().ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn mul(&self, other: &Self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (&(ax, ay), &ac) in &self.terms {
            for (&(bx, by), &bc) in &other.terms {
                out.add_term(ax + bx, ay + by, ac.times(bc).ok_or(StepError::Overflow)?)?;
            }
        }
        Ok(out)
    }

    fn pow(&self, exp: usize) -> Result<Self, StepError> {
        let mut out = Self::constant(Rational::ONE);
        for _ in 0..exp {
            out = out.mul(self)?;
        }
        Ok(out)
    }

    fn scale(&self, k: Rational) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (&(dx, dy), &c) in &self.terms {
            out.add_term(dx, dy, c.times(k).ok_or(StepError::Overflow)?)?;
        }
        Ok(out)
    }

    fn coeff(&self, dx: usize, dy: usize) -> Rational {
        self.terms.get(&(dx, dy)).copied().unwrap_or(Rational::ZERO)
    }

    fn eval(&self, x: Rational, y: Rational) -> Option<Rational> {
        let mut sum = Rational::ZERO;
        for (&(dx, dy), &c) in &self.terms {
            let term = c.times(x.pow(dx as i32)?)?.times(y.pow(dy as i32)?)?;
            sum = sum.plus(term)?;
        }
        Some(sum)
    }

    fn total_degree(&self) -> usize {
        self.terms.keys().map(|(dx, dy)| dx + dy).max().unwrap_or(0)
    }

    fn substitute(&self, px: &Self, py: &Self) -> Result<Self, StepError> {
        let mut out = Self::zero();
        for (&(dx, dy), &c) in &self.terms {
            let term = px.pow(dx)?.mul(&py.pow(dy)?)?.scale(c)?;
            out = out.add(&term)?;
        }
        Ok(out)
    }
}

/// Minimal recursive-descent parser for exact rational polynomials in two named vars.
struct P2Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    v1: u8,
    v2: u8,
    depth: usize,
}

const MAX_P2_DEPTH: usize = 64;

impl<'a> P2Parser<'a> {
    fn new(text: &'a str, v1: char, v2: char) -> Self {
        Self {
            bytes: text.as_bytes(),
            pos: 0,
            v1: v1 as u8,
            v2: v2 as u8,
            depth: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_expr(&mut self) -> Result<Poly2, StepError> {
        let mut left = self.parse_term()?;
        while let Some(b) = self.peek() {
            match b {
                b'+' => {
                    self.pos += 1;
                    left = left.add(&self.parse_term()?)?;
                }
                b'-' => {
                    self.pos += 1;
                    left = left.sub(&self.parse_term()?)?;
                }
                _ => break,
            }
        }
        Ok(left)
    }

    fn parse_term(&mut self) -> Result<Poly2, StepError> {
        let mut left = self.parse_factor()?;
        loop {
            match self.peek() {
                Some(b'*') => {
                    self.pos += 1;
                    left = left.mul(&self.parse_factor()?)?;
                }
                Some(b'/') => {
                    self.pos += 1;
                    let right = self.parse_factor()?;
                    if right.total_degree() != 0 {
                        return Err(StepError::UnsupportedTrig);
                    }
                    let d = right.coeff(0, 0);
                    if d.is_zero() {
                        return Err(StepError::Undefined);
                    }
                    left = left.scale(Rational::ONE.over(d).ok_or(StepError::Overflow)?)?;
                }
                Some(b) if b == b'(' || b == self.v1 || b == self.v2 => {
                    left = left.mul(&self.parse_factor()?)?;
                }
                _ => break,
            }
        }
        Ok(left)
    }

    fn parse_factor(&mut self) -> Result<Poly2, StepError> {
        if self.depth >= MAX_P2_DEPTH {
            return Err(StepError::Overflow);
        }
        self.depth += 1;
        let res = match self.peek() {
            Some(b'-') => {
                self.pos += 1;
                self.parse_factor()?.neg()
            }
            Some(b'+') => {
                self.pos += 1;
                self.parse_factor()
            }
            _ => self.parse_power(),
        };
        self.depth -= 1;
        res
    }

    fn parse_power(&mut self) -> Result<Poly2, StepError> {
        let base = self.parse_atom()?;
        if self.peek() == Some(b'^') {
            self.pos += 1;
            let exp = self.parse_uint()?;
            if exp > MAX_DEG {
                return Err(StepError::Overflow);
            }
            if exp == 0 && base.is_zero() {
                return Err(StepError::Undefined);
            }
            base.pow(exp)
        } else {
            Ok(base)
        }
    }

    fn parse_uint(&mut self) -> Result<usize, StepError> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(StepError::TrigForm);
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| StepError::TrigForm)?;
        s.parse::<usize>().map_err(|_| StepError::Overflow)
    }

    fn parse_atom(&mut self) -> Result<Poly2, StepError> {
        match self.peek() {
            Some(b'(') => {
                if self.depth >= MAX_P2_DEPTH {
                    return Err(StepError::Overflow);
                }
                self.depth += 1;
                self.pos += 1;
                let inner = self.parse_expr();
                self.depth -= 1;
                let inner = inner?;
                if self.peek() != Some(b')') {
                    return Err(StepError::TrigForm);
                }
                self.pos += 1;
                Ok(inner)
            }
            Some(b) if b == self.v1 => {
                self.pos += 1;
                Ok(Poly2::var_x())
            }
            Some(b) if b == self.v2 => {
                self.pos += 1;
                Ok(Poly2::var_y())
            }
            Some(b) if b.is_ascii_digit() => {
                let start = self.pos;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b'.' {
                    return Err(StepError::UnsupportedTrig);
                }
                let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| StepError::TrigForm)?;
                let n = s.parse::<i128>().map_err(|_| StepError::Overflow)?;
                Ok(Poly2::constant(Rational::from_int(n)))
            }
            _ => Err(StepError::TrigForm),
        }
    }
}

fn parse_poly2(text: &str, v1: char, v2: char) -> Result<Poly2, StepError> {
    let norm = normalize_text(text);
    let mut p = P2Parser::new(&norm, v1, v2);
    let out = p.parse_expr()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(StepError::TrigForm);
    }
    Ok(out)
}

fn parse_eq_poly2(eq: &str) -> Result<Poly2, StepError> {
    let (lhs, rhs) = split_exact_equality(eq).ok_or(StepError::TrigForm)?;
    let l = parse_poly2(lhs, 'x', 'y')?;
    let r = parse_poly2(rhs, 'x', 'y')?;
    l.sub(&r)
}

fn proportional(a: &Poly2, b: &Poly2) -> bool {
    let (Some((&(akx, aky), &ac)), Some((&(bkx, bky), &bc))) =
        (a.terms.iter().next(), b.terms.iter().next())
    else {
        return false;
    };
    if (akx, aky) != (bkx, bky) || a.terms.len() != b.terms.len() {
        return false;
    }
    let Some(k) = bc.over(ac) else {
        return false;
    };
    a.scale(k).ok().as_ref() == Some(b)
}

fn find_poly2_witness(a: &Poly2, b: &Poly2) -> Option<(Rational, Rational, Rational, Rational)> {
    for x in -4i128..=4 {
        for y in -4i128..=4 {
            let xr = Rational::from_int(x);
            let yr = Rational::from_int(y);
            let av = a.eval(xr, yr)?;
            let bv = b.eval(xr, yr)?;
            if av.is_zero() != bv.is_zero() {
                return Some((xr, yr, av, bv));
            }
        }
    }
    None
}

/// `conic x^2/9 + y^2/4 = 1 -> 4x^2 + 9y^2 = 36`
fn check_conic(s: &str) -> Result<MethodCheck, StepError> {
    let rest = strip_ci_prefix(s, "conic").ok_or(StepError::TrigForm)?;
    let (eq1, eq2) = split_arrow(rest).ok_or(StepError::TrigForm)?;
    let p1 = parse_eq_poly2(eq1)?;
    let p2 = parse_eq_poly2(eq2)?;
    if p1.is_zero() || p2.is_zero() || p1.total_degree() > 2 || p2.total_degree() > 2 {
        return Err(StepError::UnsupportedTrig);
    }
    if proportional(&p1, &p2) {
        return Ok(MethodCheck::Right);
    }
    if let Some((at_x, at_y, actual, claimed)) = find_poly2_witness(&p1, &p2) {
        return Ok(MethodCheck::Wrong {
            evidence: IntegralEvidence::TwoVariableDifference {
                at_x,
                at_y,
                actual,
                claimed,
            },
        });
    }
    Err(StepError::UnsupportedTrig)
}

/// `center of x^2/9 + y^2/4 = 1 = (0, 0)` (for circles, ellipses, hyperbolas with no xy term).
fn check_conic_center(s: &str) -> Result<MethodCheck, StepError> {
    let body = strip_ci_prefix(s, "center of").ok_or(StepError::TrigForm)?;
    let (eq_s, pt_s) = split_last_eq(body)?;
    let p = parse_eq_poly2(eq_s)?;
    if p.total_degree() != 2 || !p.coeff(1, 1).is_zero() {
        return Err(StepError::UnsupportedTrig);
    }
    let a = p.coeff(2, 0);
    let c = p.coeff(0, 2);
    let d = p.coeff(1, 0);
    let e = p.coeff(0, 1);
    if a.is_zero() || c.is_zero() {
        return Err(StepError::UnsupportedTrig);
    }
    let h = d
        .negated()
        .and_then(|n| n.over(a.times(Rational::from_int(2))?))
        .ok_or(StepError::Overflow)?;
    let k = e
        .negated()
        .and_then(|n| n.over(c.times(Rational::from_int(2))?))
        .ok_or(StepError::Overflow)?;
    let (xs, ys) = parse_pair_parens(pt_s)?;
    let xc = parse_alg(xs)?;
    let yc = parse_alg(ys)?;
    if xc == Algebraic::from_rat(h) && yc == Algebraic::from_rat(k) {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(
            format!("({}, {})", rational_text(h), rational_text(k)),
            format!("({}, {})", xc.display(), yc.display()),
        ))
    }
}

/// `vertex of y = (x - 2)^2 - 1 = (2, -1)` (for vertical or horizontal parabolas).
fn check_conic_vertex(s: &str) -> Result<MethodCheck, StepError> {
    let body = strip_ci_prefix(s, "vertex of").ok_or(StepError::TrigForm)?;
    let (eq_s, pt_s) = split_last_eq(body)?;
    let p = parse_eq_poly2(eq_s)?;
    if p.total_degree() != 2 || !p.coeff(1, 1).is_zero() {
        return Err(StepError::UnsupportedTrig);
    }
    let a = p.coeff(2, 0);
    let c = p.coeff(0, 2);
    let d = p.coeff(1, 0);
    let e = p.coeff(0, 1);
    let f = p.coeff(0, 0);
    let (h, k) = if !a.is_zero() && c.is_zero() && !e.is_zero() {
        // a*x^2 + d*x + e*y + f = 0 -> h = -d/(2a), k = -(a*h^2 + d*h + f)/e
        let h = d
            .negated()
            .and_then(|n| n.over(a.times(Rational::from_int(2))?))
            .ok_or(StepError::Overflow)?;
        let num = a
            .times(h)
            .and_then(|x| x.times(h))
            .and_then(|x| d.times(h).and_then(|y| x.plus(y)))
            .and_then(|x| x.plus(f))
            .and_then(|x| x.negated())
            .ok_or(StepError::Overflow)?;
        let k = num.over(e).ok_or(StepError::Overflow)?;
        (h, k)
    } else if a.is_zero() && !c.is_zero() && !d.is_zero() {
        // c*y^2 + e*y + d*x + f = 0 -> k = -e/(2c), h = -(c*k^2 + e*k + f)/d
        let k = e
            .negated()
            .and_then(|n| n.over(c.times(Rational::from_int(2))?))
            .ok_or(StepError::Overflow)?;
        let num = c
            .times(k)
            .and_then(|x| x.times(k))
            .and_then(|x| e.times(k).and_then(|y| x.plus(y)))
            .and_then(|x| x.plus(f))
            .and_then(|x| x.negated())
            .ok_or(StepError::Overflow)?;
        let h = num.over(d).ok_or(StepError::Overflow)?;
        (h, k)
    } else {
        return Err(StepError::UnsupportedTrig);
    };
    let (xs, ys) = parse_pair_parens(pt_s)?;
    let xc = parse_alg(xs)?;
    let yc = parse_alg(ys)?;
    if xc == Algebraic::from_rat(h) && yc == Algebraic::from_rat(k) {
        Ok(MethodCheck::Right)
    } else {
        Ok(wrong(
            format!("({}, {})", rational_text(h), rational_text(k)),
            format!("({}, {})", xc.display(), yc.display()),
        ))
    }
}

/// Splits `center of <eq> = (h, k)` at the last top-level `=`.
fn split_last_eq(s: &str) -> Result<(&str, &str), StepError> {
    let mut depth = 0usize;
    let mut last = None;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            '=' if depth == 0 => last = Some(i),
            _ => {}
        }
    }
    let idx = last.ok_or(StepError::TrigForm)?;
    let left = s[..idx].trim();
    let right = s[idx + 1..].trim();
    if left.is_empty() || right.is_empty() {
        return Err(StepError::TrigForm);
    }
    Ok((left, right))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TrigKind {
    Cos,
    Sin,
    Sec,
    Tan,
    Csc,
    Cot,
}

/// Recognizes affine trig parametric coordinate: `shift + amp * fn(t)`.
fn parse_affine_trig(rhs: &str) -> Option<(Rational, Rational, TrigKind)> {
    let norm = normalize_text(rhs).replace(' ', "");
    let lower = norm.to_ascii_lowercase();
    for (name, kind) in [
        ("cos(t)", TrigKind::Cos),
        ("sin(t)", TrigKind::Sin),
        ("sec(t)", TrigKind::Sec),
        ("tan(t)", TrigKind::Tan),
        ("csc(t)", TrigKind::Csc),
        ("cot(t)", TrigKind::Cot),
    ] {
        if let Some(pos) = lower.find(name) {
            let before = &norm[..pos];
            let after = &norm[pos + name.len()..];
            // Split `before` into optional shift and coefficient of `fn(t)`.
            let (shift_s, amp_s) = if before.is_empty() {
                ("", "1")
            } else if before == "-" {
                ("", "-1")
            } else if before == "+" {
                ("", "1")
            } else if let Some(b) = before.strip_suffix('*') {
                if let Some(idx) = find_split_sign(b) {
                    (&b[..idx], &b[idx..])
                } else {
                    ("", b)
                }
            } else if let Some(idx) = find_split_sign(before) {
                let tail = &before[idx..];
                if tail == "+" {
                    (&before[..idx], "1")
                } else if tail == "-" {
                    (&before[..idx], "-1")
                } else {
                    (&before[..idx], tail)
                }
            } else {
                ("", before)
            };
            let shift_from_after = if after.is_empty() {
                Rational::ZERO
            } else {
                parse(after).ok()?.constant()?
            };
            let shift_from_before = if shift_s.is_empty() {
                Rational::ZERO
            } else {
                parse(shift_s).ok()?.constant()?
            };
            let amp = parse(amp_s.trim_end_matches('*')).ok()?.constant()?;
            if amp.is_zero() {
                return None;
            }
            let shift = shift_from_before.plus(shift_from_after)?;
            return Some((shift, amp, kind));
        }
    }
    None
}

fn find_split_sign(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut last = None;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'+' | b'-' if depth == 0 && i > 0 && !matches!(bytes[i - 1], b'/' | b'*' | b'^') => {
                last = Some(i);
            }
            _ => {}
        }
    }
    last
}

/// Reduces `p(u, v)` modulo `u^2 = c0 + c1*v^2` into `a(v) + u*b(v)` and checks both vanish.
fn vanishes_mod_quad(p: &Poly2, c0: Rational, c1: Rational) -> Result<bool, StepError> {
    let mut u_sq = Poly2::constant(c0);
    u_sq.add_term(0, 2, c1)?;
    let mut even = Poly2::zero();
    let mut odd = Poly2::zero();
    for (&(dx, dy), &coeff) in &p.terms {
        let mut term = Poly2::constant(coeff);
        let y_part = Poly2::var_y().pow(dy)?;
        term = term.mul(&y_part)?;
        let q = dx / 2;
        if q > 0 {
            term = term.mul(&u_sq.pow(q)?)?;
        }
        if dx % 2 == 0 {
            even = even.add(&term)?;
        } else {
            odd = odd.add(&term)?;
        }
    }
    Ok(even.is_zero() && odd.is_zero())
}

/// True when `a` and `b` are nonzero and equal up to a nonzero rational scalar multiple.
fn is_nonzero_multiple(a: &Poly2, b: &Poly2) -> Option<bool> {
    if a.is_zero() || b.is_zero() || a.terms.len() != b.terms.len() {
        return Some(false);
    }
    let (&k0, &ca0) = a.terms.iter().next()?;
    let Some(&cb0) = b.terms.get(&k0) else {
        return Some(false);
    };
    let ratio = ca0.over(cb0)?;
    for (&k, &cb) in &b.terms {
        let expected = cb.times(ratio)?;
        if a.terms.get(&k) != Some(&expected) {
            return Some(false);
        }
    }
    Some(true)
}

/// Checks whether `target(x, y) = 0` has the exact same curve as the irreducible
/// `canonical(x, y) = 0` (i.e. `target = c * canonical^k` for `k >= 1`), rejecting
/// extraneous branches like `x * canonical = 0` or `x^2 - y^2 = 0` for `y = x`.
fn verify_equivalent_locus(target: &Poly2, canonical: &Poly2, target_s: &str) -> Result<MethodCheck, StepError> {
    let cdeg = canonical.total_degree();
    let tdeg = target.total_degree();
    if cdeg > 0 && tdeg >= cdeg && tdeg.is_multiple_of(cdeg) {
        let mut power = canonical.clone();
        let mut deg = cdeg;
        while deg <= tdeg && deg <= MAX_DEG {
            if deg == tdeg && is_nonzero_multiple(target, &power).ok_or(StepError::Overflow)? {
                return Ok(MethodCheck::Right);
            }
            if deg + cdeg > tdeg {
                break;
            }
            power = power.mul(canonical)?;
            deg += cdeg;
        }
    }
    // Look for an explicit extraneous rational point where target == 0 but canonical != 0.
    for x in -4i128..=4 {
        let xr = Rational::from_int(x);
        for y in -4i128..=4 {
            let yr = Rational::from_int(y);
            if let (Some(tv), Some(cv)) = (target.eval(xr, yr), canonical.eval(xr, yr)) {
                if tv.is_zero() && !cv.is_zero() {
                    return Ok(wrong(
                        "only points on the given parametric curve",
                        format!("{} includes extraneous point ({x}, {y})", target_s.trim()),
                    ));
                }
            }
        }
    }
    Err(StepError::UnsupportedTrig)
}

/// Extracts `(a, b)` when `p(t)` is a degree-1 univariate polynomial `a*t + b` (`a != 0`).
fn linear_in_t(p: &Poly2) -> Option<(Rational, Rational)> {
    if p.total_degree() != 1 || p.terms.keys().any(|&(_, dy)| dy != 0) {
        return None;
    }
    let a = p.coeff(1, 0);
    if a.is_zero() {
        return None;
    }
    Some((a, p.coeff(0, 0)))
}

/// `parametric x = t + 1, y = t^2 -> y = (x - 1)^2`
fn check_parametric(s: &str) -> Result<MethodCheck, StepError> {
    let rest = strip_ci_prefix(s, "parametric").ok_or(StepError::TrigForm)?;
    let (params_s, target_s) = split_arrow(rest).ok_or(StepError::TrigForm)?;
    let map = parse_kv_map(params_s)?;
    if map.len() != 2 || has_duplicate_keys(&map) {
        return Err(StepError::TrigForm);
    }
    let x_rhs = find_kv(&map, "x").ok_or(StepError::TrigForm)?;
    let y_rhs = find_kv(&map, "y").ok_or(StepError::TrigForm)?;
    let target = parse_eq_poly2(target_s)?;
    if target.is_zero() {
        return Err(StepError::UnsupportedTrig);
    }

    // 1. Trig parametric elimination: cos/sin, sec/tan, csc/cot.
    if let (Some((x0, a, kx)), Some((y0, b, ky))) =
        (parse_affine_trig(x_rhs), parse_affine_trig(y_rhs))
    {
        let (swap, c1) = match (kx, ky) {
            (TrigKind::Cos, TrigKind::Sin) => (false, Rational::from_int(-1)),
            (TrigKind::Sin, TrigKind::Cos) => (true, Rational::from_int(-1)),
            (TrigKind::Sec, TrigKind::Tan) => (false, Rational::ONE),
            (TrigKind::Tan, TrigKind::Sec) => (true, Rational::ONE),
            (TrigKind::Csc, TrigKind::Cot) => (false, Rational::ONE),
            (TrigKind::Cot, TrigKind::Csc) => (true, Rational::ONE),
            _ => return Err(StepError::UnsupportedTrig),
        };
        let px = Poly2::constant(x0).add(&Poly2::var_x().scale(a)?)?;
        let py = Poly2::constant(y0).add(&Poly2::var_y().scale(b)?)?;
        let sub = target.substitute(&px, &py)?;
        let reduced = if swap {
            // Swap roles so the `u` variable is the one satisfying u^2 = 1 + c1*v^2.
            let mut flipped = Poly2::zero();
            for (&(dx, dy), &coeff) in &sub.terms {
                flipped.add_term(dy, dx, coeff)?;
            }
            vanishes_mod_quad(&flipped, Rational::ONE, c1)?
        } else {
            vanishes_mod_quad(&sub, Rational::ONE, c1)?
        };
        if !reduced {
            return Ok(wrong(
                "an equivalent Cartesian equation for the given parametric curve",
                target_s.trim(),
            ));
        }
        // Build the exact irreducible Cartesian conic Q(x, y) = 0 so extraneous
        // branches like x * (x^2 + y^2 - 1) = 0 are never marked green.
        let inv_a = Rational::ONE.over(a).ok_or(StepError::Overflow)?;
        let inv_b = Rational::ONE.over(b).ok_or(StepError::Overflow)?;
        let u_expr = Poly2::var_x().sub(&Poly2::constant(x0))?.scale(inv_a)?;
        let v_expr = Poly2::var_y().sub(&Poly2::constant(y0))?.scale(inv_b)?;
        let u_sq = u_expr.pow(2)?;
        let v_sq = v_expr.pow(2)?;
        let canonical = if swap {
            // v^2 - c1*u^2 - 1 = 0
            v_sq.sub(&u_sq.scale(c1)?)?.sub(&Poly2::constant(Rational::ONE))?
        } else {
            // u^2 - c1*v^2 - 1 = 0
            u_sq.sub(&v_sq.scale(c1)?)?.sub(&Poly2::constant(Rational::ONE))?
        };
        return verify_equivalent_locus(&target, &canonical, target_s);
    }

    // 2. Polynomial parametric elimination: x(t), y(t) in Q[t].
    let px = parse_poly2(x_rhs, 't', '\0')?;
    let py = parse_poly2(y_rhs, 't', '\0')?;
    let sub = target.substitute(&px, &py)?;
    if !sub.is_zero() {
        for t in -3i128..=3 {
            let tr = Rational::from_int(t);
            if let (Some(xv), Some(yv), Some(val)) = (
                px.eval(tr, Rational::ZERO),
                py.eval(tr, Rational::ZERO),
                sub.eval(tr, Rational::ZERO),
            ) {
                if !val.is_zero() {
                    return Ok(wrong(
                        format!("0 at t={t} ({}, {})", rational_text(xv), rational_text(yv)),
                        rational_text(val),
                    ));
                }
            }
        }
        return Ok(wrong("0 identically in t", target_s.trim()));
    }
    // Necessity holds (target vanishes identically on the curve). Prove
    // sufficiency (no extraneous branches) via the exact irreducible implicit
    // curve whenever x(t) or y(t) is linear; otherwise fail closed grey.
    if let Some((a, b)) = linear_in_t(&px) {
        let inv_a = Rational::ONE.over(a).ok_or(StepError::Overflow)?;
        let t_of_x = Poly2::var_x().sub(&Poly2::constant(b))?.scale(inv_a)?;
        let canonical = Poly2::var_y().sub(&py.substitute(&t_of_x, &Poly2::zero())?)?;
        return verify_equivalent_locus(&target, &canonical, target_s);
    }
    if let Some((a, b)) = linear_in_t(&py) {
        let inv_a = Rational::ONE.over(a).ok_or(StepError::Overflow)?;
        let t_of_y = Poly2::var_y().sub(&Poly2::constant(b))?.scale(inv_a)?;
        let canonical = Poly2::var_x().sub(&px.substitute(&t_of_y, &Poly2::zero())?)?;
        return verify_equivalent_locus(&target, &canonical, target_s);
    }
    Err(StepError::UnsupportedTrig)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(line: &str) {
        assert!(is_claim(line), "not recognized as mat172 claim: {line}");
        assert!(
            matches!(claim(line), Ok(MethodCheck::Right)),
            "expected Right for {line}, got {:?}",
            claim(line).err()
        );
    }

    fn bad(line: &str) {
        assert!(is_claim(line), "not recognized as mat172 claim: {line}");
        assert!(
            matches!(claim(line), Ok(MethodCheck::Wrong { .. })),
            "expected Wrong for {line}, got {:?}",
            claim(line).err()
        );
    }

    #[test]
    fn angle_conversions_exact() {
        ok("30 deg = pi/6 rad");
        ok("45° = π/4");
        ok("pi/3 rad = 60 deg");
        ok("180 deg = pi");
        ok("2*pi = 360 deg");
        bad("30 deg = pi/4 rad");
        bad("pi/6 = 45°");
    }

    #[test]
    fn polar_and_rectangular_exact() {
        ok("polar (2, pi/3) = (1, sqrt(3))");
        ok("polar (4, 180 deg) = (-4, 0)");
        ok("polar (-2, pi/2) = (0, -2)");
        ok("rectangular (1, 1) = (sqrt(2), pi/4)");
        ok("rectangular (0, -3) = (3, 3*pi/2)");
        bad("polar (2, pi/3) = (sqrt(3), 1)");
        bad("rectangular (1, 1) = (2, pi/4)");
        // The given point is the expected rectangular point; the incorrect
        // proposed polar pair back-projects to the claimed point.
        match claim("rectangular (1, 1) = (2, pi/4)") {
            Ok(MethodCheck::Wrong { evidence }) => assert_eq!(
                evidence,
                IntegralEvidence::TwoVariable {
                    expected: "(1, 1)".to_string(),
                    claimed: "(√2, √2)".to_string(),
                }
            ),
            _ => panic!("expected wrong evidence"),
        }
    }

    #[test]
    fn polar_form_and_demoivre_exact() {
        ok("polar form of 1 + i = sqrt(2) cis(pi/4)");
        ok("polar form of 1 + i = sqrt(2)(cos(pi/4) + i*sin(pi/4))");
        ok("polar form of -2i = 2 cis(3*pi/2)");
        bad("polar form of 1 + i = 2 cis(pi/4)");
        // A negative modulus is not polar form: grey, never red, even when
        // both sides name the same complex number.
        for line in [
            "polar form of -1 = -1 cis(0)",
            "polar form of 1 + i = -sqrt(2) cis(5*pi/4)",
        ] {
            assert!(is_claim(line), "{line}");
            assert!(
                matches!(claim(line), Err(StepError::UnsupportedTrig)),
                "{line} must stay grey"
            );
        }
        // The largest negative exponent is refused as overflow, never a panic.
        assert!(matches!(
            claim("demoivre (2*cis(pi/6))^-2147483648 = 0"),
            Err(StepError::Overflow)
        ));
        ok("demoivre (2*cis(pi/6))^3 = 8*cis(pi/2)");
        ok("demoivre (2*(cos(pi/6) + i*sin(pi/6)))^3 = 8i");
        ok("demoivre (sqrt(2)*cis(pi/4))^4 = -4");
        bad("demoivre (2*cis(pi/6))^3 = 6*cis(pi/2)");
        bad("demoivre (2*cis(pi/6))^3 = 8");
    }

    #[test]
    fn triangles_exact() {
        ok("law of sines a=4, A=pi/6, B=pi/2 -> b=8");
        ok("law of sines a=6, A=30 deg, B=90 deg -> b=12");
        bad("law of sines a=4, A=pi/6, B=pi/2 -> b=6");
        ok("law of cosines a=3, b=4, C=pi/3 -> c=sqrt(13)");
        ok("law of cosines a=5, b=6, c=7 -> cos(C)=1/5");
        bad("law of cosines a=5, b=6, c=7 -> cos(C)=2/5");
        bad("law of cosines a=3, b=4, C=pi/3 -> c=5");
        ok("triangle area a=6, b=8, C=pi/6 -> 12");
        bad("triangle area a=6, b=8, C=pi/6 -> 24");
        ok("heron a=3, b=4, c=5 -> 6");
        bad("heron a=3, b=4, c=5 -> 7");
        bad("heron a=1, b=2, c=10 -> 1");
        // A duplicate or unknown key is refused as malformed, never
        // silently read from the first matching key.
        for line in [
            "triangle area a=6, a=10, b=8, C=pi/6 -> 12",
            "triangle area a=6, b=8, C=pi/6, D=pi/2 -> 12",
            "heron a=3, a=10, b=4, c=5 -> 6",
            "heron a=3, b=4, c=5, d=1 -> 6",
        ] {
            assert!(is_claim(line), "{line}");
            assert!(
                matches!(claim(line), Err(StepError::TrigForm)),
                "{line} must stay grey"
            );
        }
    }

    #[test]
    fn extended_vectors_exact() {
        ok("unit([3, 4]) = [3/5, 4/5]");
        ok("unit((1, 1)) = (sqrt(2)/2, sqrt(2)/2)");
        bad("unit([3, 4]) = [4/5, 3/5]");
        ok("proj([3, 4], [1, 0]) = [3, 0]");
        ok("proj([2, 3], [1, 1]) = [5/2, 5/2]");
        bad("proj([3, 4], [1, 0]) = [4, 0]");
        ok("orthogonal([1, 2], [-2, 1])");
        ok("orthogonal([1, 2], [3, 4]) = false");
        bad("orthogonal([1, 2], [3, 4])");
        ok("parallel([1, 2], [3, 6])");
        ok("parallel([1, 2], [1, 3]) = false");
        bad("parallel([1, 2], [1, 3])");
        ok("angle between [1, 0] and [0, 1] = pi/2");
        ok("angle between [1, 0] and [1, 1] = 45 deg");
        bad("angle between [1, 0] and [0, 1] = pi/3");
    }

    #[test]
    fn conics_exact() {
        ok("conic x^2/9 + y^2/4 = 1 -> 4x^2 + 9y^2 = 36");
        ok("conic y = (x - 2)^2 - 1 -> y = x^2 - 4x + 3");
        ok("conic x^2/4 - y^2/9 = 1 -> 9x^2 - 4y^2 = 36");
        bad("conic x^2/9 + y^2/4 = 1 -> 9x^2 + 4y^2 = 36");
        ok("center of x^2/9 + y^2/4 = 1 = (0, 0)");
        ok("center of (x - 2)^2/9 + (y + 1)^2/4 = 1 = (2, -1)");
        bad("center of (x - 2)^2/9 + (y + 1)^2/4 = 1 = (-2, 1)");
        ok("vertex of y = (x - 2)^2 - 1 = (2, -1)");
        ok("vertex of x = y^2 - 2y + 3 = (2, 1)");
        bad("vertex of y = (x - 2)^2 - 1 = (2, 1)");
        // No small exact witness where one conic vanishes and the other does
        // not: grey, never red.
        assert!(matches!(
            claim("conic x^2 + y^2 = 0 -> x^2 + 2y^2 = 0"),
            Err(StepError::UnsupportedTrig)
        ));
    }

    #[test]
    fn parametric_exact() {
        ok("parametric x = t + 1, y = t^2 -> y = (x - 1)^2");
        ok("parametric x = cos(t), y = sin(t) -> x^2 + y^2 = 1");
        ok("parametric x = 2*cos(t), y = 3*sin(t) -> x^2/4 + y^2/9 = 1");
        ok("parametric x = 1 + 2*cos(t), y = -1 + 3*sin(t) -> (x-1)^2/4 + (y+1)^2/9 = 1");
        ok("parametric x = sec(t), y = tan(t) -> x^2 - y^2 = 1");
        bad("parametric x = t + 1, y = t^2 -> y = x^2 + 1");
        bad("parametric x = 2*cos(t), y = 3*sin(t) -> x^2 + y^2 = 1");
    }

    #[test]
    fn unsupported_stays_grey() {
        for line in [
            "polar (2, 17 deg) = (1, 1)",
            "demoivre (2*cis(17 deg))^3 = 8",
            "law of cosines a=3, b=4, C=17 deg -> c=5",
            "angle between [1, 2] and [3, 4] = 17 deg",
            "law of sines a=4, A=pi/6, b=8, B=pi/2 -> c=999",
            "conic x^2 + y^2 = 1 -> x^2 + y^2 = 0^0",
        ] {
            assert!(
                matches!(
                    claim(line),
                    Err(StepError::UnsupportedTrig | StepError::TrigForm | StepError::Undefined)
                ),
                "expected Err for {line}, got {:?}",
                claim(line).err()
            );
        }
    }

    #[test]
    fn exact_algebraic_signs_and_soundness_regressions() {
        // Multi-term positive algebraic values must never turn false-red.
        ok("law of cosines a=1, b=2, C=pi/6 -> c=sqrt(5 - 2*sqrt(3))");
        ok("law of sines a=sqrt(3)-1, A=pi/6, B=pi/2 -> b=2*(sqrt(3)-1)");
        ok("unit([sqrt(3) - sqrt(2), 0]) = [1, 0]");
        ok("angle between [1, 0] and [sqrt(3) - sqrt(2), 0] = 0");
        // Impossible triangles and conflicting claim keys must be rejected.
        bad("law of sines a=4, A=2*pi/3, B=pi/2 -> b=8/sqrt(3)");
        bad("law of sines a=4, A=pi/6, b=8, B=pi/2 -> b=999");
        bad("law of cosines a=3, b=4, c=sqrt(13), C=pi/3 -> c=999");
        bad("law of cosines a=1, b=sqrt(2), c=10 -> cos(C) = -97/(2*sqrt(2))");
        // Extraneous branches on parametric curves must never be marked green.
        bad("parametric x = t, y = t -> x^2 = y^2");
        bad("parametric x = t + 1, y = t^2 -> x * (y - (x - 1)^2) = 0");
        bad("parametric x = cos(t), y = sin(t) -> x * (x^2 + y^2 - 1) = 0");
        // Deeply nested parentheses fail cleanly with Overflow (never stack overflow).
        let deep = format!("conic {}x{} = 0 -> x = 0", "(".repeat(200), ")".repeat(200));
        assert!(matches!(claim(&deep), Err(StepError::Overflow)));
    }
}
