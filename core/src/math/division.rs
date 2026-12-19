//! Exact polynomial division claims: a stated quotient and remainder.
//!
//! A line such as `quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0
//! for x != 1` is a claim to prove, not a definition to trust. The checker
//! proves the identity `P = D*Q + R`, the degree rule `deg R < deg D`, and
//! that every exact point where the divisor vanishes is written as an
//! exclusion. Every value is exact; no point is sampled for the proof, and a
//! witness point is only reported after the identity itself is found false
//! by exact polynomial subtraction.

use super::*;

/// The verdict of one quotient-and-remainder claim.
pub enum DivisionCheck {
    Right,
    Wrong { evidence: DivisionEvidence },
}

/// Whether a line is a quotient-and-remainder claim at all.
pub fn is_claim(input: &str) -> bool {
    input.trim_start().starts_with("quotient of ")
}

/// Reads one polynomial term of the claim.
fn polynomial(text: &str) -> Result<Polynomial, StepError> {
    let expr = parse(text.trim()).map_err(StepError::Parse)?;
    Polynomial::from_expr(&expr).map_err(StepError::Canon)
}

/// Reads one written exclusion list, as `x != 1 and x != -2`. An empty list
/// means the claim writes none.
fn exclusions(tail: Option<&str>) -> Result<Vec<Rational>, StepError> {
    let Some(tail) = tail else { return Ok(Vec::new()) };
    let tail = tail.trim();
    if tail.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for part in tail.split(" and ") {
        let rest = part
            .trim()
            .strip_prefix('x')
            .ok_or(StepError::DivisionForm)?
            .trim_start();
        let rest = rest
            .strip_prefix("!=")
            .or_else(|| rest.strip_prefix('≠'))
            .ok_or(StepError::DivisionForm)?;
        let expr = parse(rest.trim()).map_err(StepError::Parse)?;
        let value = Polynomial::from_expr(&expr).map_err(StepError::Canon)?;
        if value.degree().unwrap_or(0) > 0 {
            return Err(StepError::DivisionForm);
        }
        out.push(value.coeff(0));
    }
    Ok(out)
}

/// An exact point where a nonzero polynomial is not zero. A polynomial of
/// degree at most 16 has at most 16 roots, so this small scan always finds
/// one; running out is a refusal, never a guess.
fn witness(poly: &Polynomial) -> Result<Rational, StepError> {
    for n in 0..=32i128 {
        let at = if n == 0 {
            Rational::ZERO
        } else if n % 2 == 1 {
            Rational::from_int((n + 1) / 2)
        } else {
            Rational::from_int(-(n / 2))
        };
        let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
        if !value.is_zero() {
            return Ok(at);
        }
    }
    Err(StepError::NoCounterexample)
}

/// Proves one quotient-and-remainder claim.
pub fn claim(input: &str) -> Result<DivisionCheck, StepError> {
    let text = input.trim();
    let rest = text
        .strip_prefix("quotient of ")
        .ok_or(StepError::DivisionForm)?;
    let (dividend, rest) = rest.split_once(" by ").ok_or(StepError::DivisionForm)?;
    let (divisor, rest) = rest.split_once(" is ").ok_or(StepError::DivisionForm)?;
    let (quotient, rest) = rest.split_once(" remainder ").ok_or(StepError::DivisionForm)?;
    let (remainder, tail) = match rest.split_once(" for ") {
        Some((one, tail)) => (one, Some(tail)),
        None => (rest, None),
    };
    let written = exclusions(tail)?;
    let p = polynomial(dividend)?;
    let d = polynomial(divisor)?;
    let q = polynomial(quotient)?;
    let r = polynomial(remainder)?;
    if d.is_zero() {
        return Err(StepError::Canon(CanonError::ZeroDivisor));
    }
    let divisor_degree = d.degree().unwrap_or(0);
    if let Some(remainder_degree) = r.degree() {
        if remainder_degree >= divisor_degree {
            return Ok(DivisionCheck::Wrong {
                evidence: DivisionEvidence::Degree {
                    remainder: remainder_degree,
                    divisor: divisor_degree,
                },
            });
        }
    }
    let product = d.mul(&q).map_err(StepError::Canon)?;
    let sum = product.add(&r).map_err(StepError::Canon)?;
    let difference = p.sub(&sum).map_err(StepError::Canon)?;
    if !difference.is_zero() {
        return Ok(DivisionCheck::Wrong {
            evidence: DivisionEvidence::Point(witness(&difference)?),
        });
    }
    // The quotient is only the dividend over the divisor where the divisor
    // is not zero, so every exact such point must be written, and no other.
    let all_roots = rational_roots(&d).map_err(StepError::Canon)?;
    let mut roots: Vec<Rational> = Vec::new();
    for root in all_roots {
        if !roots.contains(&root) {
            roots.push(root);
        }
    }
    let reduced = d.squarefree().map_err(StepError::Canon)?;
    if reduced.real_roots().map_err(StepError::Canon)? > roots.len() {
        return Err(StepError::NoRationalBoundary);
    }
    for root in &roots {
        if !written.contains(root) {
            return Ok(DivisionCheck::Wrong {
                evidence: DivisionEvidence::Excluded(*root),
            });
        }
    }
    for point in &written {
        if !roots.contains(point) {
            return Ok(DivisionCheck::Wrong {
                evidence: DivisionEvidence::NotExcluded(*point),
            });
        }
    }
    Ok(DivisionCheck::Right)
}

/// Prints one polynomial in readable input syntax (`x^2 + 3x - 1`, `0`).
fn format_poly(poly: &Polynomial) -> String {
    let Some(deg) = poly.degree() else {
        return "0".into();
    };
    let mut out = String::new();
    for k in (0..=deg).rev() {
        let c = poly.coeff(k);
        if c.is_zero() {
            continue;
        }
        let neg = c.numer() < 0;
        let abs = Rational::new(c.numer().abs(), c.denom()).unwrap_or(c);
        if out.is_empty() {
            if neg {
                out.push('-');
            }
        } else if neg {
            out.push_str(" - ");
        } else {
            out.push_str(" + ");
        }
        let num_str = if abs.denom() == 1 {
            abs.numer().to_string()
        } else {
            format!("({}/{})", abs.numer(), abs.denom())
        };
        if k == 0 {
            out.push_str(&num_str);
        } else {
            if !(abs.numer() == 1 && abs.denom() == 1) {
                out.push_str(&num_str);
            }
            out.push('x');
            if k > 1 {
                out.push('^');
                out.push_str(&k.to_string());
            }
        }
    }
    if out.is_empty() { "0".into() } else { out }
}

/// The exact checker-proved corrected `quotient of P by D is Q remainder R`
/// claim when `input` is wrong, computed by exact Euclidean polynomial division
/// and verified again with [`claim`]. Returns `None` if `D` has irrational
/// roots or the corrected claim is not proven `Right`.
pub fn proved_correction(input: &str) -> Option<String> {
    let text = input.trim();
    let rest = text.strip_prefix("quotient of ")?;
    let (dividend, rest) = rest.split_once(" by ")?;
    let (divisor, _rest) = rest.split_once(" is ")?;
    let p = polynomial(dividend).ok()?;
    let d = polynomial(divisor).ok()?;
    if d.is_zero() {
        return None;
    }
    let (q, r) = p.div_rem(&d).ok()?;
    let all_roots = rational_roots(&d).ok()?;
    let mut roots: Vec<Rational> = Vec::new();
    for root in all_roots {
        if !roots.contains(&root) {
            roots.push(root);
        }
    }
    let reduced = d.squarefree().ok()?;
    if reduced.real_roots().ok()? > roots.len() {
        return None;
    }
    let mut fixed = format!(
        "quotient of {} by {} is {} remainder {}",
        dividend.trim(),
        divisor.trim(),
        format_poly(&q),
        format_poly(&r)
    );
    if !roots.is_empty() {
        fixed.push_str(" for ");
        let parts: Vec<String> = roots
            .iter()
            .map(|root| {
                if root.denom() == 1 {
                    format!("x != {}", root.numer())
                } else {
                    format!("x != {}/{}", root.numer(), root.denom())
                }
            })
            .collect();
        fixed.push_str(&parts.join(" and "));
    }
    matches!(claim(&fixed), Ok(DivisionCheck::Right)).then_some(fixed)
}
