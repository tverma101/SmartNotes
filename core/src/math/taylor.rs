use super::*;

/// A Taylor polynomial is certified coefficient by coefficient, so its degree
/// is bounded. Every included coefficient is exact; this is a work limit.
const MAX_TAYLOR_DEGREE: u32 = 12;

/// Supported Maclaurin families and the two geometric power series centered at
/// zero, each at an affine-scaled argument `scale * x` with a nonzero exact
/// rational scale. Anything else is refused rather than differentiated
/// approximately.
#[derive(Clone, Copy)]
enum Family {
    Exponential {
        scale: Rational,
    },
    Sine {
        scale: Rational,
    },
    Cosine {
        scale: Rational,
    },
    LogOnePlusX {
        scale: Rational,
    },
    /// `1 / (1 - scale * x)`.
    Geometric {
        scale: Rational,
    },
}

/// Whether a line belongs to the Taylor or power-series lane. Malformed
/// notation still counts so it is refused here rather than judged as algebra.
pub fn is_taylor_claim(input: &str) -> bool {
    let text = input.trim_start();
    text.starts_with("taylor ")
        || text.starts_with("maclaurin ")
        || text.starts_with("power series ")
}

/// Checks one Taylor, Maclaurin or power-series claim exactly. A Taylor claim
/// is a statement about the finite polynomial, never equality with the
/// original function; an unsupported remainder or error bound stays grey.
pub fn taylor_claim(input: &str) -> Result<SeriesCheck, StepError> {
    let text = input.trim();
    if let Some(rest) = text.strip_prefix("power series ") {
        return power_series_claim(rest);
    }
    if let Some(rest) = text.strip_prefix("taylor ") {
        return taylor_polynomial(rest, false);
    }
    if let Some(rest) = text.strip_prefix("maclaurin ") {
        return taylor_polynomial(rest, true);
    }
    Err(StepError::TaylorForm)
}

fn taylor_polynomial(rest: &str, maclaurin: bool) -> Result<SeriesCheck, StepError> {
    let (left, right) = split_exact_equality(rest).ok_or(StepError::TaylorForm)?;
    let (function, center, degree) = if maclaurin {
        let (function, degree) = left.split_once(" degree ").ok_or(StepError::TaylorForm)?;
        (function.trim(), Rational::ZERO, degree.trim())
    } else {
        let (function, after_at) = left.split_once(" at ").ok_or(StepError::TaylorForm)?;
        let (center, degree) = after_at
            .split_once(" degree ")
            .or_else(|| after_at.split_once(" to degree "))
            .ok_or(StepError::TaylorForm)?;
        (
            function.trim(),
            rational_constant(center.trim())?,
            degree.trim(),
        )
    };
    let degree = degree_value(degree)?;
    let expression = parse_expression(function)?;
    let claimed_expression = parse_expression(right)?;
    let claimed =
        Polynomial::from_expr(&claimed_expression).map_err(|_| StepError::UnsupportedTaylor)?;
    let actual = taylor_polynomial_expression(&expression, center, degree)?;
    let top = actual
        .degree()
        .unwrap_or(0)
        .max(claimed.degree().unwrap_or(0));
    for power in 0..=top {
        let actual = actual.coeff(power);
        let claimed = claimed.coeff(power);
        if actual != claimed {
            return Ok(SeriesCheck::Wrong {
                evidence: SeriesEvidence::TaylorCoefficient {
                    power,
                    actual,
                    claimed,
                },
            });
        }
    }
    Ok(SeriesCheck::Right(SeriesResult::Taylor { center, degree }))
}

fn parse_expression(text: &str) -> Result<Expr, StepError> {
    parse(text).map_err(|_| StepError::UnsupportedTaylor)
}

fn rational_constant(text: &str) -> Result<Rational, StepError> {
    let expression = parse_expression(text)?;
    if expression.names_x() {
        return Err(StepError::UnsupportedTaylor);
    }
    expression.constant().ok_or(StepError::UnsupportedTaylor)
}

fn degree_value(text: &str) -> Result<u32, StepError> {
    let value = rational_constant(text)?;
    if value.denom() != 1 {
        return Err(StepError::TaylorRange);
    }
    let value = i64::try_from(value.numer()).map_err(|_| StepError::TaylorRange)?;
    if value < 0 || value > i64::from(MAX_TAYLOR_DEGREE) {
        return Err(StepError::TaylorRange);
    }
    Ok(value as u32)
}

fn taylor_polynomial_expression(
    expression: &Expr,
    center: Rational,
    degree: u32,
) -> Result<Polynomial, StepError> {
    if let Some(family) = family(expression) {
        if !center.is_zero() {
            // sin(1), e^1 and ln(2) are not rational, so a nonzero center for
            // these families has no exact rational coefficient in this tree.
            return Err(StepError::UnsupportedTaylor);
        }
        return maclaurin_polynomial(family, degree);
    }
    let function =
        RationalFunction::from_expr(expression).map_err(|_| StepError::UnsupportedTaylor)?;
    ensure_defined_at(&function, center)?;
    let mut derivative = function;
    let mut coefficients = Vec::with_capacity(degree as usize + 1);
    let mut factorial = Rational::ONE;
    for power in 0..=degree {
        if power > 0 {
            factorial = factorial
                .times(Rational::from_int(i128::from(power)))
                .ok_or(StepError::Overflow)?;
        }
        let value = exact_value(&derivative, center).ok_or(StepError::UnsupportedTaylor)?;
        coefficients.push(value.over(factorial).ok_or(StepError::Overflow)?);
        if power < degree {
            derivative = derivative.derivative().map_err(StepError::Canon)?;
        }
    }
    shifted_polynomial(&coefficients, center)
}

/// Rewrites Taylor coefficients in powers of `(x - center)` as an ordinary
/// polynomial in x, so the claimed polynomial can be compared exactly.
fn shifted_polynomial(
    coefficients: &[Rational],
    center: Rational,
) -> Result<Polynomial, StepError> {
    let shift = Polynomial::variable()
        .sub(&Polynomial::constant(center))
        .map_err(StepError::Canon)?;
    let mut power = Polynomial::constant(Rational::ONE);
    let mut result = Polynomial::constant(Rational::ZERO);
    for coefficient in coefficients {
        let term = Polynomial::constant(*coefficient)
            .mul(&power)
            .map_err(StepError::Canon)?;
        result = result.add(&term).map_err(StepError::Canon)?;
        power = power.mul(&shift).map_err(StepError::Canon)?;
    }
    Ok(result)
}
fn ensure_defined_at(function: &RationalFunction, center: Rational) -> Result<(), StepError> {
    let mut restrictions: Vec<&Polynomial> = Vec::new();
    if function.denominator.degree().unwrap_or(0) > 0 {
        restrictions.push(&function.denominator);
    }
    for exclusion in &function.exclusions {
        if exclusion.degree().unwrap_or(0) > 0 {
            restrictions.push(exclusion);
        }
    }
    for restriction in restrictions {
        if restriction
            .evaluate(center)
            .is_some_and(|value| value.is_zero())
        {
            return Err(StepError::UnsupportedTaylor);
        }
    }
    Ok(())
}

fn maclaurin_polynomial(family: Family, degree: u32) -> Result<Polynomial, StepError> {
    let scale = match family {
        Family::Exponential { scale }
        | Family::Sine { scale }
        | Family::Cosine { scale }
        | Family::LogOnePlusX { scale }
        | Family::Geometric { scale } => scale,
    };
    let mut coefficients = Vec::with_capacity(degree as usize + 1);
    for power in 0..=degree {
        let base = match family {
            Family::Exponential { .. } => Rational::ONE
                .over(factorial(power)?)
                .ok_or(StepError::Overflow)?,
            Family::Sine { .. } => {
                if power % 2 == 0 {
                    Rational::ZERO
                } else {
                    let sign = if (power / 2) % 2 == 0 {
                        Rational::ONE
                    } else {
                        Rational::from_int(-1)
                    };
                    sign.over(factorial(power)?).ok_or(StepError::Overflow)?
                }
            }
            Family::Cosine { .. } => {
                if power % 2 == 1 {
                    Rational::ZERO
                } else {
                    let sign = if (power / 2) % 2 == 0 {
                        Rational::ONE
                    } else {
                        Rational::from_int(-1)
                    };
                    sign.over(factorial(power)?).ok_or(StepError::Overflow)?
                }
            }
            Family::LogOnePlusX { .. } => {
                if power == 0 {
                    Rational::ZERO
                } else {
                    let sign = if (power - 1) % 2 == 0 {
                        Rational::ONE
                    } else {
                        Rational::from_int(-1)
                    };
                    sign.over(Rational::from_int(i128::from(power)))
                        .ok_or(StepError::Overflow)?
                }
            }
            Family::Geometric { .. } => Rational::ONE,
        };
        // Substituting `scale * x` scales the power-`p` coefficient by
        // `scale^p`, exactly.
        let scaled = i32::try_from(power).map_err(|_| StepError::Overflow)?;
        let value = base
            .times(scale.pow(scaled).ok_or(StepError::Overflow)?)
            .ok_or(StepError::Overflow)?;
        coefficients.push(value);
    }
    Ok(Polynomial::trimmed(coefficients))
}

fn factorial(power: u32) -> Result<Rational, StepError> {
    let mut value = Rational::ONE;
    for factor in 1..=power {
        value = value
            .times(Rational::from_int(i128::from(factor)))
            .ok_or(StepError::Overflow)?;
    }
    Ok(value)
}

/// The nonzero coefficient of `x` in an affine argument whose constant
/// term is exactly `constant`, as in `2x` for a trigonometric argument or
/// `1 + 2x` for a logarithm. A shifted or nonlinear argument has no exact
/// rational Maclaurin coefficients here and is refused.
fn linear_scale(expression: &Expr, constant: Rational) -> Option<Rational> {
    let poly = Polynomial::from_expr(expression).ok()?;
    if poly.degree().unwrap_or(0) > 1 || poly.coeff(0) != constant {
        return None;
    }
    let scale = poly.coeff(1);
    (!scale.is_zero()).then_some(scale)
}

fn family(expression: &Expr) -> Option<Family> {
    match expression {
        Expr::Exp(base, exponent) if **base == Expr::E => Some(Family::Exponential {
            scale: linear_scale(exponent, Rational::ZERO)?,
        }),
        Expr::Sin(inner) => Some(Family::Sine {
            scale: linear_scale(inner, Rational::ZERO)?,
        }),
        Expr::Cos(inner) => Some(Family::Cosine {
            scale: linear_scale(inner, Rational::ZERO)?,
        }),
        Expr::Log { base, arg } if **base == Expr::E => Some(Family::LogOnePlusX {
            scale: linear_scale(arg, Rational::ONE)?,
        }),
        Expr::Div(numerator, denominator) if is_polynomial(numerator, &one()) => {
            let denominator = Polynomial::from_expr(denominator).ok()?;
            if denominator.degree() != Some(1) || denominator.coeff(0) != Rational::ONE {
                return None;
            }
            Some(Family::Geometric {
                scale: denominator.coeff(1).negated()?,
            })
        }
        _ => None,
    }
}

fn one() -> Polynomial {
    Polynomial::constant(Rational::ONE)
}

fn is_polynomial(expression: &Expr, expected: &Polynomial) -> bool {
    let Ok(rf) = RationalFunction::from_expr(expression) else {
        return false;
    };
    if !rf.exclusions.is_empty() {
        return false;
    }
    Polynomial::from_expr(expression).is_ok_and(|value| value == *expected)
}

/// A power series whose radius and endpoints this lane can establish exactly.
#[derive(Clone, Copy)]
enum PowerFamily {
    Polynomial,
    Exponential,
    Sine,
    Cosine,
    LogOnePlusX { scale: Rational },
    Geometric { scale: Rational },
}

fn power_family(expression: &Expr) -> Option<PowerFamily> {
    if let Some(family) = family(expression) {
        return Some(match family {
            Family::Exponential { .. } => PowerFamily::Exponential,
            Family::Sine { .. } => PowerFamily::Sine,
            Family::Cosine { .. } => PowerFamily::Cosine,
            Family::LogOnePlusX { scale } => PowerFamily::LogOnePlusX { scale },
            Family::Geometric { scale } => PowerFamily::Geometric { scale },
        });
    }
    Polynomial::from_expr(expression)
        .ok()
        .map(|_| PowerFamily::Polynomial)
}

/// The reciprocal of a nonzero scale's magnitude.
fn reciprocal_magnitude(scale: Rational) -> Option<Rational> {
    let magnitude = if scale.numer() < 0 {
        scale.negated()?
    } else {
        scale
    };
    Rational::ONE.over(magnitude)
}

fn radius_of(family: PowerFamily) -> Option<RadiusValue> {
    match family {
        PowerFamily::Polynomial
        | PowerFamily::Exponential
        | PowerFamily::Sine
        | PowerFamily::Cosine => Some(RadiusValue::Infinite),
        // An argument scale of `a` divides the radius by `|a|`, exactly.
        PowerFamily::LogOnePlusX { scale } | PowerFamily::Geometric { scale } => {
            reciprocal_magnitude(scale).map(RadiusValue::Finite)
        }
    }
}

fn endpoint_verdict(family: PowerFamily, at: Rational) -> Result<SeriesVerdict, StepError> {
    match family {
        PowerFamily::LogOnePlusX { scale } => {
            let endpoint = Rational::ONE
                .over(scale)
                .ok_or(StepError::UnsupportedPowerSeries)?;
            if at == endpoint {
                // The alternating harmonic series converges, but not absolutely;
                // its sum is not representable exactly here.
                Ok(SeriesVerdict::ConvergesConditionally)
            } else if at == endpoint.negated().ok_or(StepError::Overflow)? {
                Ok(SeriesVerdict::Diverges)
            } else {
                Err(StepError::UnsupportedPowerSeries)
            }
        }
        PowerFamily::Geometric { scale } => {
            let endpoint = Rational::ONE
                .over(scale)
                .ok_or(StepError::UnsupportedPowerSeries)?;
            if at == endpoint || at == endpoint.negated().ok_or(StepError::Overflow)? {
                Ok(SeriesVerdict::Diverges)
            } else {
                Err(StepError::UnsupportedPowerSeries)
            }
        }
        // These series have no finite endpoint; a point claim at a finite x is
        // not an endpoint claim and is refused rather than guessed.
        PowerFamily::Polynomial
        | PowerFamily::Exponential
        | PowerFamily::Sine
        | PowerFamily::Cosine => Err(StepError::UnsupportedPowerSeries),
    }
}

fn power_series_claim(rest: &str) -> Result<SeriesCheck, StepError> {
    let rest = rest
        .strip_prefix("for ")
        .ok_or(StepError::PowerSeriesForm)?
        .trim();
    if let Some((function, claimed)) = rest.split_once(" has radius ") {
        let expression = parse_expression(function.trim())?;
        let family = power_family(&expression).ok_or(StepError::UnsupportedPowerSeries)?;
        let actual = radius_of(family).ok_or(StepError::UnsupportedPowerSeries)?;
        let claimed = radius_value(claimed.trim())?;
        if actual == claimed {
            return Ok(SeriesCheck::Right(SeriesResult::PowerSeriesRadius {
                radius: actual,
            }));
        }
        return Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Radius { actual, claimed },
        });
    }
    for (suffix, claim) in [
        (
            " converges absolutely at x = ",
            SeriesClaim::ConvergesAbsolutely,
        ),
        (
            " converges conditionally at x = ",
            SeriesClaim::ConvergesConditionally,
        ),
        (" converges at x = ", SeriesClaim::Converges),
        (" diverges at x = ", SeriesClaim::Diverges),
    ] {
        if let Some((function, at)) = rest.split_once(suffix) {
            let expression = parse_expression(function.trim())?;
            let family = power_family(&expression).ok_or(StepError::UnsupportedPowerSeries)?;
            let at = rational_constant(at.trim())?;
            let actual = endpoint_verdict(family, at)?;
            let right = match claim {
                SeriesClaim::Converges => actual != SeriesVerdict::Diverges,
                SeriesClaim::ConvergesAbsolutely => actual == SeriesVerdict::ConvergesAbsolutely,
                SeriesClaim::ConvergesConditionally => {
                    actual == SeriesVerdict::ConvergesConditionally
                }
                SeriesClaim::Diverges => actual == SeriesVerdict::Diverges,
                SeriesClaim::Sum(_) => false,
            };
            if right {
                return Ok(SeriesCheck::Right(SeriesResult::PowerSeriesEndpoint {
                    at,
                    verdict: actual,
                }));
            }
            return Ok(SeriesCheck::Wrong {
                evidence: SeriesEvidence::Endpoint {
                    at,
                    actual,
                    claimed: claim,
                },
            });
        }
    }
    Err(StepError::PowerSeriesForm)
}

fn radius_value(text: &str) -> Result<RadiusValue, StepError> {
    let normalized = text.trim().to_ascii_lowercase().replace('∞', "inf");
    if matches!(normalized.as_str(), "inf" | "infinity" | "oo") {
        return Ok(RadiusValue::Infinite);
    }
    Ok(RadiusValue::Finite(rational_constant(text)?))
}
