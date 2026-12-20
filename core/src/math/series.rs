use super::*;

/// A finite summation is certified by exact term-by-term arithmetic, so the
/// written range is deliberately bounded. This is a work limit, not an
/// approximation: every included term is exact.
const MAX_FINITE_TERMS: i64 = 10_000;
const MAX_INDEX: i32 = 1_000_000;

/// Whether a line belongs to the sequence or series lane. Malformed notation
/// still counts: it must be refused here rather than fall through to algebra
/// and be judged differently.
pub fn is_series_claim(input: &str) -> bool {
    let text = input.trim_start();
    starts_series_word(text, "sum")
        || text.starts_with('Σ')
        || text.starts_with('∑')
        || starts_series_word(text, "sequence")
}

fn starts_series_word(text: &str, word: &str) -> bool {
    text.strip_prefix(word).is_some_and(|rest| {
        rest.chars()
            .next()
            .is_none_or(|c| c.is_whitespace() || c == '_' || c == '^' || c == '{' || c == '(')
    })
}

/// The body after `sum`, `Σ` or `∑`, or `sequence`.
fn series_rest(input: &str) -> Option<&str> {
    let text = input.trim_start();
    if let Some(rest) = text.strip_prefix("sequence") {
        return Some(rest);
    }
    if let Some(rest) = text.strip_prefix("sum") {
        return Some(rest);
    }
    text.strip_prefix(['Σ', '∑'])
}

/// The exact value of a written bound or claimed value. An expression outside
/// the rationals is grey, never a decimal substitute.
fn rational_value(text: &str) -> Result<Rational, StepError> {
    let expression = parse(text).map_err(|_| StepError::SeriesForm)?;
    if expression.names_x() {
        return Err(StepError::SeriesForm);
    }
    expression.constant().ok_or(StepError::UnsupportedSeries)
}

fn integer(text: &str) -> Result<i32, StepError> {
    let expression = parse(text).map_err(|_| StepError::SeriesVariable)?;
    if expression.names_x() {
        return Err(StepError::SeriesVariable);
    }
    let value = expression.constant().ok_or(StepError::UnsupportedSeries)?;
    if value.denom() != 1 {
        return Err(StepError::SeriesVariable);
    }
    i32::try_from(value.numer()).map_err(|_| StepError::SeriesRange)
}

/// Rewrites the series index to the parser's one variable `x`, without
/// touching the letter inside `ln`, `sin`, `tan`, `csc` or any word. The
/// match is case-insensitive, so an uppercase index rewrites its lowercase
/// occurrences in the term and the other way round.
fn term_with_index(term: &str, index: char) -> String {
    let chars: Vec<char> = term.chars().collect();
    let mut out = String::with_capacity(term.len());
    for (at, c) in chars.iter().copied().enumerate() {
        let previous = at.checked_sub(1).and_then(|i| chars.get(i)).copied();
        let next = chars.get(at + 1).copied();
        let replace = c.to_ascii_lowercase() == index
            && previous.is_none_or(|p| !p.is_alphabetic() && p != '_')
            && next.is_none_or(|n| !n.is_ascii_alphanumeric() && n != '_');
        out.push(if replace { 'x' } else { c });
    }
    out
}

fn term_expr(term: &str, index: char) -> Result<Expr, StepError> {
    // The written index is rewritten to the parser's variable below; a
    // literal `x` would be conflated with it, so it refuses the lane.
    if term.chars().any(|c| c == 'x' || c == 'X') {
        return Err(StepError::SeriesVariable);
    }
    let rewritten = term_with_index(term.trim(), index);
    if rewritten.is_empty() {
        return Err(StepError::SeriesForm);
    }
    parse(&rewritten).map_err(|_| StepError::UnsupportedSeries)
}

/// One exact finite-range claim.
fn check_finite_sum(
    lo: i32,
    hi: i32,
    index: char,
    term: &str,
    claim: SeriesClaim,
) -> Result<SeriesCheck, StepError> {
    if hi < lo {
        return Err(StepError::SeriesRange);
    }
    let count = i64::from(hi) - i64::from(lo) + 1;
    if count > MAX_FINITE_TERMS {
        return Err(StepError::SeriesRange);
    }
    let SeriesClaim::Sum(claimed) = claim else {
        return Err(StepError::SeriesForm);
    };
    let expression = term_expr(term, index)?;
    let mut total = Rational::ZERO;
    for at in lo..=hi {
        let value = evaluate_term(&expression, at).ok_or(StepError::UnsupportedSeries)?;
        total = total.plus(value).ok_or(StepError::Overflow)?;
    }
    if total == claimed {
        Ok(SeriesCheck::Right(SeriesResult::FiniteSum { value: total }))
    } else {
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::FiniteSum {
                actual: total,
                claimed,
            },
        })
    }
}

/// Exact evaluation at one integer index. Every operation is rational; a
/// non-integer variable exponent, a special function or an undefined value is
/// refused rather than approximated.
pub(super) fn evaluate_term(expression: &Expr, at: i32) -> Option<Rational> {
    let value = match expression {
        Expr::Number(value) => *value,
        Expr::X => Rational::from_int(i128::from(at)),
        Expr::Neg(inner) => evaluate_term(inner, at)?.negated()?,
        Expr::Add(left, right) => evaluate_term(left, at)?.plus(evaluate_term(right, at)?)?,
        Expr::Sub(left, right) => evaluate_term(left, at)?.minus(evaluate_term(right, at)?)?,
        Expr::Mul(left, right) => evaluate_term(left, at)?.times(evaluate_term(right, at)?)?,
        Expr::Div(left, right) => evaluate_term(left, at)?.over(evaluate_term(right, at)?)?,
        Expr::Pow(base, by) => {
            let value = evaluate_term(base, at)?;
            if *by == 0 && value.is_zero() {
                return None;
            }
            value.pow(*by)?
        }
        Expr::Exp(base, by) => {
            let exponent = evaluate_term(by, at)?;
            if exponent.denom() != 1 {
                return None;
            }
            let exponent = i32::try_from(exponent.numer()).ok()?;
            let value = evaluate_term(base, at)?;
            if exponent == 0 && value.is_zero() {
                return None;
            }
            value.pow(exponent)?
        }
        Expr::Sqrt(_)
        | Expr::Abs(_)
        | Expr::Log { .. }
        | Expr::Sin(_)
        | Expr::Cos(_)
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_)
        | Expr::Tan(_)
        | Expr::Sec(_)
        | Expr::Csc(_)
        | Expr::Cot(_)
        | Expr::Pi
        | Expr::E
        | Expr::Angle(_, _) => return None,
    };
    Some(value)
}

/// A written finite or infinite header: `sum_{i=a}^b` or `sum_{i=a}^inf`.
struct Header<'a> {
    index: char,
    lo: i32,
    hi: Option<i32>,
    body: &'a str,
}

/// Splits one written bound: `{...}` or `(...)`, else up to the first
/// character `stop` accepts. The rest starts at the terminator.
fn split_bound(text: &str, stop: impl Fn(char) -> bool) -> Option<(&str, &str)> {
    if let Some(after) = text.strip_prefix('{') {
        let end = after.find('}')?;
        Some((&after[..end], &after[end + 1..]))
    } else if let Some(after) = text.strip_prefix('(') {
        let end = after.find(')')?;
        Some((&after[..end], &after[end + 1..]))
    } else {
        let end = text.find(stop)?;
        Some((&text[..end], &text[end..]))
    }
}

/// Splits the lower bound from the rest of a series header, after an
/// optional `_`. The rest starts at the `^`.
fn split_lower(rest: &str) -> Option<(&str, &str)> {
    let mut rest = rest.trim_start();
    if let Some(after) = rest.strip_prefix('_') {
        rest = after.trim_start();
    }
    split_bound(rest, |c| c == '^')
}

/// Splits the upper bound from the rest of a series header, after `^`.
fn split_upper(rest: &str) -> Option<(&str, &str)> {
    let upper = rest.trim_start().strip_prefix('^')?.trim_start();
    split_bound(upper, char::is_whitespace)
}

fn parse_header(rest: &str) -> Result<Header<'_>, StepError> {
    let (lower, after_lower) = split_lower(rest).ok_or(StepError::SeriesForm)?;
    let (variable, bound) = lower.split_once('=').ok_or(StepError::SeriesForm)?;
    // Any single-letter index other than `x` and `e`, exactly as the symbolic
    // closed-form lane already reads its header. `e` stays Euler's number.
    let index = free_letter(variable).ok_or(StepError::SeriesVariable)?;
    let lo = integer(bound.trim())?;
    let (upper_text, body) = split_upper(after_lower).ok_or(StepError::SeriesForm)?;
    let hi = match upper_text.trim().to_ascii_lowercase().replace('∞', "inf") {
        word if word.is_empty() => return Err(StepError::SeriesForm),
        word if matches!(word.as_str(), "inf" | "infinity" | "oo") => None,
        _ => Some(integer(upper_text.trim())?),
    };
    let body = body.trim_start();
    if body.is_empty() {
        return Err(StepError::SeriesForm);
    }
    if lo.unsigned_abs() > MAX_INDEX as u32 {
        return Err(StepError::SeriesRange);
    }
    if let Some(hi) = hi {
        if hi.unsigned_abs() > MAX_INDEX as u32 {
            return Err(StepError::SeriesRange);
        }
    }
    Ok(Header {
        index,
        lo,
        hi,
        body,
    })
}

/// Splits the term from its written verdict or claimed value.
fn split_claim(rest: &str) -> Result<(&str, SeriesClaim), StepError> {
    let body = rest.trim();
    for (suffix, claim) in [
        (" converges absolutely", SeriesClaim::ConvergesAbsolutely),
        (
            " converges conditionally",
            SeriesClaim::ConvergesConditionally,
        ),
        (" converges", SeriesClaim::Converges),
        (" diverges", SeriesClaim::Diverges),
    ] {
        if let Some(term) = body.strip_suffix(suffix) {
            let term = term.trim();
            if term.is_empty() {
                return Err(StepError::SeriesForm);
            }
            return Ok((term, claim));
        }
    }
    let (term, value) = split_exact_equality(body).ok_or(StepError::SeriesForm)?;
    let term = term.trim();
    if term.is_empty() {
        return Err(StepError::SeriesForm);
    }
    Ok((term, SeriesClaim::Sum(rational_value(value)?)))
}

fn check_series(
    lo: i32,
    index: char,
    term: &str,
    claim: SeriesClaim,
) -> Result<SeriesCheck, StepError> {
    let expression = term_expr(term, index)?;
    let proven = prove_series(&expression, term, index, lo)?;
    judge_series(proven, claim)
}

/// A proven convergence class and, only when known, the exact sum.
fn prove_series(
    expression: &Expr,
    term: &str,
    index: char,
    start: i32,
) -> Result<(SeriesVerdict, Option<Rational>), StepError> {
    if matches!(expression, Expr::Number(value) if value.is_zero()) {
        return Ok((SeriesVerdict::ConvergesAbsolutely, Some(Rational::ZERO)));
    }
    if let Some(geometric) = geometric(expression) {
        return geometric_series(geometric, start);
    }
    if let Some(p) = alternating_p_series(term, index) {
        if start < 1 {
            return Err(StepError::UnsupportedSeries);
        }
        let verdict = if p > 1 {
            SeriesVerdict::ConvergesAbsolutely
        } else {
            SeriesVerdict::ConvergesConditionally
        };
        return Ok((verdict, None));
    }
    if let Some((coefficient, exponent)) = monomial(expression) {
        if exponent < 0 && !coefficient.is_zero() && start >= 1 {
            let p = exponent.checked_neg().ok_or(StepError::Overflow)?;
            let verdict = if p > 1 {
                SeriesVerdict::ConvergesAbsolutely
            } else {
                SeriesVerdict::Diverges
            };
            return Ok((verdict, None));
        }
    }
    // The telescoping family is proven by its exact partial-sum algebra,
    // and the ratio test by the exact shifted-ratio limit. A ratio limit of
    // exactly one is inconclusive and falls through to the rules below.
    if let Some(telescoping) = telescoping_series(expression, start) {
        return Ok(telescoping);
    }
    if let Some(ratio) = ratio_series(expression, start) {
        return Ok(ratio);
    }
    // The term test is the only general rule here, and it can prove only
    // divergence. A zero limit is inconclusive, never convergence.
    if expression.has_special() {
        return Err(StepError::UnsupportedSeries);
    }
    let function = RationalFunction::from_expr(expression).map_err(|error| match error {
        CanonError::NotPolynomial => StepError::UnsupportedSeries,
        other => StepError::Canon(other),
    })?;
    if has_undefined_index(&function, start)? {
        return Err(StepError::UnsupportedSeries);
    }
    let limit = super::limit::limit_at_infinity(&function, true)
        .map_err(|_| StepError::UnsupportedSeries)?;
    match limit {
        LimitValue::Finite(value) if !value.is_zero() => Ok((SeriesVerdict::Diverges, None)),
        LimitValue::PositiveInfinity | LimitValue::NegativeInfinity => {
            Ok((SeriesVerdict::Diverges, None))
        }
        _ => Err(StepError::UnsupportedSeries),
    }
}

fn judge_series(
    (verdict, sum): (SeriesVerdict, Option<Rational>),
    claim: SeriesClaim,
) -> Result<SeriesCheck, StepError> {
    let right = match claim {
        SeriesClaim::Sum(claimed) => {
            if verdict == SeriesVerdict::Diverges {
                return Ok(SeriesCheck::Wrong {
                    evidence: SeriesEvidence::Verdict {
                        actual: verdict,
                        claimed: claim,
                    },
                });
            }
            let Some(actual) = sum else {
                return Err(StepError::UnsupportedSeriesSum);
            };
            if actual != claimed {
                return Ok(SeriesCheck::Wrong {
                    evidence: SeriesEvidence::Value { actual, claimed },
                });
            }
            true
        }
        SeriesClaim::Converges => verdict != SeriesVerdict::Diverges,
        SeriesClaim::ConvergesAbsolutely => verdict == SeriesVerdict::ConvergesAbsolutely,
        SeriesClaim::ConvergesConditionally => verdict == SeriesVerdict::ConvergesConditionally,
        SeriesClaim::Diverges => verdict == SeriesVerdict::Diverges,
    };
    if right {
        Ok(SeriesCheck::Right(SeriesResult::Series { verdict, sum }))
    } else {
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Verdict {
                actual: verdict,
                claimed: claim,
            },
        })
    }
}

/// A geometric series is `c * r^(n + d)`, with rational `c` and `r`.
#[derive(Clone, Copy, Debug)]
struct Geometric {
    coefficient: Rational,
    ratio: Rational,
    offset: i32,
}

fn geometric_series(
    geometric: Geometric,
    start: i32,
) -> Result<(SeriesVerdict, Option<Rational>), StepError> {
    let Geometric {
        coefficient,
        ratio,
        offset,
    } = geometric;
    let exponent = start.checked_add(offset).ok_or(StepError::Overflow)?;
    if ratio.is_zero() && exponent < 0 {
        return Err(StepError::UnsupportedSeries);
    }
    if coefficient.is_zero() {
        return Ok((SeriesVerdict::ConvergesAbsolutely, Some(Rational::ZERO)));
    }
    let first = coefficient
        .times(ratio.pow(exponent).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    let magnitude = ratio.numer().unsigned_abs();
    let below_one = magnitude < u128::try_from(ratio.denom()).map_err(|_| StepError::Overflow)?;
    if !below_one {
        return Ok((SeriesVerdict::Diverges, None));
    }
    let sum = first
        .over(Rational::ONE.minus(ratio).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    Ok((SeriesVerdict::ConvergesAbsolutely, Some(sum)))
}

/// A product/quotient of rational constants and rational powers of `n` can
/// always be rewritten as one coefficient times one rational power of `n`.
fn monomial(expression: &Expr) -> Option<(Rational, i32)> {
    let (coefficient, exponent) = match expression {
        Expr::Number(value) => (*value, 0),
        Expr::X => (Rational::ONE, 1),
        Expr::Neg(inner) => {
            let (value, exponent) = monomial(inner)?;
            (value.negated()?, exponent)
        }
        Expr::Mul(left, right) => {
            let (a, ae) = monomial(left)?;
            let (b, be) = monomial(right)?;
            (a.times(b)?, ae.checked_add(be)?)
        }
        Expr::Div(left, right) => {
            let (a, ae) = monomial(left)?;
            let (b, be) = monomial(right)?;
            (a.over(b)?, ae.checked_sub(be)?)
        }
        Expr::Pow(base, by) => {
            let (value, exponent) = monomial(base)?;
            if *by == 0 && value.is_zero() {
                return None;
            }
            (value.pow(*by)?, exponent.checked_mul(*by)?)
        }
        _ => return None,
    };
    Some((coefficient, exponent))
}

/// The polynomial `P(x + 1)`, expanded exactly in powers of `x`.
fn shift_by_one(poly: &Polynomial) -> Option<Polynomial> {
    let step = Polynomial::variable()
        .add(&Polynomial::constant(Rational::ONE))
        .ok()?;
    let mut power = Polynomial::constant(Rational::ONE);
    let mut result = Polynomial::constant(Rational::ZERO);
    let degree = poly.degree().unwrap_or(0);
    for power_at in 0..=degree {
        let term = Polynomial::constant(poly.coeff(power_at))
            .mul(&power)
            .ok()?;
        result = result.add(&term).ok()?;
        // The last power is never used, and building it could pass the
        // degree cap for a polynomial that is itself within it.
        if power_at < degree {
            power = power.mul(&step).ok()?;
        }
    }
    Some(result)
}

/// Compares two rationals by the sign of their exact difference.
fn compare_rational(left: Rational, right: Rational) -> Option<Ordering> {
    match left.minus(right)?.numer().cmp(&0) {
        Ordering::Less => Some(Ordering::Less),
        Ordering::Equal => Some(Ordering::Equal),
        Ordering::Greater => Some(Ordering::Greater),
    }
}

/// Whether the magnitude of an exact rational is below, at or above one.
fn magnitude_compared_to_one(value: Rational) -> Ordering {
    value.numer().unsigned_abs().cmp(&(value.denom() as u128))
}

/// A term split as a rational function times `coefficient * ratio^n`.
struct RationalTimesGeometric {
    rational: RationalFunction,
    geometric: Geometric,
}

/// Splits a term into its rational-function part and its geometric part.
/// Sums factor only over a common geometric ratio; anything else, a
/// non-rational exponential base such as `e`, or a special function is
/// refused rather than approximated.
fn split_rational_geometric(expression: &Expr) -> Option<RationalTimesGeometric> {
    let identity = || Geometric {
        coefficient: Rational::ONE,
        ratio: Rational::ONE,
        offset: 0,
    };
    match expression {
        Expr::Number(value) => Some(RationalTimesGeometric {
            rational: RationalFunction::constant(*value),
            geometric: identity(),
        }),
        Expr::X => Some(RationalTimesGeometric {
            rational: RationalFunction::variable(),
            geometric: identity(),
        }),
        Expr::Neg(inner) => {
            let split = split_rational_geometric(inner)?;
            let rational = RationalFunction {
                numerator: split.rational.numerator.neg().ok()?,
                denominator: split.rational.denominator,
                exclusions: split.rational.exclusions,
            };
            Some(RationalTimesGeometric {
                rational,
                geometric: split.geometric,
            })
        }
        Expr::Add(left, right) => split_sum(left, right, false),
        Expr::Sub(left, right) => split_sum(left, right, true),
        Expr::Mul(left, right) => {
            let left = split_rational_geometric(left)?;
            let right = split_rational_geometric(right)?;
            Some(RationalTimesGeometric {
                rational: left.rational.mul(&right.rational).ok()?,
                geometric: combine_geometric(left.geometric, right.geometric)?,
            })
        }
        Expr::Div(left, right) => {
            let left = split_rational_geometric(left)?;
            let right = split_rational_geometric(right)?;
            Some(RationalTimesGeometric {
                rational: left.rational.div(&right.rational).ok()?,
                geometric: combine_geometric(left.geometric, invert_geometric(right.geometric)?)?,
            })
        }
        Expr::Pow(base, by) => {
            let split = split_rational_geometric(base)?;
            if *by == 0
                && (split.geometric.coefficient.is_zero() || split.geometric.ratio.is_zero())
            {
                return None;
            }
            Some(RationalTimesGeometric {
                rational: split.rational.pow(*by).ok()?,
                geometric: Geometric {
                    coefficient: split.geometric.coefficient.pow(*by)?,
                    ratio: split.geometric.ratio.pow(*by)?,
                    offset: split.geometric.offset,
                },
            })
        }
        Expr::Exp(base, exponent) => {
            let base = base.constant()?;
            if base.is_zero() {
                return None;
            }
            let (multiple, offset) = affine(exponent)?;
            Some(RationalTimesGeometric {
                rational: RationalFunction::constant(Rational::ONE),
                geometric: Geometric {
                    coefficient: base.pow(offset)?,
                    ratio: base.pow(multiple)?,
                    offset: 0,
                },
            })
        }
        _ => None,
    }
}

/// Factors a sum or difference over the left side's geometric ratio.
fn split_sum(left: &Expr, right: &Expr, subtract: bool) -> Option<RationalTimesGeometric> {
    let left = split_rational_geometric(left)?;
    let right = split_rational_geometric(right)?;
    if left.geometric.ratio != right.geometric.ratio
        || left.geometric.offset != right.geometric.offset
        || left.geometric.coefficient.is_zero()
    {
        return None;
    }
    let factor = right
        .geometric
        .coefficient
        .over(left.geometric.coefficient)?;
    let scaled = RationalFunction {
        numerator: right
            .rational
            .numerator
            .mul(&Polynomial::constant(factor))
            .ok()?,
        denominator: right.rational.denominator,
        exclusions: right.rational.exclusions,
    };
    Some(RationalTimesGeometric {
        rational: left.rational.add(&scaled, subtract).ok()?,
        geometric: left.geometric,
    })
}

/// The exact ratio test for a rational function times a geometric factor.
/// The shifted rational ratio is formed by exact polynomial shifting and
/// its limit at infinity is taken by the limit machinery, so the test
/// limit is the geometric ratio itself. Below one proves absolute
/// convergence and above one proves divergence; exactly one proves
/// nothing and stays grey for the other rules to judge.
fn ratio_series(expression: &Expr, start: i32) -> Option<(SeriesVerdict, Option<Rational>)> {
    let split = split_rational_geometric(expression)?;
    let geometric = split.geometric;
    if geometric.offset != 0 || geometric.coefficient.is_zero() || geometric.ratio.is_zero() {
        return None;
    }
    let rational = &split.rational;
    if rational.numerator.is_zero() || has_undefined_index(rational, start).ok()? {
        return None;
    }
    let numerator = shift_by_one(&rational.numerator)?
        .mul(&rational.denominator)
        .ok()?
        .mul(&Polynomial::constant(geometric.ratio))
        .ok()?;
    let denominator = rational
        .numerator
        .mul(&shift_by_one(&rational.denominator)?)
        .ok()?;
    let ratio_function = RationalFunction {
        numerator,
        denominator,
        exclusions: rational.exclusions.clone(),
    };
    let LimitValue::Finite(limit) = super::limit::limit_at_infinity(&ratio_function, true).ok()?
    else {
        return None;
    };
    match magnitude_compared_to_one(limit) {
        Ordering::Less => Some((SeriesVerdict::ConvergesAbsolutely, None)),
        Ordering::Greater => Some((SeriesVerdict::Diverges, None)),
        Ordering::Equal => None,
    }
}

/// The bounded telescoping family: a term reducing to
/// `c / ((n + d)(n + d + k))` for a rational shift `d` and a positive
/// integer step `k`. Its tail function
/// `G(n) = (c/k) * (1/(n+d) + ... + 1/(n+d+k-1))` satisfies
/// `a_n = G(n) - G(n+1)`, so the partial sums are `G(start) - G(N+1)` and
/// the exact sum is `G(start)` once the endpoint limit of `G` is zero.
/// The identity and the limit are both verified exactly before any value
/// is claimed; convergence alone never supplies a sum.
fn telescoping_series(expression: &Expr, start: i32) -> Option<(SeriesVerdict, Option<Rational>)> {
    if expression.has_special() {
        return None;
    }
    let function = RationalFunction::from_expr(expression).ok()?;
    if function.numerator.is_zero() || has_undefined_index(&function, start).ok()? {
        return None;
    }
    let shared = function.numerator.gcd_poly(&function.denominator).ok()?;
    let numerator = function.numerator.div_exact(&shared).ok()?;
    let denominator = function.denominator.div_exact(&shared).ok()?;
    if numerator.degree() != Some(0) || denominator.degree() != Some(2) {
        return None;
    }
    let mut roots = rational_roots(&denominator).ok()?;
    if roots.len() != 2 {
        return None;
    }
    roots.sort_by(|left, right| compare_rational(*left, *right).unwrap_or(Ordering::Equal));
    let (small, large) = (roots[0], roots[1]);
    let step_value = large.minus(small)?;
    if step_value.denom() != 1 || step_value.numer() <= 0 || step_value.numer() > 16 {
        return None;
    }
    let step = usize::try_from(step_value.numer()).ok()?;
    let shift = large.negated()?;
    let constant = numerator.coeff(0);
    let leading = denominator.leading();
    // Verify the denominator factorization before trusting the poles.
    let first = Polynomial::variable()
        .add(&Polynomial::constant(shift))
        .ok()?;
    let second = Polynomial::variable()
        .add(&Polynomial::constant(shift.plus(step_value)?))
        .ok()?;
    let factored = first
        .mul(&second)
        .ok()?
        .mul(&Polynomial::constant(leading))
        .ok()?;
    if factored != denominator {
        return None;
    }
    let scale = constant.over(leading.times(step_value)?)?;
    // The intermediate tail terms cancel pairwise in `G(n) - G(n+1)`. Verify
    // the remaining endpoint difference instead of expanding the whole tail
    // into one fraction, whose degree-`k` denominator would hit the work cap
    // before the documented step bound.
    let first_term = RationalFunction {
        numerator: Polynomial::constant(scale),
        denominator: first.clone(),
        exclusions: Vec::new(),
    };
    let second_term = RationalFunction {
        numerator: Polynomial::constant(scale),
        denominator: second.clone(),
        exclusions: Vec::new(),
    };
    let reduced = RationalFunction {
        numerator: numerator.clone(),
        denominator: denominator.clone(),
        exclusions: Vec::new(),
    };
    let difference = first_term
        .add(&second_term, true)
        .ok()?
        .add(&reduced, true)
        .ok()?;
    if !difference.numerator.is_zero() {
        return None;
    }
    // `G` is a fixed finite sum of constant-over-linear terms. Prove each
    // exact term limit is zero; the finite sum therefore has endpoint limit
    // zero without merging the tail denominators.
    for index in 0..step {
        let offset = shift.plus(Rational::from_int(index as i128))?;
        let term = RationalFunction {
            numerator: Polynomial::constant(scale),
            denominator: Polynomial::variable()
                .add(&Polynomial::constant(offset))
                .ok()?,
            exclusions: Vec::new(),
        };
        if super::limit::limit_at_infinity(&term, true).ok()? != LimitValue::Finite(Rational::ZERO)
        {
            return None;
        }
    }
    let at = Rational::from_int(i128::from(start));
    let mut sum = Rational::ZERO;
    for index in 0..step {
        let offset = shift.plus(Rational::from_int(index as i128))?;
        let denominator = at.plus(offset)?;
        if denominator.is_zero() {
            return None;
        }
        sum = sum.plus(scale.over(denominator)?)?;
    }
    Some((SeriesVerdict::ConvergesAbsolutely, Some(sum)))
}

/// Extracts `c * r^(n + d)` from an expression written as products and
/// quotients of constants and rational exponential factors. Addition of two
/// different exponential families is deliberately not geometric.
fn geometric(expression: &Expr) -> Option<Geometric> {
    let factor = match expression {
        Expr::Number(value) => Geometric {
            coefficient: *value,
            ratio: Rational::ONE,
            offset: 0,
        },
        Expr::Neg(inner) => {
            let inner = geometric(inner)?;
            Geometric {
                coefficient: inner.coefficient.negated()?,
                ..inner
            }
        }
        Expr::Mul(left, right) => combine_geometric(geometric(left)?, geometric(right)?)?,
        Expr::Div(left, right) => {
            let inverse = invert_geometric(geometric(right)?)?;
            combine_geometric(geometric(left)?, inverse)?
        }
        Expr::Pow(base, by) => {
            let base = geometric(base)?;
            if *by == 0 && (base.coefficient.is_zero() || base.ratio.is_zero()) {
                return None;
            }
            Geometric {
                coefficient: base.coefficient.pow(*by)?,
                ratio: base.ratio.pow(*by)?,
                offset: base.offset,
            }
        }
        Expr::Exp(base, exponent) => {
            let base = base.constant()?;
            if base.is_zero() {
                return None;
            }
            let (multiple, offset) = affine(exponent)?;
            Geometric {
                coefficient: base.pow(offset)?,
                ratio: base.pow(multiple)?,
                offset: 0,
            }
        }
        _ => return None,
    };
    Some(factor)
}

/// The canonical geometric form `coefficient * ratio^n` of a geometric
/// expression, for lanes that compare whole general terms exactly. Every
/// builder above already folds its offset into the coefficient, so a nonzero
/// offset is refused here rather than silently dropped.
pub(super) fn geometric_form(expression: &Expr) -> Option<(Rational, Rational)> {
    let form = geometric(expression)?;
    if form.offset != 0 || form.ratio.is_zero() {
        return None;
    }
    Some((form.coefficient, form.ratio))
}

/// Every builder folds its exponent offset into the coefficient, so offsets
/// are zero here; a nonzero one would need a different formula, so refuse it.
fn combine_geometric(left: Geometric, right: Geometric) -> Option<Geometric> {
    if left.offset != 0 || right.offset != 0 {
        return None;
    }
    Some(Geometric {
        coefficient: left.coefficient.times(right.coefficient)?,
        ratio: left.ratio.times(right.ratio)?,
        offset: left.offset.checked_add(right.offset)?,
    })
}

fn invert_geometric(value: Geometric) -> Option<Geometric> {
    if value.offset != 0 {
        return None;
    }
    Some(Geometric {
        coefficient: Rational::ONE.over(value.coefficient)?,
        ratio: Rational::ONE.over(value.ratio)?,
        offset: value.offset.checked_neg()?,
    })
}

/// An integer affine form `m*n + d`.
fn affine(expression: &Expr) -> Option<(i32, i32)> {
    let (multiple, offset) = match expression {
        Expr::Number(value) => {
            if value.denom() != 1 {
                return None;
            }
            (0, i32::try_from(value.numer()).ok()?)
        }
        Expr::X => (1, 0),
        Expr::Neg(inner) => {
            let (multiple, offset) = affine(inner)?;
            (multiple.checked_neg()?, offset.checked_neg()?)
        }
        Expr::Add(left, right) => {
            let (lm, ld) = affine(left)?;
            let (rm, rd) = affine(right)?;
            (lm.checked_add(rm)?, ld.checked_add(rd)?)
        }
        Expr::Sub(left, right) => {
            let (lm, ld) = affine(left)?;
            let (rm, rd) = affine(right)?;
            (lm.checked_sub(rm)?, ld.checked_sub(rd)?)
        }
        Expr::Mul(left, right) => {
            let (lm, ld) = affine(left)?;
            let (rm, rd) = affine(right)?;
            if lm == 0 {
                (rm.checked_mul(ld)?, rd.checked_mul(ld)?)
            } else if rm == 0 {
                (lm.checked_mul(rd)?, ld.checked_mul(rd)?)
            } else {
                return None;
            }
        }
        Expr::Div(left, right) => {
            let (lm, ld) = affine(left)?;
            let (rm, rd) = affine(right)?;
            if rm != 0 || rd == 0 || lm.checked_rem(rd)? != 0 || ld.checked_rem(rd)? != 0 {
                return None;
            }
            (lm.checked_div(rd)?, ld.checked_div(rd)?)
        }
        _ => return None,
    };
    Some((multiple, offset))
}

/// A canonical alternating p-series: `(-1)^(n+d)/n^p` or the same with a
/// written `* 1/`. The sign phase does not affect convergence. The suffix must
/// be a pure p-series denominator, so no monotonicity or sign assumption is
/// inferred from a general rational term.
fn alternating_p_series(term: &str, index: char) -> Option<i32> {
    let text = term.trim();
    let rest = text.strip_prefix("(-1)^")?.trim_start();
    let (exponent, tail) = if let Some(after) = rest.strip_prefix('(') {
        let end = after.find(')')?;
        (&after[..end], &after[end + 1..])
    } else {
        let end = rest.find(['/', '*', ' ', '\t']).unwrap_or(rest.len());
        (&rest[..end], &rest[end..])
    };
    let exponent: String = exponent
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect::<String>()
        .to_ascii_lowercase();
    let head = index.to_string();
    if exponent != head
        && !exponent.starts_with(&format!("{index}+"))
        && !exponent.starts_with(&format!("{index}-"))
    {
        return None;
    }
    if exponent
        .split_once(['+', '-'])
        .is_some_and(|(_, offset)| offset.is_empty() || !offset.chars().all(|c| c.is_ascii_digit()))
    {
        return None;
    }
    let tail = tail.trim();
    let denominator = if let Some(denominator) = tail.strip_prefix('/') {
        denominator.trim()
    } else {
        tail.strip_prefix('*')?.trim().strip_prefix("1/")?.trim()
    };
    let denominator = denominator.to_ascii_lowercase();
    let p = denominator
        .strip_prefix(index)
        .map(|rest| rest.trim())
        .and_then(|rest| {
            if rest.is_empty() {
                Some(1)
            } else {
                rest.strip_prefix('^')
                    .and_then(|power| power.trim().parse::<i32>().ok())
            }
        })?;
    (p >= 1).then_some(p)
}

/// One written sequence claim, proven by the exact limit machinery or a
/// geometric closed form.
fn check_sequence(term: &str, claim: SequenceClaim) -> Result<SeriesCheck, StepError> {
    let expression = term_expr(term, 'n')?;
    let limit = sequence_limit(&expression)?;
    let right = match claim {
        SequenceClaim::Value(claimed) => {
            if let LimitValue::Finite(actual) = limit {
                if actual != claimed {
                    return Ok(SeriesCheck::Wrong {
                        evidence: SeriesEvidence::Sequence {
                            actual: limit,
                            claimed: claim,
                        },
                    });
                }
                true
            } else {
                false
            }
        }
        SequenceClaim::Converges => matches!(limit, LimitValue::Finite(_)),
        SequenceClaim::Diverges => !matches!(limit, LimitValue::Finite(_)),
    };
    if right {
        Ok(SeriesCheck::Right(SeriesResult::Sequence { limit }))
    } else {
        Ok(SeriesCheck::Wrong {
            evidence: SeriesEvidence::Sequence {
                actual: limit,
                claimed: claim,
            },
        })
    }
}

fn sequence_limit(expression: &Expr) -> Result<LimitValue, StepError> {
    if matches!(expression, Expr::Number(value) if value.is_zero()) {
        return Ok(LimitValue::Finite(Rational::ZERO));
    }
    if let Some(Geometric {
        coefficient,
        ratio,
        offset,
    }) = geometric(expression)
    {
        if ratio.is_zero() && offset.checked_add(1).is_none_or(|at| at < 0) {
            return Err(StepError::UnsupportedSeries);
        }
        if coefficient.is_zero() {
            return Ok(LimitValue::Finite(Rational::ZERO));
        }
        let magnitude = ratio.numer().unsigned_abs();
        let below_one =
            magnitude < u128::try_from(ratio.denom()).map_err(|_| StepError::Overflow)?;
        if below_one {
            return Ok(LimitValue::Finite(Rational::ZERO));
        }
        if ratio == Rational::ONE {
            return Ok(LimitValue::Finite(coefficient));
        }
        if ratio.numer() > 0 && ratio.numer() > ratio.denom() {
            return Ok(if coefficient.numer() > 0 {
                LimitValue::PositiveInfinity
            } else {
                LimitValue::NegativeInfinity
            });
        }
        return Ok(LimitValue::DoesNotExist);
    }
    if expression.has_special() {
        return Err(StepError::UnsupportedSeries);
    }
    let function = RationalFunction::from_expr(expression).map_err(|error| match error {
        CanonError::NotPolynomial => StepError::UnsupportedSeries,
        other => StepError::Canon(other),
    })?;
    if has_undefined_index(&function, 1)? {
        return Err(StepError::UnsupportedSeries);
    }
    super::limit::limit_at_infinity(&function, true).map_err(|_| StepError::UnsupportedSeries)
}

/// Whether a written denominator or exclusion vanishes at an integer index at
/// or after `start`. A finite hole in the written series makes the claim
/// undefined at that index, so divergence and limits are both grey rather than
/// silently evaluated on the tail.
fn has_undefined_index(function: &RationalFunction, start: i32) -> Result<bool, StepError> {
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
        let roots = rational_roots(restriction).map_err(StepError::Canon)?;
        for root in roots {
            if root.denom() == 1 && root.numer() >= i128::from(start) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn check_sequence_claim(input: &str) -> Result<SeriesCheck, StepError> {
    let rest = series_rest(input).ok_or(StepError::SeriesForm)?;
    let rest = rest.trim();
    if rest.is_empty() {
        return Err(StepError::SeriesForm);
    }
    if let Some((term, value)) = rest.split_once(" converges to ") {
        let term = term.trim();
        let value = value.trim();
        if term.is_empty() || value.is_empty() {
            return Err(StepError::SeriesForm);
        }
        return check_sequence(term, SequenceClaim::Value(rational_value(value)?));
    }
    if let Some(term) = rest.strip_suffix(" diverges") {
        let term = term.trim();
        if term.is_empty() {
            return Err(StepError::SeriesForm);
        }
        return check_sequence(term, SequenceClaim::Diverges);
    }
    if let Some(term) = rest.strip_suffix(" converges") {
        let term = term.trim();
        if term.is_empty() {
            return Err(StepError::SeriesForm);
        }
        return check_sequence(term, SequenceClaim::Converges);
    }
    Err(StepError::SeriesForm)
}

/// The degree cap for a symbolic closed form. It keeps the recurrence
/// identity and its witness search small and predictable.
const MAX_CLOSED_FORM_DEGREE: usize = 8;

/// One parsed symbolic claim, `sum_{i=a}^{b} f(i) = F(b)`.
struct SymbolicSum<'a> {
    index: char,
    bound: char,
    lo: i32,
    term: &'a str,
    form: &'a str,
}

/// A single written letter that can stand for the index or the upper bound.
/// `x` is the parser's only variable and `e` is Euler's number, so neither
/// may be a free letter here.
fn free_letter(text: &str) -> Option<char> {
    let mut chars = text.trim().chars();
    let letter = chars.next()?;
    if chars.next().is_some() || !letter.is_ascii_alphabetic() {
        return None;
    }
    let lower = letter.to_ascii_lowercase();
    (!matches!(lower, 'x' | 'e')).then_some(lower)
}

/// Reads a symbolic header, or None when the written header belongs to the
/// numeric and series paths instead.
fn parse_symbolic_header(rest: &str) -> Option<SymbolicSum<'_>> {
    let (lower, after_lower) = split_lower(rest)?;
    let (variable, bound) = lower.split_once('=')?;
    let index = free_letter(variable)?;
    let lo = integer(bound.trim()).ok()?;
    if lo.unsigned_abs() > MAX_INDEX as u32 {
        // The numeric lane owns the bound check; fall through to its refusal.
        return None;
    }
    let (upper_text, body) = split_upper(after_lower)?;
    let bound = free_letter(upper_text)?;
    if bound == index {
        // `sum_{n=a}^{n}` mixes the index and the bound; the older lanes own
        // that shape and stay grey rather than guessing.
        return None;
    }
    let (term, form) = split_exact_equality(body.trim())?;
    let (term, form) = (term.trim(), form.trim());
    if term.is_empty() || form.is_empty() {
        return None;
    }
    Some(SymbolicSum {
        index,
        bound,
        lo,
        term,
        form,
    })
}

/// Rewrites the one free letter of a term or closed form to the parser's
/// variable. Another letter, including a second variable, refuses the line.
fn rewrite_letter(text: &str, letter: char) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if c.is_ascii_alphabetic() {
            if c.to_ascii_lowercase() != letter {
                return None;
            }
            out.push('x');
        } else {
            out.push(c);
        }
    }
    Some(out)
}

/// One exact rational polynomial in the rewritten free letter.
fn closed_form_poly(text: &str, letter: char) -> Result<Polynomial, StepError> {
    let rewritten = rewrite_letter(text, letter).ok_or(StepError::SeriesVariable)?;
    if rewritten.is_empty() {
        return Err(StepError::SeriesForm);
    }
    let expr = parse(&rewritten).map_err(|_| StepError::UnsupportedSeries)?;
    let rf = RationalFunction::from_expr(&expr).map_err(|_| StepError::UnsupportedSeries)?;
    if !rf.exclusions.is_empty() {
        return Err(StepError::UnsupportedSeries);
    }
    Polynomial::from_expr(&expr).map_err(|_| StepError::UnsupportedSeries)
}

/// The polynomial `P(x - 1)`, expanded exactly in powers of `x`.
fn shift_by_minus_one(poly: &Polynomial) -> Option<Polynomial> {
    let step = Polynomial::variable()
        .sub(&Polynomial::constant(Rational::ONE))
        .ok()?;
    let mut power = Polynomial::constant(Rational::ONE);
    let mut result = Polynomial::constant(Rational::ZERO);
    let degree = poly.degree().unwrap_or(0);
    for power_at in 0..=degree {
        let term = Polynomial::constant(poly.coeff(power_at))
            .mul(&power)
            .ok()?;
        result = result.add(&term).ok()?;
        if power_at < degree {
            power = power.mul(&step).ok()?;
        }
    }
    Some(result)
}

/// One exact polynomial value at an integer, by Horner's rule.
fn closed_form_value(poly: &Polynomial, at: i128) -> Option<Rational> {
    let point = Rational::from_int(at);
    let degree = poly.degree().unwrap_or(0);
    let mut value = Rational::ZERO;
    for power in (0..=degree).rev() {
        value = value.times(point)?.plus(poly.coeff(power))?;
    }
    Some(value)
}

/// The exact sum of the term from `lo` to `hi`, term by term. The range is
/// bounded by the witness search, never by a sample count.
fn exact_partial_sum(term: &Polynomial, lo: i128, hi: i128) -> Result<Rational, StepError> {
    let mut total = Rational::ZERO;
    let mut at = lo;
    while at <= hi {
        let value = closed_form_value(term, at).ok_or(StepError::Overflow)?;
        total = total.plus(value).ok_or(StepError::Overflow)?;
        at += 1;
    }
    Ok(total)
}

/// Judges one symbolic closed-form claim, or returns None when the header is
/// not that shape.
fn check_symbolic_sum(rest: &str) -> Option<Result<SeriesCheck, StepError>> {
    let sum = parse_symbolic_header(rest)?;
    Some(closed_form_claim(&sum))
}

/// Proves `sum_{i=a}^{b} f(i) = F(b)` by exact polynomial identity: the
/// empty sum `F(a - 1)` vanishes and `F(k) - F(k - 1)` is exactly `f(k)`.
/// A failure is red with one exact integer bound, never a sample.
fn closed_form_claim(sum: &SymbolicSum) -> Result<SeriesCheck, StepError> {
    let term = closed_form_poly(sum.term, sum.index)?;
    let form = closed_form_poly(sum.form, sum.bound)?;
    if term.degree().unwrap_or(0) > MAX_CLOSED_FORM_DEGREE
        || form.degree().unwrap_or(0) > MAX_CLOSED_FORM_DEGREE
    {
        return Err(StepError::SeriesRange);
    }
    let shifted = shift_by_minus_one(&form).ok_or(StepError::Overflow)?;
    let recurrence = form
        .sub(&shifted)
        .and_then(|step| step.sub(&term))
        .map_err(|_| StepError::Overflow)?;
    let base = closed_form_value(&form, i128::from(sum.lo) - 1).ok_or(StepError::Overflow)?;
    if recurrence.is_zero() && base.is_zero() {
        return Ok(SeriesCheck::Right(SeriesResult::ClosedForm {
            index: sum.index,
            bound: sum.bound,
        }));
    }
    // The exact gap at a bound `n` is `F(a - 1) + sum_{k=a..n} delta(k)`, a
    // polynomial in `n` of degree at most `deg delta + 1`. It cannot be the
    // zero polynomial here, because the proven case returned above, so of
    // `deg delta + 2` consecutive bounds at least one has a nonzero gap.
    // The first such bound is the witness, and the gap at it is exactly the
    // two values reported.
    let degree = recurrence.degree().unwrap_or(0);
    let mut witness = None;
    for step in 0..=degree + 1 {
        let at = i128::from(sum.lo) + i128::try_from(step).map_err(|_| StepError::Overflow)?;
        let actual = exact_partial_sum(&term, i128::from(sum.lo), at)?;
        let claimed = closed_form_value(&form, at).ok_or(StepError::Overflow)?;
        if actual != claimed {
            witness = Some((at, actual, claimed));
            break;
        }
    }
    let (at, actual, claimed) = witness.ok_or(StepError::UnsupportedSeries)?;
    Ok(SeriesCheck::Wrong {
        evidence: SeriesEvidence::ClosedForm {
            at,
            actual,
            claimed,
        },
    })
}

fn check_sum_claim(input: &str) -> Result<SeriesCheck, StepError> {
    let rest = series_rest(input).ok_or(StepError::SeriesForm)?;
    if let Some(result) = check_symbolic_sum(rest) {
        return result;
    }
    let header = parse_header(rest)?;
    let (term, claim) = split_claim(header.body)?;
    match header.hi {
        Some(hi) => check_finite_sum(header.lo, hi, header.index, term, claim),
        None => check_series(header.lo, header.index, term, claim),
    }
}

/// Checks one sequence, finite-sum or series claim exactly. Infinite series
/// are judged only by an exact closed form, the documented p-series and
/// alternating-series rules, the exact ratio test, the telescoping family's
/// partial-sum algebra, or the term test's exact divergence. Every other
/// term stays grey; a partial sum is never evidence.
pub fn series_claim(input: &str) -> Result<SeriesCheck, StepError> {
    if input.trim_start().starts_with("sequence") {
        return check_sequence_claim(input);
    }
    check_sum_claim(input)
}
