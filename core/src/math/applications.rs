use super::*;

/// One open interval. Missing bounds are unbounded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OpenSpan {
    lo: Option<Rational>,
    hi: Option<Rational>,
}

impl OpenSpan {
    fn contains(&self, at: Rational) -> Result<bool, StepError> {
        if let Some(lo) = self.lo {
            if compare(at, lo)? != Ordering::Greater {
                return Ok(false);
            }
        }
        if let Some(hi) = self.hi {
            if compare(at, hi)? != Ordering::Less {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A function's exact monotonic regions. `interior` holds critical points
/// where the derivative keeps the same sign on both sides, so the point is
/// inside the monotonic interval even though the derivative is zero there.
struct Regions {
    spans: Vec<OpenSpan>,
    interior: Vec<Rational>,
}

impl Regions {
    fn contains(&self, at: Rational) -> Result<bool, StepError> {
        if self.interior.contains(&at) {
            return Ok(true);
        }
        for span in &self.spans {
            if span.contains(at)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Whether a line is a bounded calculus application claim. Malformed lines
/// still count: they must be refused by this lane rather than fall through to
/// algebra and be judged differently.
pub fn is_application_claim(input: &str) -> bool {
    let text = input.trim();
    text.starts_with("tangent of ")
        || text.starts_with("tangent to ")
        || local_parts(text).is_some()
        || absolute_parts(text).is_some()
        || monotonic_parts(text).is_some()
        || concave_parts(text).is_some()
        || inflection_parts(text).is_some()
        || critical_parts(text).is_some()
        // Worded and shorthand claims (`critical points at x = 1`,
        // `f increasing on ...`, `absolute max = 2 at x = 2`) are judged
        // by normalising them into the forms above; the shape check is
        // strict enough that ordinary prose never enters this lane.
        || super::worded::is_worded_claim(text)
}

fn local_parts(input: &str) -> Option<(&str, &str, ExtremumKind)> {
    for (word, kind) in [
        (" has a local minimum at x = ", ExtremumKind::Minimum),
        (" has a local maximum at x = ", ExtremumKind::Maximum),
        (" has a minimum at x = ", ExtremumKind::Minimum),
        (" has a maximum at x = ", ExtremumKind::Maximum),
    ] {
        if let Some((body, at)) = input.split_once(word) {
            return Some((body.trim(), at.trim(), kind));
        }
    }
    None
}

fn absolute_parts(input: &str) -> Option<(&str, &str, &str, &str, ExtremumKind)> {
    let (body, rest) = input.split_once(" on [")?;
    let (interval, rest) = rest.split_once("] has ")?;
    let (kind, rest) = if let Some(rest) = rest.strip_prefix("maximum ") {
        (ExtremumKind::Maximum, rest)
    } else {
        let rest = rest.strip_prefix("minimum ")?;
        (ExtremumKind::Minimum, rest)
    };
    let (value, at) = rest.split_once(" at x = ")?;
    Some((
        body.trim(),
        interval.trim(),
        value.trim(),
        at.trim(),
        kind,
    ))
}

fn concave_parts(input: &str) -> Option<(&str, bool, &str)> {
    for (word, up) in [
        (" is concave up on ", true),
        (" is concave down on ", false),
        (" is concave up when ", true),
        (" is concave down when ", false),
    ] {
        if let Some((body, interval)) = input.split_once(word) {
            return Some((body.trim(), up, interval.trim()));
        }
    }
    None
}

fn inflection_parts(input: &str) -> Option<(&str, &str)> {
    for word in [
        " has an inflection point at x = ",
        " has inflection points at x = ",
        " has an inflection point at ",
        " has inflection points at ",
    ] {
        if let Some((body, at)) = input.split_once(word) {
            return Some((body.trim(), at.trim()));
        }
    }
    None
}

fn critical_parts(input: &str) -> Option<(&str, &str)> {
    for word in [" has critical points at x = ", " has critical points at "] {
        if let Some((body, at)) = input.split_once(word) {
            return Some((body.trim(), at.trim()));
        }
    }
    let rest = input.strip_prefix("critical points of ")?;
    for word in [" are x = ", ": x = ", " are ", ": "] {
        if let Some((body, at)) = rest.split_once(word) {
            return Some((body.trim(), at.trim()));
        }
    }
    None
}

/// A point list after `at x =`: `1, x = -1`, `-1 and 1`, or `1` alone.
fn point_list(input: &str) -> Result<Vec<Rational>, StepError> {
    let mut points = Vec::new();
    for segment in input.split(',') {
        for part in segment.split(" and ") {
            let part = part.trim();
            let part = part
                .strip_prefix("x =")
                .or_else(|| part.strip_prefix("x="))
                .unwrap_or(part)
                .trim();
            if part.is_empty() {
                return Err(StepError::ApplicationForm);
            }
            points.push(rational_constant(part)?);
        }
    }
    if points.is_empty() {
        return Err(StepError::ApplicationForm);
    }
    Ok(points)
}

fn monotonic_parts(input: &str) -> Option<(&str, bool, &str)> {
    for (word, increases) in [
        (" is increasing on ", true),
        (" is decreasing on ", false),
        (" increases on ", true),
        (" decreases on ", false),
    ] {
        if let Some((body, interval)) = input.split_once(word) {
            return Some((body.trim(), increases, interval.trim()));
        }
    }
    None
}

fn tangent_parts(input: &str) -> Option<(&str, &str, &str)> {
    let rest = input
        .strip_prefix("tangent of ")
        .or_else(|| input.strip_prefix("tangent to "))?;
    let (body, rest) = rest.split_once(" at x = ")?;
    let (at, line) = rest.split_once(" is y = ")?;
    Some((body.trim(), at.trim(), line.trim()))
}

fn rational_constant(input: &str) -> Result<Rational, StepError> {
    let expr = parse(input).map_err(StepError::Parse)?;
    if expr.names_x() {
        return Err(StepError::ApplicationForm);
    }
    expr.constant().ok_or(StepError::ApplicationForm)
}

fn exact_function(input: &str) -> Result<RationalFunction, StepError> {
    let expr = parse(input).map_err(StepError::Parse)?;
    if expr.has_special() {
        return Err(StepError::UnsupportedApplication);
    }
    RationalFunction::from_expr(&expr).map_err(|error| match error {
        CanonError::NotPolynomial => StepError::UnsupportedApplication,
        other => StepError::Canon(other),
    })
}

/// An exact value at a point, honoring the written exclusions that survive
/// cancellation. A point where any written denominator is zero has no value.
fn value_at(function: &RationalFunction, at: Rational) -> Option<Rational> {
    for exclusion in &function.exclusions {
        if exclusion.evaluate(at).is_some_and(|value| value.is_zero()) {
            return None;
        }
    }
    exact_value(function, at)
}

fn sign(value: Rational) -> Ordering {
    value.numer().cmp(&0)
}

/// Every rational root of a restriction, or a refusal when a real root is
/// irrational. A sign boundary that cannot be written exactly has no interval
/// representation here.
fn exact_roots(poly: &Polynomial) -> Result<Vec<Rational>, StepError> {
    if poly.is_zero() || poly.degree().unwrap_or(0) < 1 {
        return Ok(Vec::new());
    }
    let squarefree = poly.squarefree().map_err(StepError::Canon)?;
    let real = squarefree.real_roots().map_err(StepError::Canon)?;
    let mut roots = rational_roots(&squarefree).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    if roots.len() != real {
        return Err(StepError::UnsupportedApplication);
    }
    Ok(roots)
}

fn sturm_variations(chain: &[Polynomial], at: Rational) -> Result<usize, StepError> {
    let mut last = None;
    let mut changes = 0;
    for link in chain {
        let value = link.evaluate(at).ok_or(StepError::Overflow)?;
        if value.is_zero() {
            continue;
        }
        let current = sign(value);
        if last.is_some_and(|previous| previous != current) {
            changes += 1;
        }
        last = Some(current);
    }
    Ok(changes)
}

/// Distinct real roots of `poly` strictly inside `(lo, hi)` by Sturm's
/// theorem. Endpoint roots are divided out first, so they are not counted.
pub(super) fn roots_between(poly: &Polynomial, lo: Rational, hi: Rational) -> Result<usize, StepError> {
    let mut reduced = poly.squarefree().map_err(StepError::Canon)?;
    if reduced.degree().unwrap_or(0) < 1 {
        return Ok(0);
    }
    let x = Polynomial::variable();
    for endpoint in [lo, hi] {
        if reduced
            .evaluate(endpoint)
            .is_some_and(|value| value.is_zero())
        {
            let factor = x
                .sub(&Polynomial::constant(endpoint))
                .map_err(StepError::Canon)?;
            reduced = reduced.div_exact(&factor).map_err(StepError::Canon)?;
        }
    }
    if reduced.degree().unwrap_or(0) < 1 {
        return Ok(0);
    }
    let mut chain = vec![
        reduced.scaled().map_err(StepError::Canon)?,
        reduced.derivative().map_err(StepError::Canon)?.scaled().map_err(StepError::Canon)?,
    ];
    while chain.last().and_then(|link| link.degree()).unwrap_or(0) > 0 {
        let n = chain.len();
        let remainder = chain[n - 2]
            .div_rem(&chain[n - 1])
            .map_err(StepError::Canon)?
            .1;
        if remainder.is_zero() {
            return Err(StepError::Canon(CanonError::NotSquarefree));
        }
        chain.push(remainder.neg().map_err(StepError::Canon)?.scaled().map_err(StepError::Canon)?);
    }
    let left = sturm_variations(&chain, lo)?;
    let right = sturm_variations(&chain, hi)?;
    Ok(left.saturating_sub(right))
}

fn interval_restrictions(function: &RationalFunction) -> Vec<&Polynomial> {
    let mut restrictions: Vec<&Polynomial> = Vec::new();
    if function.denominator.degree().unwrap_or(0) > 0 {
        restrictions.push(&function.denominator);
    }
    for exclusion in &function.exclusions {
        if exclusion.degree().unwrap_or(0) > 0 {
            restrictions.push(exclusion);
        }
    }
    restrictions
}

fn root_multiplicity(poly: &Polynomial, at: Rational) -> Result<usize, StepError> {
    let factor = Polynomial::variable()
        .sub(&Polynomial::constant(at))
        .map_err(StepError::Canon)?;
    let mut current = poly.clone();
    let mut count = 0;
    while current.degree().unwrap_or(0) >= 1 {
        let (quotient, remainder) = current.div_rem(&factor).map_err(StepError::Canon)?;
        if !remainder.is_zero() {
            break;
        }
        current = quotient;
        count += 1;
        if count > 64 {
            return Err(StepError::Overflow);
        }
    }
    Ok(count)
}

/// The derivative's sign immediately left and right of an exact point where
/// the derivative is zero. Multiplicity parity decides the sign change without
/// sampling or approximating the function.
fn signs_around(
    derivative: &RationalFunction,
    at: Rational,
) -> Result<(Ordering, Ordering), StepError> {
    let denominator = derivative
        .denominator
        .evaluate(at)
        .ok_or(StepError::Overflow)?;
    if denominator.is_zero()
        || derivative
            .exclusions
            .iter()
            .any(|exclusion| exclusion.evaluate(at).is_some_and(|value| value.is_zero()))
    {
        return Err(StepError::Undefined);
    }
    let numerator = &derivative.numerator;
    if numerator.evaluate(at).is_none_or(|value| !value.is_zero()) {
        return Err(StepError::ApplicationForm);
    }
    let multiplicity = root_multiplicity(numerator, at)?;
    if multiplicity == 0 {
        return Err(StepError::ApplicationForm);
    }
    let factor = Polynomial::variable()
        .sub(&Polynomial::constant(at))
        .map_err(StepError::Canon)?;
    let mut residual = numerator.clone();
    for _ in 0..multiplicity {
        residual = residual.div_exact(&factor).map_err(StepError::Canon)?;
    }
    let residual_sign = sign(residual.evaluate(at).ok_or(StepError::Overflow)?);
    let denominator_sign = sign(denominator);
    let right = if residual_sign == denominator_sign {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    let left = if multiplicity % 2 == 0 {
        right
    } else {
        right.reverse()
    };
    Ok((left, right))
}

fn test_point(lo: Option<Rational>, hi: Option<Rational>) -> Result<Rational, StepError> {
    match (lo, hi) {
        (Some(lo), Some(hi)) => lo.plus(hi).and_then(|sum| sum.over(Rational::from_int(2))).ok_or(StepError::Overflow),
        (Some(lo), None) => lo.plus(Rational::ONE).ok_or(StepError::Overflow),
        (None, Some(hi)) => hi.minus(Rational::ONE).ok_or(StepError::Overflow),
        (None, None) => Ok(Rational::ZERO),
    }
}

/// The exact regions where the derivative is positive or negative. Every
/// boundary must be rational; a critical point or pole with an irrational
/// coordinate refuses the whole claim rather than guessing an interval.
fn regions(function: &RationalFunction, want_positive: bool) -> Result<Regions, StepError> {
    let derivative = function.derivative().map_err(StepError::Canon)?;
    if derivative.numerator.is_zero() {
        return Err(StepError::UnsupportedApplication);
    }
    let mut boundaries = Vec::new();
    let mut undefined = Vec::new();
    let mut critical = Vec::new();
    for root in exact_roots(&derivative.numerator)? {
        boundaries.push(root);
        critical.push(root);
    }
    for root in exact_roots(&derivative.denominator)? {
        boundaries.push(root);
        undefined.push(root);
    }
    for exclusion in &derivative.exclusions {
        for root in exact_roots(exclusion)? {
            boundaries.push(root);
            undefined.push(root);
        }
    }
    sort_rationals(&mut boundaries)?;
    boundaries.dedup();
    let mut spans = Vec::new();
    let mut side = Vec::new();
    for i in 0..=boundaries.len() {
        let lo = if i == 0 {
            None
        } else {
            Some(boundaries[i - 1])
        };
        let hi = if i == boundaries.len() {
            None
        } else {
            Some(boundaries[i])
        };
        let at = test_point(lo, hi)?;
        let numerator = derivative
            .numerator
            .evaluate(at)
            .ok_or(StepError::Overflow)?;
        let denominator = derivative
            .denominator
            .evaluate(at)
            .ok_or(StepError::Overflow)?;
        if denominator.is_zero() {
            return Err(StepError::UnsupportedApplication);
        }
        let positive = sign(numerator) == sign(denominator);
        if positive == want_positive {
            spans.push(OpenSpan { lo, hi });
            side.push(true);
        } else {
            side.push(false);
        }
    }
    let mut interior = Vec::new();
    for point in critical {
        if undefined.contains(&point) {
            continue;
        }
        let Some(index) = boundaries.iter().position(|value| *value == point) else {
            continue;
        };
        if index + 1 < side.len() && side[index] && side[index + 1] {
            interior.push(point);
        }
    }
    Ok(Regions { spans, interior })
}

fn claimed_spans(input: &str) -> Result<Vec<Span>, StepError> {
    if input == "all real x" || input == "all x" {
        return Ok(vec![Span::all()]);
    }
    if let Some(spans) = interval_spans(input) {
        return Ok(spans);
    }
    match parse_relation_line(input)? {
        LineSet::Inequality(set) => Ok(set.spans),
        LineSet::Equation(_) => Err(StepError::ApplicationForm),
    }
}

/// Interval notation `(0, inf)`, `[0, inf)`, several spans joined by commas
/// or `or`. Bounds are exact constants; an infinite end is unbounded.
/// `None` when the text is not interval notation at all.
fn interval_spans(input: &str) -> Option<Vec<Span>> {
    let bound = |text: &str| -> Option<Option<Rational>> {
        let text = text.trim();
        let lowered = text.to_lowercase();
        let infinite = matches!(lowered.as_str(), "inf" | "+inf" | "infinity" | "∞")
            || matches!(lowered.as_str(), "-inf" | "-infinity" | "−inf" | "-∞" | "−∞");
        if infinite {
            return Some(None);
        }
        rational_constant(text).ok().map(Some)
    };
    let chars: Vec<char> = input.chars().collect();
    let mut spans = Vec::new();
    let mut at = 0usize;
    loop {
        while at < chars.len() && chars[at].is_whitespace() {
            at += 1;
        }
        if at > 0 && spans.is_empty() {
            return None;
        }
        if at >= chars.len() {
            break;
        }
        if !spans.is_empty() {
            // Separator between spans: comma or the word `or`.
            if chars[at] == ',' {
                at += 1;
            } else if chars[at] == 'o'
                && chars.get(at + 1) == Some(&'r')
                && chars
                    .get(at + 2)
                    .is_none_or(|c| c.is_whitespace() || *c == '(' || *c == '[')
            {
                at += 2;
            } else {
                return None;
            }
            while at < chars.len() && chars[at].is_whitespace() {
                at += 1;
            }
            if at >= chars.len() {
                return None;
            }
        }
        let lo_closed = match chars.get(at) {
            Some('(') => false,
            Some('[') => true,
            _ => return None,
        };
        let mut depth = 0i32;
        let mut close = None;
        let mut i = at;
        while i < chars.len() {
            match chars[i] {
                '(' | '[' => depth += 1,
                ')' | ']' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(i);
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        let close = close?;
        let hi_closed = chars[close] == ']';
        let inner: String = chars[at + 1..close].iter().collect();
        let (lo_text, hi_text) = inner.split_once(',')?;
        if hi_text.contains(',') {
            return None;
        }
        spans.push(Span {
            lo: bound(lo_text)?,
            lo_closed,
            hi: bound(hi_text)?,
            hi_closed,
        });
        at = close + 1;
        if spans.len() > 8 {
            return None;
        }
    }
    (!spans.is_empty()).then_some(spans)
}

fn candidate_points(computed: &Regions, claimed: &[Span]) -> Result<Vec<Rational>, StepError> {
    let mut points = Vec::new();
    for span in &computed.spans {
        for bound in [span.lo, span.hi].into_iter().flatten() {
            points.push(bound);
        }
    }
    for span in claimed {
        for bound in [span.lo, span.hi].into_iter().flatten() {
            points.push(bound);
        }
    }
    points.push(Rational::ZERO);
    sort_rationals(&mut points)?;
    points.dedup();
    let mut candidates = Vec::new();
    for point in &points {
        candidates.push(*point);
        candidates.push(point.minus(Rational::ONE).ok_or(StepError::Overflow)?);
        candidates.push(point.plus(Rational::ONE).ok_or(StepError::Overflow)?);
    }
    for pair in points.windows(2) {
        candidates.push(
            pair[0]
                .plus(pair[1])
                .and_then(|sum| sum.over(Rational::from_int(2)))
                .ok_or(StepError::Overflow)?,
        );
    }
    sort_rationals(&mut candidates)?;
    candidates.dedup();
    Ok(candidates)
}

fn claimed_contains(claimed: &[Span], at: Rational) -> Result<bool, StepError> {
    for span in claimed {
        if span.contains(at)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A point where the derivative is zero is a boundary convention, not a
/// monotonic difference: including or omitting a critical endpoint both yield
/// a true monotonicity statement. Domain holes are not ignored.
fn stationary(function: &RationalFunction, at: Rational) -> bool {
    let Ok(derivative) = function.derivative() else {
        return false;
    };
    value_at(&derivative, at) == Some(Rational::ZERO)
}

/// Whether `at` sits on the boundary of at least one monotonic region in
/// `computed`. An isolated stationary point with no adjacent monotonic region
/// (such as `x^3 is decreasing on 0 <= x <= 0`) is never a boundary convention.
fn borders_computed(computed: &Regions, at: Rational) -> bool {
    computed
        .spans
        .iter()
        .any(|span| span.lo == Some(at) || span.hi == Some(at))
}

fn compare_regions(
    function: &RationalFunction,
    computed: &Regions,
    claimed: &[Span],
    increases: bool,
) -> Result<ApplicationCheck, StepError> {
    let candidates = candidate_points(computed, claimed)?;
    // Report an over-broad inclusion first: it is the more serious error, and
    // it names a hole or a point with the opposite sign. A merely partial
    // claim says nothing false, so it is grey and names what it leaves out.
    for at in &candidates {
        if claimed_contains(claimed, *at)?
            && !computed.contains(*at)?
            && !(stationary(function, *at) && borders_computed(computed, *at))
        {
            return Ok(ApplicationCheck::Wrong {
                evidence: ApplicationEvidence::MonotonicExtra {
                    at: *at,
                    increases,
                },
            });
        }
    }
    for at in &candidates {
        if computed.contains(*at)?
            && !claimed_contains(claimed, *at)?
            && !(stationary(function, *at) && borders_computed(computed, *at))
        {
            return Err(StepError::LeavesOut { at: *at });
        }
    }
    Ok(ApplicationCheck::Right)
}

fn check_tangent(body: &str, at: &str, line: &str) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let at = rational_constant(at)?;
    let value = value_at(&function, at).ok_or(StepError::Undefined)?;
    let derivative = function.derivative().map_err(StepError::Canon)?;
    let slope = value_at(&derivative, at).ok_or(StepError::Undefined)?;
    let intercept = value
        .minus(slope.times(at).ok_or(StepError::Overflow)?)
        .ok_or(StepError::Overflow)?;
    let claimed = exact_function(line)?;
    if claimed.denominator.degree().unwrap_or(0) != 0 || !claimed.exclusions.is_empty() {
        return Err(StepError::ApplicationForm);
    }
    let divisor = claimed.denominator.coeff(0);
    if divisor.is_zero() || claimed.numerator.degree().unwrap_or(0) > 1 {
        return Err(StepError::ApplicationForm);
    }
    let claimed_slope = claimed
        .numerator
        .coeff(1)
        .over(divisor)
        .ok_or(StepError::Overflow)?;
    let claimed_intercept = claimed
        .numerator
        .coeff(0)
        .over(divisor)
        .ok_or(StepError::Overflow)?;
    if claimed_slope == slope && claimed_intercept == intercept {
        return Ok(ApplicationCheck::Right);
    }
    Ok(ApplicationCheck::Wrong {
        evidence: ApplicationEvidence::Tangent {
            at,
            slope,
            intercept,
        },
    })
}

fn check_monotonic(body: &str, increases: bool, interval: &str) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let computed = regions(&function, increases)?;
    let claimed = claimed_spans(interval)?;
    compare_regions(&function, &computed, &claimed, increases)
}

fn check_local(body: &str, at: &str, kind: ExtremumKind) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let at = rational_constant(at)?;
    if value_at(&function, at).is_none() {
        return Err(StepError::Undefined);
    }
    let derivative = function.derivative().map_err(StepError::Canon)?;
    let Some(slope) = value_at(&derivative, at) else {
        return Err(StepError::Undefined);
    };
    if !slope.is_zero() {
        return Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::NotCritical { at, slope },
        });
    }
    if derivative.numerator.is_zero() {
        return Err(StepError::UnsupportedApplication);
    }
    let (left, right) = signs_around(&derivative, at)?;
    let holds = match kind {
        ExtremumKind::Minimum => left == Ordering::Less && right == Ordering::Greater,
        ExtremumKind::Maximum => left == Ordering::Greater && right == Ordering::Less,
    };
    if holds {
        return Ok(ApplicationCheck::Right);
    }
    Ok(ApplicationCheck::Wrong {
        evidence: ApplicationEvidence::NoExtremum { at },
    })
}

fn check_absolute(
    body: &str,
    interval: &str,
    value: &str,
    at: &str,
    kind: ExtremumKind,
) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let (left, right) = interval
        .split_once(',')
        .ok_or(StepError::ApplicationForm)?;
    let lo = rational_constant(left)?;
    let hi = rational_constant(right)?;
    if compare(lo, hi)? != Ordering::Less {
        return Err(StepError::UnsupportedApplication);
    }
    for restriction in interval_restrictions(&function) {
        if restriction
            .evaluate(lo)
            .is_some_and(|at| at.is_zero())
            || restriction
                .evaluate(hi)
                .is_some_and(|at| at.is_zero())
            || roots_between(restriction, lo, hi)? > 0
        {
            return Err(StepError::UnsupportedApplication);
        }
    }
    let derivative = function.derivative().map_err(StepError::Canon)?;
    let mut critical = Vec::new();
    if !derivative.numerator.is_zero() {
        let squarefree = derivative
            .numerator
            .squarefree()
            .map_err(StepError::Canon)?;
        let real = roots_between(&squarefree, lo, hi)?;
        critical = rational_roots(&squarefree).map_err(StepError::Canon)?;
        sort_rationals(&mut critical)?;
        critical.dedup();
        critical.retain(|point| {
            compare(*point, lo).is_ok_and(|order| order == Ordering::Greater)
                && compare(*point, hi).is_ok_and(|order| order == Ordering::Less)
        });
        if critical.len() != real {
            return Err(StepError::UnsupportedApplication);
        }
    }
    let mut candidates = critical;
    candidates.push(lo);
    candidates.push(hi);
    sort_rationals(&mut candidates)?;
    candidates.dedup();
    let mut extreme: Option<Rational> = None;
    for point in candidates {
        let value = value_at(&function, point).ok_or(StepError::Undefined)?;
        extreme = Some(match (extreme, kind) {
            (None, _) => value,
            (Some(best), ExtremumKind::Maximum) => {
                if compare(value, best)? == Ordering::Greater {
                    value
                } else {
                    best
                }
            }
            (Some(best), ExtremumKind::Minimum) => {
                if compare(value, best)? == Ordering::Less {
                    value
                } else {
                    best
                }
            }
        });
    }
    let actual = extreme.ok_or(StepError::UnsupportedApplication)?;
    let claimed = rational_constant(value)?;
    if claimed != actual {
        return Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::ExtremumValue { kind, value: actual },
        });
    }
    let at = rational_constant(at)?;
    if compare(at, lo)? == Ordering::Less || compare(at, hi)? == Ordering::Greater {
        return Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::ExtremumOutside { at },
        });
    }
    let shown = value_at(&function, at);
    if shown != Some(actual) {
        let Some(shown) = shown else {
            return Err(StepError::Undefined);
        };
        return Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::ExtremumPoint { at, value: shown },
        });
    }
    Ok(ApplicationCheck::Right)
}

/// Checks one bounded calculus application claim exactly. Every accepted form
/// is a polynomial or rational function over exact rational points and
/// intervals; any irrational boundary, pole or critical point is refused
/// rather than sampled.
fn check_concave(body: &str, up: bool, interval: &str) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let first = function.derivative().map_err(StepError::Canon)?;
    let second = first.derivative().map_err(StepError::Canon)?;
    if second.numerator.is_zero() {
        return Err(StepError::UnsupportedApplication);
    }
    let computed = regions(&first, up)?;
    let claimed = claimed_spans(interval)?;
    let candidates = candidate_points(&computed, &claimed)?;
    // Over-broad inclusions first, as in `compare_regions`: a claimed point
    // with the opposite second-derivative sign, or where the function is
    // not defined, refutes the claim. A zero is a boundary convention.
    for at in &candidates {
        if !claimed_contains(&claimed, *at)? {
            continue;
        }
        if value_at(&function, *at).is_none() {
            return Ok(ApplicationCheck::Wrong {
                evidence: ApplicationEvidence::ConcaveExtra { at: *at, up },
            });
        }
        if let Some(value) = value_at(&second, *at) {
            let order = sign(value);
            let opposite = (order == Ordering::Less) == up;
            if opposite && order != Ordering::Equal {
                return Ok(ApplicationCheck::Wrong {
                    evidence: ApplicationEvidence::ConcaveExtra { at: *at, up },
                });
            }
        }
    }
    for at in &candidates {
        if claimed_contains(&claimed, *at)? {
            continue;
        }
        if let Some(value) = value_at(&second, *at) {
            let order = sign(value);
            let claimed_way = (order == Ordering::Greater) == up;
            if claimed_way && order != Ordering::Equal {
                return Err(StepError::LeavesOut { at: *at });
            }
        }
    }
    Ok(ApplicationCheck::Right)
}

/// Every exact inflection point: a rational root of the second derivative
/// where the function is defined and the second derivative changes sign.
/// Refused (inherited from `exact_roots`) when a root is irrational.
fn inflection_points(
    function: &RationalFunction,
    second: &RationalFunction,
) -> Result<Vec<Rational>, StepError> {
    let mut points = Vec::new();
    for at in exact_roots(&second.numerator)? {
        if value_at(function, at).is_none() {
            continue;
        }
        match signs_around(second, at) {
            Ok((left, right)) if left != right => points.push(at),
            Ok(_) => {}
            Err(StepError::Undefined) => {}
            Err(error) => return Err(error),
        }
    }
    Ok(points)
}

fn check_inflection(body: &str, at: &str) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let claimed = point_list(at)?;
    let first = function.derivative().map_err(StepError::Canon)?;
    let second = first.derivative().map_err(StepError::Canon)?;
    if second.numerator.is_zero() {
        return Err(StepError::UnsupportedApplication);
    }
    let actual = inflection_points(&function, &second)?;
    for at in &claimed {
        if actual.contains(at) {
            continue;
        }
        // The evidence must itself be true: only blame the sign where the
        // function and its second derivative are both defined; elsewhere
        // the claim stays grey.
        if value_at(&function, *at).is_none() || value_at(&second, *at).is_none() {
            return Err(StepError::Undefined);
        }
        return Ok(ApplicationCheck::Wrong {
            evidence: ApplicationEvidence::NoInflection { at: *at },
        });
    }
    for at in &actual {
        if !claimed.contains(at) {
            return Err(StepError::LeavesOut { at: *at });
        }
    }
    Ok(ApplicationCheck::Right)
}

/// Every exact critical point: a rational root of the derivative where the
/// function is defined, plus points where the function is defined but the
/// derivative is not. Refused when any boundary root is irrational.
fn critical_points(
    function: &RationalFunction,
    derivative: &RationalFunction,
) -> Result<Vec<Rational>, StepError> {
    let mut points = Vec::new();
    for at in exact_roots(&derivative.numerator)? {
        if value_at(function, at).is_some() {
            points.push(at);
        }
    }
    let mut undefined = exact_roots(&derivative.denominator)?;
    for exclusion in &derivative.exclusions {
        undefined.extend(exact_roots(exclusion)?);
    }
    for at in undefined {
        if !points.contains(&at)
            && value_at(function, at).is_some()
            && value_at(derivative, at).is_none()
        {
            points.push(at);
        }
    }
    sort_rationals(&mut points)?;
    points.dedup();
    Ok(points)
}

fn check_critical(body: &str, at: &str) -> Result<ApplicationCheck, StepError> {
    let function = exact_function(body)?;
    let claimed = point_list(at)?;
    let derivative = function.derivative().map_err(StepError::Canon)?;
    if derivative.numerator.is_zero() {
        return Err(StepError::UnsupportedApplication);
    }
    let actual = critical_points(&function, &derivative)?;
    for at in &claimed {
        if !actual.contains(at) {
            return Ok(ApplicationCheck::Wrong {
                evidence: ApplicationEvidence::CriticalExtra { at: *at },
            });
        }
    }
    for at in &actual {
        if !claimed.contains(at) {
            return Err(StepError::LeavesOut { at: *at });
        }
    }
    Ok(ApplicationCheck::Right)
}

pub fn application_claim(input: &str) -> Result<ApplicationCheck, StepError> {
    let text = input.trim();
    if let Some((body, interval, value, at, kind)) = absolute_parts(text) {
        return check_absolute(body, interval, value, at, kind);
    }
    if let Some((body, at, kind)) = local_parts(text) {
        return check_local(body, at, kind);
    }
    if let Some((body, increases, interval)) = monotonic_parts(text) {
        return check_monotonic(body, increases, interval);
    }
    if let Some((body, up, interval)) = concave_parts(text) {
        return check_concave(body, up, interval);
    }
    if let Some((body, at)) = inflection_parts(text) {
        return check_inflection(body, at);
    }
    if let Some((body, at)) = critical_parts(text) {
        return check_critical(body, at);
    }
    if let Some((body, at, line)) = tangent_parts(text) {
        return check_tangent(body, at, line);
    }
    Err(StepError::ApplicationForm)
}
