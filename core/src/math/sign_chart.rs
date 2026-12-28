//! Sign charts and rational-function claims read from the box.
//!
//! A `signs:` chart is judged against the one rational or polynomial
//! inequality stated in the same box: its breakpoints must be exactly
//! the expression's roots and poles, each interval's sign is sampled
//! at an exact rational point, and an endpoint bracket is right only
//! when the point is defined and satisfies the inequality (a pole is
//! never included). A chart that omits a breakpoint stays grey. The
//! solution line after a chart is compared with the exact solution
//! set of the stated inequality.
//!
//! `domain:`, `vertical asymptote:`, `horizontal asymptote:` and
//! `hole:` claims are judged against the one rational function given
//! in the box (`given f(x) = ...`), with written exclusions kept, so
//! a cancelled factor is a hole, not a pole, and still leaves the
//! domain. Anything whose boundary is irrational stays grey.

use std::cmp::Ordering;

use super::algebra::{defined_at, rational_roots, Polynomial, RationalFunction};
use super::conics::split_top_commas;
use super::evidence::{IntegralEvidence, PrecalcEvidence};
use super::inequality::{compare, midpoint, relation_ops, sort_rationals, InequalitySet, Op, Rel, Span};
use super::*;
use super::parser::parse;
use super::relation::parse_relation_line;
use super::{split_exact_equality, MethodCheck, StepError};
use crate::math::Rational;

/// The rational constant an expression denotes, if it is one.
fn rational_of(text: &str) -> Option<Rational> {
    fn of(expr: &Expr) -> Option<Rational> {
        match expr {
            Expr::Number(v) => Some(*v),
            Expr::Neg(inner) => of(inner).and_then(|v| v.negated()),
            _ => None,
        }
    }
    let expr = parse(text.trim()).ok()?;
    if expr.has_special() {
        return None;
    }
    of(&expr)
}

fn rational_text(q: Rational) -> String {
    if q.denom() == 1 {
        q.numer().to_string()
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

/// Parses a text side into a rational function, refusing anything
/// special or non-rational.
fn rational_function_of(text: &str) -> Option<RationalFunction> {
    let expr = parse(text.trim()).ok()?;
    if expr.has_special() {
        return None;
    }
    RationalFunction::from_expr(&expr).ok()
}

/// Every distinct rational root of `poly`, provided every real root
/// is rational; `None` asks for grey.
fn all_rational_roots(poly: &Polynomial) -> Option<Vec<Rational>> {
    if poly.is_zero() {
        return None;
    }
    let squarefree = poly.squarefree().ok()?;
    let mut roots = rational_roots(&squarefree).ok()?;
    let real = squarefree.real_roots().ok()?;
    if real != roots.len() {
        return None;
    }
    sort_rationals(&mut roots).ok()?;
    roots.dedup();
    Some(roots)
}

/// The multiplicity of `root` in `poly`, with the quotient.
fn multiplicity(poly: &Polynomial, root: Rational) -> Option<(usize, Polynomial)> {
    let factor = Polynomial::variable().sub(&Polynomial::constant(root)).ok()?;
    let mut rest = poly.clone();
    let mut count = 0usize;
    while rest
        .evaluate(root)
        .is_some_and(|value| value.is_zero())
    {
        rest = rest.div_exact(&factor).ok()?;
        count += 1;
        if count > 64 {
            return None;
        }
    }
    Some((count, rest))
}

/// All real roots of every written constraint of `function`:
/// denominator roots plus exclusion roots, each with multiplicity in
/// the stored numerator and denominator.
struct FunctionFacts {
    exclusions: Vec<Rational>,
    poles: Vec<Rational>,
    holes: Vec<(Rational, Rational)>,
    horizontal: Option<Rational>,
}

fn function_facts(function: &RationalFunction) -> Option<FunctionFacts> {
    // Whether the zero function runs along an asymptote is a matter of words.
    if function.numerator.is_zero() {
        return None;
    }
    let mut exclusions: Vec<Rational> = Vec::new();
    let den_roots = all_rational_roots(&function.denominator)?;
    exclusions.extend(den_roots);
    for poly in &function.exclusions {
        exclusions.extend(all_rational_roots(poly)?);
    }
    sort_rationals(&mut exclusions).ok()?;
    exclusions.dedup();
    let mut poles = Vec::new();
    let mut holes = Vec::new();
    for &root in &exclusions {
        let (num_mult, num_rest) = multiplicity(&function.numerator, root)?;
        let (den_mult, den_rest) = multiplicity(&function.denominator, root)?;
        if den_mult > num_mult {
            poles.push(root);
        } else {
            // Removable: cancel the common part, if any is left to cancel,
            // and read the value.
            let mut num = function.numerator.clone();
            let mut den = function.denominator.clone();
            for _ in 0..den_mult {
                let factor = Polynomial::variable().sub(&Polynomial::constant(root)).ok()?;
                num = num.div_exact(&factor).ok()?;
                den = den.div_exact(&factor).ok()?;
            }
            let _ = (num_rest, den_rest);
            let n = num.evaluate(root)?;
            let d = den.evaluate(root)?;
            if d.is_zero() {
                poles.push(root);
            } else {
                holes.push((root, n.over(d)?));
            }
        }
    }
    let horizontal = match (function.numerator.degree(), function.denominator.degree()) {
        (Some(nd), Some(dd)) if nd < dd => Some(Rational::ZERO),
        (Some(nd), Some(dd)) if nd == dd => {
            let lead_n = function.numerator.coeff(nd);
            let lead_d = function.denominator.coeff(dd);
            if lead_d.is_zero() {
                None
            } else {
                Some(lead_n.over(lead_d)?)
            }
        }
        _ => None,
    };
    // Even a constant denominator can retain exclusions from the written
    // expression, e.g. 1/(1/x). The root collection above already rejects
    // an identically zero denominator.
    Some(FunctionFacts {
        exclusions,
        poles,
        holes,
        horizontal,
    })
}

/// Exact sign of a rational function at a point where it is defined.
fn function_sign(function: &RationalFunction, at: Rational) -> Option<Ordering> {
    let num = function.numerator.evaluate(at)?;
    let den = function.denominator.evaluate(at)?;
    if den.is_zero() {
        return None;
    }
    let sign = |q: Rational| {
        if q.numer() < 0 {
            Ordering::Less
        } else if q.is_zero() {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    };
    Some(match (sign(num), sign(den)) {
        (Ordering::Less, Ordering::Less) | (Ordering::Greater, Ordering::Greater) => {
            Ordering::Greater
        }
        (Ordering::Equal, _) => Ordering::Equal,
        _ => Ordering::Less,
    })
}

/// One stated inequality: its difference function, relation, line.
struct StatedInequality {
    delta: RationalFunction,
    rel: Rel,
    line: usize,
}

/// Reads a strict or non-strict inequality line into its difference.
fn parse_stated_inequality(line: &str, at: usize) -> Option<StatedInequality> {
    let ops = relation_ops(line);
    if ops.len() != 1 {
        return None;
    }
    let (start, width, op) = ops[0];
    let rel = match op {
        Op::Lt => Rel::Lt,
        Op::Le => Rel::Le,
        Op::Gt => Rel::Gt,
        Op::Ge => Rel::Ge,
        _ => return None,
    };
    let left = rational_function_of(&line[..start])?;
    let right = rational_function_of(&line[start + width..])?;
    let delta = left.add(&right, true).ok()?;
    Some(StatedInequality { delta, rel, line: at })
}

/// The exact solution set of a stated inequality, when every
/// boundary is rational.
fn solution_set(stated: &StatedInequality) -> Option<InequalitySet> {
    let mut critical: Vec<Rational> = Vec::new();
    critical.extend(all_rational_roots(&stated.delta.numerator)?);
    critical.extend(all_rational_roots(&stated.delta.denominator)?);
    for poly in &stated.delta.exclusions {
        critical.extend(all_rational_roots(poly)?);
    }
    sort_rationals(&mut critical).ok()?;
    critical.dedup();
    if critical.len() > 64 {
        return None;
    }
    let mut spans = Vec::new();
    for i in 0..=critical.len() {
        let sample = if critical.is_empty() {
            Rational::ZERO
        } else if i == 0 {
            critical[0].minus(Rational::ONE)?
        } else if i == critical.len() {
            critical[critical.len() - 1].plus(Rational::ONE)?
        } else {
            midpoint(critical[i - 1], critical[i])?
        };
        if stated.rel.matches(function_sign(&stated.delta, sample)?) {
            spans.push(Span {
                lo: if i != 0 { Some(critical[i - 1]) } else { None },
                lo_closed: false,
                hi: if i != critical.len() {
                    Some(critical[i])
                } else {
                    None
                },
                hi_closed: false,
            });
        }
    }
    if stated.rel.closed() {
        for &root in &critical {
            if defined_at(&stated.delta, root)
                && function_sign(&stated.delta, root) == Some(Ordering::Equal)
            {
                spans.push(Span::point(root));
            }
        }
    }
    InequalitySet::new(spans).ok()
}

/// One chart interval with its claimed sign. `None` is the infinite end.
struct ChartEntry {
    lo: Option<Rational>,
    lo_closed: bool,
    hi: Option<Rational>,
    hi_closed: bool,
    positive: bool,
}

/// One end of a chart interval: the infinity that belongs at that end, or
/// an exact number.
fn chart_endpoint(text: &str, low: bool) -> Option<Option<Rational>> {
    let t = text.trim();
    let infinite = match t {
        "-inf" | "-\u{221e}" => low,
        "inf" | "+inf" | "\u{221e}" | "+\u{221e}" => !low,
        _ => return rational_of(t).map(Some),
    };
    infinite.then_some(None)
}

/// Reads one `signs:` line. `None` is not a chart line; an empty
/// vector is a chart line that does not parse.
fn parse_chart(line: &str) -> Option<Vec<ChartEntry>> {
    let text = line.trim_start();
    let rest = text.strip_prefix("signs:").or_else(|| {
        // Handwritten boxes may drop the colon's spacing differently,
        // but the word and colon stay the chart marker.
        text.strip_prefix("signs")
            .filter(|r| r.trim_start().starts_with(':'))
            .map(|r| r.trim_start().strip_prefix(':').unwrap_or(""))
    })?;
    let mut entries = Vec::new();
    for part in split_top_commas(rest) {
        let part = part.trim();
        if part.is_empty() {
            return Some(Vec::new());
        }
        let mut chars = part.chars();
        let open = chars.next()?;
        if open != '(' && open != '[' {
            return Some(Vec::new());
        }
        let close_at = part[1..].find([')', ']']);
        let close_at = match close_at {
            Some(c) => c + 1,
            None => return Some(Vec::new()),
        };
        let interval = &part[1..close_at];
        let hi_closed = part.as_bytes()[close_at] == b']';
        let sign_text = part[close_at + 1..].trim();
        let positive = match sign_text {
            "+" | "positive" | "pos" => true,
            "-" | "negative" | "neg" => false,
            _ => return Some(Vec::new()),
        };
        let (lo_text, hi_text) = interval.split_once(',')?;
        let lo = match chart_endpoint(lo_text, true) {
            Some(v) => v,
            None => return Some(Vec::new()),
        };
        let hi = match chart_endpoint(hi_text, false) {
            Some(v) => v,
            None => return Some(Vec::new()),
        };
        // Infinity is never included.
        if lo.is_none() && open == '[' || hi.is_none() && hi_closed {
            return Some(Vec::new());
        }
        entries.push(ChartEntry {
            lo,
            lo_closed: open == '[',
            hi,
            hi_closed,
            positive,
        });
    }
    Some(entries)
}

fn is_chart_line(line: &str) -> bool {
    let text = line.trim_start();
    // A chart is made of intervals; `signs: stop, yield` is only words.
    text.contains(['(', '['])
        && ["signs", "sign chart"]
            .iter()
            .any(|word| text.strip_prefix(word).is_some_and(|rest| rest.trim_start().starts_with(':')))
}

/// The box's sign-chart context: the stated inequality (if exactly
/// one), the given rational function (if exactly one), and where the
/// chart lines sit. Rebuilt per derivation, never cached.
pub struct SignChartScope {
    inequality: Option<StatedInequality>,
    duplicate_inequality: bool,
    function: Option<RationalFunction>,
    duplicate_function: bool,
    chart_lines: Vec<usize>,
    has_chart: bool,
    /// Every line stating the inequality, and every one giving the function.
    inequality_lines: Vec<usize>,
    function_lines: Vec<usize>,
    has_claim: bool,
}

impl SignChartScope {
    pub fn new(lines: &[&str]) -> SignChartScope {
        let mut scope = SignChartScope {
            inequality: None,
            duplicate_inequality: false,
            function: None,
            duplicate_function: false,
            chart_lines: Vec::new(),
            has_chart: false,
            inequality_lines: Vec::new(),
            function_lines: Vec::new(),
            has_claim: lines.iter().any(|line| parse_rational_claim(line).is_some()),
        };
        let mut seen_chart = false;
        let mut different_after_chart = false;
        for (i, line) in lines.iter().enumerate() {
            if is_chart_line(line) {
                // An intervening, different inequality may be the premise
                // of a new problem. We have one scope for the whole box, so
                // neither chart can safely be assigned that premise.
                if different_after_chart {
                    scope.duplicate_inequality = true;
                }
                scope.has_chart = true;
                seen_chart = true;
                scope.chart_lines.push(i);
                continue;
            }
            if let Some(stated) = parse_stated_inequality(line, i) {
                // An inequality after a single chart is its solution line,
                // compared by exact set rather than as a conflicting premise.
                // Remember a different expression only in case another chart
                // follows and makes the ownership of those lines ambiguous.
                if seen_chart {
                    different_after_chart |= scope.inequality.as_ref().is_some_and(|prev| {
                        prev.rel != stated.rel
                            || !same_function(&prev.delta, &stated.delta)
                            || prev.delta.exclusions != stated.delta.exclusions
                    });
                    continue;
                }
                scope.inequality_lines.push(i);
                match &scope.inequality {
                    None => scope.inequality = Some(stated),
                    Some(prev) => {
                        if prev.rel != stated.rel
                            || !same_function(&prev.delta, &stated.delta)
                        {
                            scope.duplicate_inequality = true;
                        }
                    }
                }
                continue;
            }
            // A compound inequality/solution (or an unreadable inequality
            // shape) can also be the start of another problem. These are not
            // a single stated rational inequality, so remember their presence
            // without suppressing an otherwise valid last solution line.
            if seen_chart && !different_after_chart
                && (relation_ops(line).iter().any(|(_, _, op)| {
                    matches!(op, Op::Lt | Op::Le | Op::Gt | Op::Ge)
                }) || matches!(
                    parse_relation_line(line.trim()),
                    Ok(super::relation::LineSet::Inequality(_))
                ))
            {
                different_after_chart = true;
            }
            if let Some(function) = parse_given_function(line) {
                scope.function_lines.push(i);
                match &scope.function {
                    None => scope.function = Some(function),
                    Some(prev) => {
                        if !same_function(prev, &function)
                            || prev.exclusions.len() != function.exclusions.len()
                        {
                            scope.duplicate_function = true;
                        }
                    }
                }
            }
        }
        scope
    }

    /// Whether a chart line sits at `at`.
    pub fn is_chart_at(&self, at: usize) -> bool {
        self.chart_lines.contains(&at)
    }

    /// Whether line `at` is any line this scope judges: a chart, a
    /// rational claim, or a solution line after a chart.
    pub fn claims_at(&self, at: usize, line: &str) -> bool {
        if is_chart_line(line) || parse_rational_claim(line).is_some() {
            return true;
        }
        self.has_chart
            && self.chart_lines.first().is_some_and(|&c| c < at)
            && self.inequality.as_ref().is_some_and(|s| s.line != at)
            && matches!(parse_relation_line(line.trim()), Ok(super::relation::LineSet::Inequality(_)))
    }

    /// The lines the verdict at a claim rests on.
    pub fn used_lines(&self, line: &str) -> Vec<usize> {
        if parse_rational_claim(line).is_some() { self.function_lines.clone() } else { self.inequality_lines.clone() }
    }

    /// Whether line `at` gives the function this box's claims are about.
    pub fn is_function_given(&self, at: usize) -> bool {
        self.has_claim && self.function_lines.contains(&at)
    }

    /// Shape-only form for run breakers.
    pub fn claims_line(&self, line: &str) -> bool {
        is_chart_line(line) || parse_rational_claim(line).is_some()
    }

    /// Judges a chart, solution or rational claim line.
    pub fn check(&self, line: &str) -> Result<MethodCheck, StepError> {
        if is_chart_line(line) {
            return self.check_chart(line);
        }
        if let Some(claim) = parse_rational_claim(line) {
            return self.check_rational_claim(claim);
        }
        self.check_solution(line)
    }

    fn check_chart(&self, line: &str) -> Result<MethodCheck, StepError> {
        let entries = parse_chart(line).ok_or(StepError::UnsupportedSignChart)?;
        if entries.is_empty() || entries.len() > 65 {
            return Err(StepError::UnsupportedSignChart);
        }
        if self.duplicate_inequality {
            return Err(StepError::UnsupportedSignChart);
        }
        let stated = self.inequality.as_ref().ok_or(StepError::UnsupportedSignChart)?;
        // The chart must partition the line and chain its intervals.
        if entries.first().is_none_or(|e| e.lo.is_some())
            || entries.last().is_none_or(|e| e.hi.is_some())
        {
            return Err(StepError::UnsupportedSignChart);
        }
        for pair in entries.windows(2) {
            if pair[0].hi != pair[1].lo || pair[0].hi.is_none() {
                return Err(StepError::UnsupportedSignChart);
            }
        }
        // Breakpoints must be exactly the critical points.
        let mut critical: Vec<Rational> = Vec::new();
        critical.extend(all_rational_roots(&stated.delta.numerator).ok_or(StepError::UnsupportedSignChart)?);
        critical.extend(all_rational_roots(&stated.delta.denominator).ok_or(StepError::UnsupportedSignChart)?);
        for poly in &stated.delta.exclusions {
            critical.extend(all_rational_roots(poly).ok_or(StepError::UnsupportedSignChart)?);
        }
        sort_rationals(&mut critical).map_err(|_| StepError::UnsupportedSignChart)?;
        critical.dedup();
        let boundaries: Vec<Rational> = entries.iter().filter_map(|e| e.hi).collect();
        if boundaries != critical {
            return Err(StepError::UnsupportedSignChart);
        }
        // Signs, sampled exactly inside each interval.
        for entry in &entries {
            let sample = match (entry.lo, entry.hi) {
                (Some(lo), Some(hi)) => midpoint(lo, hi).ok_or(StepError::UnsupportedSignChart)?,
                (Some(lo), None) => lo.plus(Rational::ONE).ok_or(StepError::UnsupportedSignChart)?,
                (None, Some(hi)) => hi.minus(Rational::ONE).ok_or(StepError::UnsupportedSignChart)?,
                (None, None) => Rational::ZERO,
            };
            let sign = function_sign(&stated.delta, sample).ok_or(StepError::UnsupportedSignChart)?;
            if sign == Ordering::Equal {
                return Err(StepError::UnsupportedSignChart);
            }
            if (sign == Ordering::Greater) != entry.positive {
                return Ok(MethodCheck::Wrong {
                    evidence: IntegralEvidence::Precalc(PrecalcEvidence::SignSample {
                        at: sample,
                        actual: if sign == Ordering::Greater {
                            "positive".to_string()
                        } else {
                            "negative".to_string()
                        },
                        claimed: if entry.positive {
                            "positive".to_string()
                        } else {
                            "negative".to_string()
                        },
                    }),
                });
            }
        }
        // A bracket claims its endpoint. Open ends claim nothing about the
        // breakpoint: the sign between them is still right.
        for (index, entry) in entries.iter().enumerate().take(entries.len().saturating_sub(1)) {
            let at = entry.hi.unwrap();
            let claimed_included = entry.hi_closed || entries[index + 1].lo_closed;
            let required = defined_at(&stated.delta, at)
                && stated
                    .rel
                    .matches(function_sign(&stated.delta, at).unwrap_or(Ordering::Equal));
            if claimed_included && !required {
                return Ok(MethodCheck::Wrong {
                    evidence: IntegralEvidence::Precalc(PrecalcEvidence::SignEndpoint {
                        at,
                        actual: "excluded".to_string(),
                        claimed: "included".to_string(),
                    }),
                });
            }
        }
        Ok(MethodCheck::Right)
    }

    fn check_solution(&self, line: &str) -> Result<MethodCheck, StepError> {
        if self.duplicate_inequality || !self.has_chart {
            return Err(StepError::UnsupportedSignChart);
        }
        let stated = self.inequality.as_ref().ok_or(StepError::UnsupportedSignChart)?;
        let expected = solution_set(stated).ok_or(StepError::UnsupportedSignChart)?;
        let claimed = match parse_relation_line(line.trim()) {
            Ok(super::relation::LineSet::Inequality(set)) => set,
            _ => return Err(StepError::UnsupportedSignChart),
        };
        let claimed = InequalitySet::new(claimed.spans.clone()).map_err(|_| StepError::UnsupportedSignChart)?;
        if claimed.spans == expected.spans {
            return Ok(MethodCheck::Right);
        }
        // An exact witness where the sets differ.
        let mut points: Vec<Rational> = Vec::new();
        for set in [&claimed, &expected] {
            for span in &set.spans {
                if let Some(lo) = span.lo {
                    points.push(lo);
                    points.push(lo.minus(Rational::ONE).unwrap_or(lo));
                }
                if let Some(hi) = span.hi {
                    points.push(hi);
                    points.push(hi.plus(Rational::ONE).unwrap_or(hi));
                }
            }
        }
        points.sort_by(|a, b| compare(*a, *b).unwrap_or(Ordering::Equal));
        points.dedup();
        let mut candidates: Vec<Rational> = Vec::new();
        for &p in &points {
            candidates.push(p);
        }
        for pair in points.windows(2) {
            if let Some(mid) = midpoint(pair[0], pair[1]) {
                candidates.push(mid);
            }
        }
        for at in candidates {
            let (Ok(in_claimed), Ok(in_expected)) = (claimed.contains(at), expected.contains(at)) else {
                continue;
            };
            if in_claimed != in_expected {
                return Ok(MethodCheck::Wrong {
                    evidence: IntegralEvidence::Precalc(PrecalcEvidence::SignSample {
                        at,
                        actual: if in_expected {
                            "in the exact solution set".to_string()
                        } else {
                            "not in the exact solution set".to_string()
                        },
                        claimed: if in_claimed {
                            "in the exact solution set".to_string()
                        } else {
                            "not in the exact solution set".to_string()
                        },
                    }),
                });
            }
        }
        Err(StepError::UnsupportedSignChart)
    }

    fn check_rational_claim(&self, claim: RationalClaim) -> Result<MethodCheck, StepError> {
        if self.duplicate_function {
            return Err(StepError::UnsupportedSignChart);
        }
        let function = self.function.as_ref().ok_or(StepError::UnsupportedSignChart)?;
        let facts = function_facts(function).ok_or(StepError::UnsupportedSignChart)?;
        let wrong = |actual: String, claimed: String, kind: &str| {
            Ok(MethodCheck::Wrong {
                evidence: IntegralEvidence::Precalc(PrecalcEvidence::RationalClaim {
                    kind: kind.to_string(),
                    actual,
                    claimed,
                }),
            })
        };
        match claim {
            RationalClaim::Domain(values) => {
                let mut claimed = values.clone();
                sort_rationals(&mut claimed).map_err(|_| StepError::UnsupportedSignChart)?;
                claimed.dedup();
                if claimed == facts.exclusions {
                    Ok(MethodCheck::Right)
                } else {
                    wrong(
                        render_rational_set(&facts.exclusions),
                        render_rational_set(&values),
                        "domain",
                    )
                }
            }
            RationalClaim::Vertical { plural, values } => {
                let render = |v: &[Rational]| render_rational_set(v);
                if !plural && values.len() == 1 && facts.poles.contains(&values[0]) {
                    return Ok(MethodCheck::Right);
                }
                let mut claimed = values.clone();
                sort_rationals(&mut claimed).map_err(|_| StepError::UnsupportedSignChart)?;
                claimed.dedup();
                if claimed == facts.poles {
                    Ok(MethodCheck::Right)
                } else {
                    wrong(render(&facts.poles), render(&values), "vertical asymptote")
                }
            }
            RationalClaim::Horizontal(value) => match facts.horizontal {
                Some(actual) if actual == value => Ok(MethodCheck::Right),
                Some(actual) => wrong(
                    rational_text(actual),
                    rational_text(value),
                    "horizontal asymptote",
                ),
                None => wrong(
                    "none".to_string(),
                    rational_text(value),
                    "horizontal asymptote",
                ),
            },
            RationalClaim::Holes { plural, points } => {
                let actual_points = &facts.holes;
                if !plural && points.len() == 1 && actual_points.contains(&points[0]) {
                    return Ok(MethodCheck::Right);
                }
                let mut claimed = points.clone();
                claimed.sort_by(|a, b| compare(a.0, b.0).unwrap_or(Ordering::Equal));
                claimed.dedup();
                let mut actual_sorted = actual_points.clone();
                actual_sorted.sort_by(|a, b| compare(a.0, b.0).unwrap_or(Ordering::Equal));
                if claimed == actual_sorted {
                    Ok(MethodCheck::Right)
                } else {
                    wrong(
                        render_points(&actual_sorted),
                        render_points(&points),
                        "hole",
                    )
                }
            }
        }
    }
}

fn same_function(a: &RationalFunction, b: &RationalFunction) -> bool {
    a.numerator == b.numerator && a.denominator == b.denominator
}

fn render_rational_set(values: &[Rational]) -> String {
    if values.is_empty() {
        return "none".to_string();
    }
    values.iter().map(|v| rational_text(*v)).collect::<Vec<_>>().join(", ")
}

fn render_points(points: &[(Rational, Rational)]) -> String {
    if points.is_empty() {
        return "none".to_string();
    }
    points
        .iter()
        .map(|(x, y)| format!("({}, {})", rational_text(*x), rational_text(*y)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Reads `given f(x) = ...` (any one-letter name, parameter `x`).
fn parse_given_function(line: &str) -> Option<RationalFunction> {
    let text = line.trim_start();
    let rest = text.strip_prefix("given")?;
    if !(rest.is_empty() || rest.chars().next().is_some_and(|c| c.is_whitespace())) {
        return None;
    }
    let rest = rest.trim();
    let (lhs, rhs) = split_exact_equality(rest)?;
    let lhs = lhs.trim();
    // `<name>(x)` with a short name.
    let open = lhs.find('(')?;
    let name = &lhs[..open];
    if name.is_empty() || name.chars().count() > 3 || !lhs.ends_with(')') {
        return None;
    }
    if lhs[open + 1..lhs.len() - 1].trim() != "x" {
        return None;
    }
    rational_function_of(rhs)
}

/// A parsed domain, asymptote or hole claim.
enum RationalClaim {
    Domain(Vec<Rational>),
    Vertical { plural: bool, values: Vec<Rational> },
    Horizontal(Rational),
    Holes { plural: bool, points: Vec<(Rational, Rational)> },
}

fn ne_values(rest: &str) -> Option<Vec<Rational>> {
    let mut out = Vec::new();
    for part in split_top_commas(rest) {
        let part = part.trim();
        if part.is_empty() {
            return None;
        }
        let normalized = part.replacen("\u{2260}", "!=", 1);
        let body = normalized.strip_prefix("x")?.trim_start();
        let body = body.strip_prefix("!=")?.trim();
        out.push(rational_of(body)?);
    }
    Some(out)
}

fn eq_x_values(rest: &str) -> Option<Vec<Rational>> {
    let mut out = Vec::new();
    for part in split_top_commas(rest) {
        let part = part.trim();
        if part.is_empty() {
            return None;
        }
        let (lhs, rhs) = split_exact_equality(part)?;
        if lhs.trim() != "x" {
            return None;
        }
        out.push(rational_of(rhs)?);
    }
    Some(out)
}

fn eq_y_value(rest: &str) -> Option<Rational> {
    let (lhs, rhs) = split_exact_equality(rest.trim())?;
    if lhs.trim() != "y" {
        return None;
    }
    rational_of(rhs)
}

fn hole_points(rest: &str) -> Option<Vec<(Rational, Rational)>> {
    let mut out = Vec::new();
    for part in split_top_commas(rest) {
        let part = part.trim();
        if part.is_empty() {
            return None;
        }
        if !part.starts_with('(') || !part.ends_with(')') {
            return None;
        }
        let inner = &part[1..part.len() - 1];
        let mut pieces = inner.splitn(2, ',');
        let x = rational_of(pieces.next()?)?;
        let y = rational_of(pieces.next()?)?;
        if pieces.next().is_some() {
            return None;
        }
        out.push((x, y));
    }
    Some(out)
}

/// Parses a rational-function claim line, if it has that shape.
fn parse_rational_claim(line: &str) -> Option<RationalClaim> {
    let text = line.trim_start();
    let lower = text.to_ascii_lowercase();
    let kinds: [(&str, bool, u8); 6] = [
        ("vertical asymptotes", true, 1),
        ("vertical asymptote", false, 1),
        ("horizontal asymptotes", true, 2),
        ("horizontal asymptote", false, 2),
        ("holes", true, 3),
        ("hole", false, 3),
    ];
    for (word, plural, kind) in kinds {
        if let Some(rest) = lower.strip_prefix(word) {
            let rest = rest.trim_start();
            let rest = rest.strip_prefix(':').or_else(|| rest.strip_prefix('='))?;
            // Values keep their original case; only the word matched
            // case-insensitively, and values here are digits/signs.
            let original = text[text.len() - rest.len()..].trim();
            return match kind {
                1 => Some(RationalClaim::Vertical {
                    plural,
                    values: eq_x_values(original)?,
                }),
                2 => {
                    if plural {
                        return None;
                    }
                    Some(RationalClaim::Horizontal(eq_y_value(original)?))
                }
                _ => Some(RationalClaim::Holes {
                    plural,
                    points: hole_points(original)?,
                }),
            };
        }
    }
    if let Some(rest) = lower.strip_prefix("domain") {
        let rest = rest.trim_start();
        let rest = rest.strip_prefix(':').or_else(|| rest.strip_prefix('='))?;
        let original = text[text.len() - rest.trim_start().len()..].trim();
        if original.is_empty() {
            return None;
        }
        return Some(RationalClaim::Domain(ne_values(original)?));
    }
    None
}
