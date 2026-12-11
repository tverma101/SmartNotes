use super::*;

/// One exact interval. Missing bounds are unbounded; a closed flag only
/// matters when the bound is present.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Span {
    pub(super) lo: Option<Rational>,
    pub(super) lo_closed: bool,
    pub(super) hi: Option<Rational>,
    pub(super) hi_closed: bool,
}

impl Span {
    pub(super) fn all() -> Self {
        Span {
            lo: None,
            lo_closed: false,
            hi: None,
            hi_closed: false,
        }
    }

    pub(super) fn point(at: Rational) -> Self {
        Span {
            lo: Some(at),
            lo_closed: true,
            hi: Some(at),
            hi_closed: true,
        }
    }

    pub(super) fn is_empty(&self) -> Result<bool, StepError> {
        match (self.lo, self.hi) {
            (Some(lo), Some(hi)) => Ok(match compare(lo, hi)? {
                Ordering::Greater => true,
                Ordering::Equal => !(self.lo_closed && self.hi_closed),
                Ordering::Less => false,
            }),
            _ => Ok(false),
        }
    }

    pub(super) fn contains(&self, at: Rational) -> Result<bool, StepError> {
        if let Some(lo) = self.lo {
            match compare(at, lo)? {
                Ordering::Less => return Ok(false),
                Ordering::Equal if !self.lo_closed => return Ok(false),
                _ => {}
            }
        }
        if let Some(hi) = self.hi {
            match compare(at, hi)? {
                Ordering::Greater => return Ok(false),
                Ordering::Equal if !self.hi_closed => return Ok(false),
                _ => {}
            }
        }
        Ok(true)
    }
}

/// A finite union of exact intervals. Construction normalizes it: empty spans
/// disappear, spans sort by their lower bound, and touching or overlapping
/// spans merge only when every point in the gap is covered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct InequalitySet {
    pub(super) spans: Vec<Span>,
}

impl InequalitySet {
    pub(super) fn empty() -> Self {
        InequalitySet { spans: Vec::new() }
    }

    pub(super) fn all() -> Self {
        InequalitySet {
            spans: vec![Span::all()],
        }
    }

    pub(super) fn new(spans: Vec<Span>) -> Result<Self, StepError> {
        let mut kept = Vec::new();
        for span in spans {
            if !span.is_empty()? {
                kept.push(span);
            }
        }
        sort_spans(&mut kept)?;
        let mut out: Vec<Span> = Vec::new();
        for span in kept {
            if let Some(last) = out.pop() {
                if merges(&last, &span)? {
                    out.push(merge(&last, &span)?);
                } else {
                    out.push(last);
                    out.push(span);
                }
            } else {
                out.push(span);
            }
        }
        Ok(InequalitySet { spans: out })
    }

    pub(super) fn union(&self, other: &Self) -> Result<Self, StepError> {
        let mut spans = self.spans.clone();
        spans.extend(other.spans.iter().copied());
        Self::new(spans)
    }

    pub(super) fn intersect(&self, other: &Self) -> Result<Self, StepError> {
        let mut spans = Vec::new();
        for a in &self.spans {
            for b in &other.spans {
                let (lo, lo_closed) = later_lower(a, b)?;
                let (hi, hi_closed) = earlier_upper(a, b)?;
                let span = Span {
                    lo,
                    lo_closed,
                    hi,
                    hi_closed,
                };
                if !span.is_empty()? {
                    spans.push(span);
                }
            }
        }
        Self::new(spans)
    }

    pub(super) fn contains(&self, at: Rational) -> Result<bool, StepError> {
        for span in &self.spans {
            if span.contains(at)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

pub(super) fn compare(a: Rational, b: Rational) -> Result<Ordering, StepError> {
    Ok(a.minus(b).ok_or(StepError::Overflow)?.numer().cmp(&0))
}

pub(super) fn sort_rationals(values: &mut [Rational]) -> Result<(), StepError> {
    for i in 1..values.len() {
        let mut j = i;
        while j > 0 {
            if compare(values[j - 1], values[j])? != Ordering::Greater {
                break;
            }
            values.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

pub(super) fn lower_order(a: Option<Rational>, b: Option<Rational>) -> Result<Ordering, StepError> {
    match (a, b) {
        (None, None) => Ok(Ordering::Equal),
        (None, Some(_)) => Ok(Ordering::Less),
        (Some(_), None) => Ok(Ordering::Greater),
        (Some(a), Some(b)) => compare(a, b),
    }
}

pub(super) fn upper_order(a: Option<Rational>, b: Option<Rational>) -> Result<Ordering, StepError> {
    match (a, b) {
        (None, None) => Ok(Ordering::Equal),
        (None, Some(_)) => Ok(Ordering::Greater),
        (Some(_), None) => Ok(Ordering::Less),
        (Some(a), Some(b)) => compare(a, b),
    }
}

pub(super) fn span_order(a: &Span, b: &Span) -> Result<Ordering, StepError> {
    let lower = lower_order(a.lo, b.lo)?;
    if lower != Ordering::Equal {
        return Ok(lower);
    }
    if a.lo_closed != b.lo_closed {
        return Ok(if a.lo_closed {
            Ordering::Less
        } else {
            Ordering::Greater
        });
    }
    upper_order(a.hi, b.hi)
}

pub(super) fn sort_spans(spans: &mut [Span]) -> Result<(), StepError> {
    for i in 1..spans.len() {
        let mut j = i;
        while j > 0 {
            if span_order(&spans[j - 1], &spans[j])? != Ordering::Greater {
                break;
            }
            spans.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

pub(super) fn merges(a: &Span, b: &Span) -> Result<bool, StepError> {
    let Some(last_hi) = a.hi else { return Ok(true) };
    let Some(next_lo) = b.lo else { return Ok(true) };
    Ok(match compare(last_hi, next_lo)? {
        Ordering::Less => false,
        Ordering::Greater => true,
        Ordering::Equal => a.hi_closed || b.lo_closed,
    })
}

pub(super) fn merge(a: &Span, b: &Span) -> Result<Span, StepError> {
    let (lo, lo_closed) = match (a.lo, b.lo) {
        (None, _) | (_, None) => (None, false),
        (Some(x), Some(y)) => match compare(x, y)? {
            Ordering::Less => (Some(x), a.lo_closed),
            Ordering::Greater => (Some(y), b.lo_closed),
            Ordering::Equal => (Some(x), a.lo_closed || b.lo_closed),
        },
    };
    let (hi, hi_closed) = match (a.hi, b.hi) {
        (None, _) | (_, None) => (None, false),
        (Some(x), Some(y)) => match compare(x, y)? {
            Ordering::Less => (Some(y), b.hi_closed),
            Ordering::Greater => (Some(x), a.hi_closed),
            Ordering::Equal => (Some(x), a.hi_closed || b.hi_closed),
        },
    };
    Ok(Span {
        lo,
        lo_closed,
        hi,
        hi_closed,
    })
}

pub(super) fn later_lower(a: &Span, b: &Span) -> Result<(Option<Rational>, bool), StepError> {
    match (a.lo, b.lo) {
        (None, None) => Ok((None, false)),
        (None, Some(y)) => Ok((Some(y), b.lo_closed)),
        (Some(x), None) => Ok((Some(x), a.lo_closed)),
        (Some(x), Some(y)) => Ok(match compare(x, y)? {
            Ordering::Less => (Some(y), b.lo_closed),
            Ordering::Greater => (Some(x), a.lo_closed),
            Ordering::Equal => (Some(x), a.lo_closed && b.lo_closed),
        }),
    }
}

pub(super) fn earlier_upper(a: &Span, b: &Span) -> Result<(Option<Rational>, bool), StepError> {
    match (a.hi, b.hi) {
        (None, None) => Ok((None, false)),
        (None, Some(y)) => Ok((Some(y), b.hi_closed)),
        (Some(x), None) => Ok((Some(x), a.hi_closed)),
        (Some(x), Some(y)) => Ok(match compare(x, y)? {
            Ordering::Less => (Some(x), a.hi_closed),
            Ordering::Greater => (Some(y), b.hi_closed),
            Ordering::Equal => (Some(x), a.hi_closed && b.hi_closed),
        }),
    }
}

pub(super) fn midpoint(a: Rational, b: Rational) -> Option<Rational> {
    a.plus(b)?.over(Rational::from_int(2))
}

/// An exact rational where two inequality sets disagree. Every span endpoint
/// is tried first, then the outside of the extreme bounds, then a point inside
/// each gap, so the witness is usually a boundary the writer can inspect.
pub(super) fn inequality_witness(
    a: &InequalitySet,
    b: &InequalitySet,
) -> Result<Option<Rational>, StepError> {
    let mut points = Vec::new();
    for span in a.spans.iter().chain(b.spans.iter()) {
        if let Some(lo) = span.lo {
            points.push(lo);
        }
        if let Some(hi) = span.hi {
            points.push(hi);
        }
    }
    sort_rationals(&mut points)?;
    points.dedup();
    let mut candidates = points.clone();
    if let (Some(first), Some(last)) = (points.first(), points.last()) {
        if let Some(value) = first.minus(Rational::ONE) {
            candidates.push(value);
        }
        if let Some(value) = last.plus(Rational::ONE) {
            candidates.push(value);
        }
    }
    for pair in points.windows(2) {
        if let Some(value) = midpoint(pair[0], pair[1]) {
            candidates.push(value);
        }
    }
    candidates.push(Rational::ZERO);
    for candidate in candidates {
        if a.contains(candidate)? != b.contains(candidate)? {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Rel {
    Lt,
    Le,
    Gt,
    Ge,
}

impl Rel {
    pub(super) fn matches(self, order: Ordering) -> bool {
        match self {
            Rel::Lt => order == Ordering::Less,
            Rel::Le => order != Ordering::Greater,
            Rel::Gt => order == Ordering::Greater,
            Rel::Ge => order != Ordering::Less,
        }
    }

    pub(super) fn closed(self) -> bool {
        matches!(self, Rel::Le | Rel::Ge)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Op {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Finds top-level relation operators. Parenthesized text stays one operand,
/// and the `=` in `<=` or `>=` is part of the operator, not a second relation.
pub(super) fn relation_ops(input: &str) -> Vec<(usize, usize, Op)> {
    let mut ops = Vec::new();
    let mut depth = 0i32;
    let mut chars = input.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        match c {
            '(' => {
                depth += 1;
                continue;
            }
            ')' => {
                depth -= 1;
                continue;
            }
            _ => {}
        }
        if depth != 0 {
            continue;
        }
        match c {
            '<' => {
                if chars.peek().is_some_and(|(_, next)| *next == '=') {
                    chars.next();
                    ops.push((at, 2, Op::Le));
                } else {
                    ops.push((at, 1, Op::Lt));
                }
            }
            '>' => {
                if chars.peek().is_some_and(|(_, next)| *next == '=') {
                    chars.next();
                    ops.push((at, 2, Op::Ge));
                } else {
                    ops.push((at, 1, Op::Gt));
                }
            }
            '≤' => ops.push((at, c.len_utf8(), Op::Le)),
            '≥' => ops.push((at, c.len_utf8(), Op::Ge)),
            '≠' => ops.push((at, c.len_utf8(), Op::Ne)),
            '!' if chars.peek().is_some_and(|(_, next)| *next == '=') => {
                chars.next();
                ops.push((at, 2, Op::Ne));
            }
            '=' => ops.push((at, 1, Op::Eq)),
            _ => {}
        }
    }
    ops
}

pub(super) fn operands<'a>(
    input: &'a str,
    ops: &[(usize, usize, Op)],
) -> Result<Vec<&'a str>, StepError> {
    let mut out = Vec::with_capacity(ops.len() + 1);
    let mut start = 0;
    for &(at, len, _) in ops {
        let part = input[start..at].trim();
        if part.is_empty() {
            return Err(StepError::EmptySide);
        }
        out.push(part);
        start = at + len;
    }
    let last = input[start..].trim();
    if last.is_empty() {
        return Err(StepError::EmptySide);
    }
    out.push(last);
    Ok(out)
}

/// A polynomial operand, refusing hidden domain restrictions. A zero power or
/// a written division introduces points where the expression is not defined;
/// those cannot be represented as a closed interval answer here.
pub(super) fn polynomial_operand(input: &str) -> Result<Polynomial, StepError> {
    let expr = parse(input).map_err(StepError::Parse)?;
    let function = RationalFunction::from_expr(&expr).map_err(StepError::Canon)?;
    if !function.exclusions.is_empty() || function.denominator.degree().unwrap_or(0) > 0 {
        return Err(StepError::Canon(CanonError::DivisorHasVariable));
    }
    function
        .numerator
        .divide(function.denominator.coeff(0))
        .map_err(StepError::Canon)
}

pub(super) fn sign_at(poly: &Polynomial, at: Rational) -> Result<Ordering, StepError> {
    let value = poly.evaluate(at).ok_or(StepError::Overflow)?;
    if value.is_zero() {
        return Err(StepError::NoRationalBoundary);
    }
    Ok(value.numer().cmp(&0))
}

/// Solves an inequality with a rational-boundary polynomial. Every real
/// boundary must be rational; otherwise the exact answer cannot be written as
/// a finite union of rational intervals and the step is refused.
pub(super) fn solve_polynomial_inequality(
    poly: Polynomial,
    rel: Rel,
) -> Result<InequalitySet, StepError> {
    if poly.is_zero() {
        return Ok(if rel.closed() {
            InequalitySet::all()
        } else {
            InequalitySet::empty()
        });
    }
    let mut roots = rational_roots(&poly).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();

    let x = Polynomial::variable();
    let mut residual = poly.clone();
    for root in &roots {
        let factor = x
            .sub(&Polynomial::constant(*root))
            .map_err(StepError::Canon)?;
        loop {
            if !residual
                .evaluate(*root)
                .ok_or(StepError::Overflow)?
                .is_zero()
            {
                break;
            }
            residual = residual.div_exact(&factor).map_err(StepError::Canon)?;
        }
    }
    if residual.degree().unwrap_or(0) > 0 {
        let residual = residual.squarefree().map_err(StepError::Canon)?;
        if residual.real_roots().map_err(StepError::Canon)? > 0 {
            return Err(StepError::NoRationalBoundary);
        }
    }

    if roots.is_empty() {
        return Ok(if rel.matches(sign_at(&poly, Rational::ZERO)?) {
            InequalitySet::all()
        } else {
            InequalitySet::empty()
        });
    }

    let mut spans = Vec::new();
    for i in 0..=roots.len() {
        let sample = if i == 0 {
            roots[0].minus(Rational::ONE).ok_or(StepError::Overflow)?
        } else if i == roots.len() {
            roots[roots.len() - 1]
                .plus(Rational::ONE)
                .ok_or(StepError::Overflow)?
        } else {
            midpoint(roots[i - 1], roots[i]).ok_or(StepError::Overflow)?
        };
        if rel.matches(sign_at(&poly, sample)?) {
            let lo = if i != 0 { Some(roots[i - 1]) } else { None };
            let hi = if i != roots.len() {
                Some(roots[i])
            } else {
                None
            };
            spans.push(Span {
                lo,
                lo_closed: false,
                hi,
                hi_closed: false,
            });
        }
    }
    if rel.closed() {
        for root in &roots {
            spans.push(Span::point(*root));
        }
    }
    InequalitySet::new(spans)
}

pub(super) fn solve_inequality_piece(
    input: &str,
    ops: &[(usize, usize, Op)],
) -> Result<InequalitySet, StepError> {
    let operands = operands(input, ops)?;
    let mut polys = Vec::with_capacity(operands.len());
    for operand in operands {
        polys.push(polynomial_operand(operand)?);
    }
    let mut set = InequalitySet::all();
    for (i, &(_, _, op)) in ops.iter().enumerate() {
        let rel = match op {
            Op::Lt => Rel::Lt,
            Op::Le => Rel::Le,
            Op::Gt => Rel::Gt,
            Op::Ge => Rel::Ge,
            Op::Eq | Op::Ne => return Err(StepError::MixedRelations),
        };
        let poly = polys[i].sub(&polys[i + 1]).map_err(StepError::Canon)?;
        set = set.intersect(&solve_polynomial_inequality(poly, rel)?)?;
    }
    Ok(set)
}

/// The exact set where a polynomial difference is nonzero: every real except
/// its roots. Every real root must be rational, or the exact answer cannot be
/// written as a finite union of rational intervals and the step is refused.
pub(super) fn solve_ne_difference(poly: Polynomial) -> Result<InequalitySet, StepError> {
    if poly.is_zero() {
        return Ok(InequalitySet::empty());
    }
    let squarefree = poly.squarefree().map_err(StepError::Canon)?;
    let mut roots = rational_roots(&squarefree).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    if squarefree.real_roots().map_err(StepError::Canon)? != roots.len() {
        return Err(StepError::NoRationalBoundary);
    }
    let mut spans = Vec::with_capacity(roots.len() + 1);
    for i in 0..=roots.len() {
        spans.push(Span {
            lo: if i != 0 { Some(roots[i - 1]) } else { None },
            lo_closed: false,
            hi: if i != roots.len() {
                Some(roots[i])
            } else {
                None
            },
            hi_closed: false,
        });
    }
    InequalitySet::new(spans)
}

/// Solves a chain of `!=` relations as the intersection of the pairwise
/// complements. Operands follow the polynomial inequality lane, so a written
/// division or a zero power keeps its exclusion and stays refused.
pub(super) fn solve_ne_piece(
    input: &str,
    ops: &[(usize, usize, Op)],
) -> Result<InequalitySet, StepError> {
    let operands = operands(input, ops)?;
    let mut polys = Vec::with_capacity(operands.len());
    for operand in operands {
        polys.push(polynomial_operand(operand)?);
    }
    let mut set = InequalitySet::all();
    for i in 0..ops.len() {
        let poly = polys[i].sub(&polys[i + 1]).map_err(StepError::Canon)?;
        set = set.intersect(&solve_ne_difference(poly)?)?;
    }
    Ok(set)
}
