use super::*;

/// Whether this lane owns a line: an absolute-value relation, or an
/// inequality whose exact sign depends on a written denominator or an
/// excluded domain point. A plain polynomial inequality stays in the
/// existing inequality lane.
pub(super) fn is_claim(input: &str) -> bool {
    let text = input.trim();
    if text.is_empty() {
        return false;
    }
    if text.contains('|') && !relation_ops(text).is_empty() {
        return true;
    }
    is_rational_inequality(text)
}

fn is_rational_inequality(input: &str) -> bool {
    let Ok(pieces) = split_disjunction(input) else {
        return false;
    };
    let mut found = false;
    for piece in pieces {
        let ops = relation_ops(piece);
        if ops.is_empty() || ops.iter().any(|(_, _, op)| *op == Op::Eq) {
            continue;
        }
        let Ok(parts) = operands(piece, &ops) else {
            continue;
        };
        for part in parts {
            let Ok(expr) = parse(part) else {
                continue;
            };
            let Ok(function) = RationalFunction::from_expr(&expr) else {
                continue;
            };
            if function.denominator.degree().unwrap_or(0) > 0 || !function.exclusions.is_empty() {
                found = true;
            }
        }
    }
    found
}

/// Compares two lines this lane owns, or a line it owns with an ordinary
/// solution-set or interval line. Both sides are reduced to the shared
/// equation or inequality representation before any verdict is decided.
pub(super) fn check(previous: &str, current: &str) -> Result<Step, StepError> {
    if relation_ops(previous).is_empty() || relation_ops(current).is_empty() {
        return Err(StepError::MixedForms);
    }
    match (line_set(previous)?, line_set(current)?) {
        (LineSet::Equation(a), LineSet::Equation(b)) => {
            if same_solution_lists(&a, &b)? {
                return Ok(Step::Right);
            }
            match rational_witness(&a, &b) {
                Some(counterexample) => Ok(Step::Wrong {
                    counterexample: Counterexample::x(counterexample),
                }),
                None => Err(StepError::NoCounterexample),
            }
        }
        (LineSet::Inequality(a), LineSet::Inequality(b)) => {
            if a == b {
                return Ok(Step::Right);
            }
            match inequality_witness(&a, &b)? {
                Some(counterexample) => Ok(Step::Wrong {
                    counterexample: Counterexample::x(counterexample),
                }),
                None => Err(StepError::NoCounterexample),
            }
        }
        _ => Err(StepError::MixedRelations),
    }
}

/// Parses one line in whichever exact relation form it uses. Lines this lane
/// does not claim keep the existing equation and polynomial-inequality rules,
/// so a correct absolute-value solution written as plain equations can still
/// be reconciled against the absolute-value line.
pub(super) fn line_set(line: &str) -> Result<LineSet, StepError> {
    if line.contains('|') {
        return absolute_line(line);
    }
    if is_rational_inequality(line) {
        return rational_inequality(line).map(LineSet::Inequality);
    }
    parse_relation_line(line)
}

fn reverse(op: Op) -> Op {
    match op {
        Op::Eq => Op::Eq,
        Op::Lt => Op::Gt,
        Op::Le => Op::Ge,
        Op::Gt => Op::Lt,
        Op::Ge => Op::Le,
    }
}

fn relation(op: Op) -> Rel {
    match op {
        Op::Lt => Rel::Lt,
        Op::Le => Rel::Le,
        Op::Gt => Rel::Gt,
        Op::Ge => Rel::Ge,
        Op::Eq => unreachable!("an equation is not an interval relation"),
    }
}

// ---- absolute values ----

fn absolute_line(line: &str) -> Result<LineSet, StepError> {
    if split_disjunction(line)?.len() != 1 {
        return Err(StepError::UnsupportedAbs);
    }
    let ops = relation_ops(line);
    if ops.len() != 1 {
        return Err(StepError::AbsForm);
    }
    let (_, _, written) = ops[0];
    let sides = operands(line, &ops)?;
    let (absolute, bound, flipped) = match (sides[0].contains('|'), sides[1].contains('|')) {
        (true, false) => (sides[0], sides[1], false),
        (false, true) => (sides[1], sides[0], true),
        _ => return Err(StepError::UnsupportedAbs),
    };
    let argument = absolute_argument(absolute)?;
    let bound = constant_bound(bound)?;
    // `2 < |x|` is `|x| > 2`, not `|x| < 2`.
    let op = if flipped { reverse(written) } else { written };
    match op {
        Op::Eq => absolute_equation(&argument, bound).map(LineSet::Equation),
        Op::Lt | Op::Le | Op::Gt | Op::Ge => {
            absolute_inequality(&argument, bound, relation(op)).map(LineSet::Inequality)
        }
    }
}

/// A single absolute value whose inside is a linear expression. Nested bars,
/// sums of absolute values, variable denominators and higher powers are
/// refused, never guessed.
fn absolute_argument(text: &str) -> Result<Polynomial, StepError> {
    let text = text.trim();
    let inner = text
        .strip_prefix('|')
        .and_then(|rest| rest.strip_suffix('|'))
        .ok_or(StepError::AbsForm)?;
    if inner.trim().is_empty() || inner.contains('|') {
        return Err(StepError::AbsForm);
    }
    let expr = parse(inner).map_err(StepError::Parse)?;
    if expr.has_special() {
        return Err(StepError::UnsupportedAbs);
    }
    let function = RationalFunction::from_expr(&expr).map_err(StepError::Canon)?;
    if !function.exclusions.is_empty() || function.denominator.degree().unwrap_or(0) > 0 {
        return Err(StepError::UnsupportedAbs);
    }
    let linear = function
        .numerator
        .divide(function.denominator.coeff(0))
        .map_err(StepError::Canon)?;
    if linear.degree().unwrap_or(0) > 1 {
        return Err(StepError::UnsupportedAbs);
    }
    Ok(linear)
}

fn constant_bound(text: &str) -> Result<Rational, StepError> {
    let expr = parse(text).map_err(StepError::Parse)?;
    if expr.has_special() {
        return Err(StepError::UnsupportedAbs);
    }
    expr.constant().ok_or(StepError::UnsupportedAbs)
}

fn all_solutions() -> SolutionList {
    SolutionList {
        everything: true,
        excluded: Polynomial::constant(Rational::ZERO),
        roots: Polynomial::constant(Rational::ONE),
    }
}

fn finite_solutions(roots: &[Rational]) -> Result<SolutionList, StepError> {
    Ok(SolutionList {
        everything: false,
        excluded: Polynomial::constant(Rational::ZERO),
        roots: polynomial_from_roots(roots)?,
    })
}

fn magnitude(value: Rational) -> Result<Rational, StepError> {
    if value.numer() < 0 {
        value.negated().ok_or(StepError::Overflow)
    } else {
        Ok(value)
    }
}

/// `|u| = c` has both branches `u = c` and `u = -c`. A negative bound has no
/// solutions; a constant argument is either all reals or empty.
fn absolute_equation(argument: &Polynomial, bound: Rational) -> Result<SolutionList, StepError> {
    if bound.numer() < 0 {
        return finite_solutions(&[]);
    }
    if argument.degree().unwrap_or(0) == 0 {
        let value = magnitude(argument.coeff(0))?;
        return if value == bound {
            Ok(all_solutions())
        } else {
            finite_solutions(&[])
        };
    }
    let a = argument.coeff(1);
    let b = argument.coeff(0);
    let plus = bound
        .minus(b)
        .and_then(|value| value.over(a))
        .ok_or(StepError::Overflow)?;
    let minus = bound
        .negated()
        .and_then(|value| value.minus(b))
        .and_then(|value| value.over(a))
        .ok_or(StepError::Overflow)?;
    let mut roots = vec![plus, minus];
    sort_rationals(&mut roots)?;
    roots.dedup();
    finite_solutions(&roots)
}

/// `|u| < c` is the intersection of `u < c` and `u > -c`; `|u| > c` is their
/// union. Exact interval construction handles negative bounds, zero and
/// strict or inclusive endpoints without a separate case split.
fn absolute_inequality(
    argument: &Polynomial,
    bound: Rational,
    rel: Rel,
) -> Result<InequalitySet, StepError> {
    if argument.degree().unwrap_or(0) == 0 {
        let value = magnitude(argument.coeff(0))?;
        let order = compare(value, bound)?;
        return Ok(if rel.matches(order) {
            InequalitySet::all()
        } else {
            InequalitySet::empty()
        });
    }
    let c = Polynomial::constant(bound);
    let subtract = argument.sub(&c).map_err(StepError::Canon)?;
    let add = argument.add(&c).map_err(StepError::Canon)?;
    match rel {
        Rel::Lt => {
            if bound.numer() <= 0 {
                return Ok(InequalitySet::empty());
            }
            let upper = solve_polynomial_inequality(subtract, Rel::Lt)?;
            let lower = solve_polynomial_inequality(add, Rel::Gt)?;
            upper.intersect(&lower)
        }
        Rel::Le => {
            if bound.numer() < 0 {
                return Ok(InequalitySet::empty());
            }
            let upper = solve_polynomial_inequality(subtract, Rel::Le)?;
            let lower = solve_polynomial_inequality(add, Rel::Ge)?;
            upper.intersect(&lower)
        }
        Rel::Gt => {
            if bound.numer() < 0 {
                return Ok(InequalitySet::all());
            }
            let upper = solve_polynomial_inequality(subtract, Rel::Gt)?;
            let lower = solve_polynomial_inequality(add, Rel::Lt)?;
            upper.union(&lower)
        }
        Rel::Ge => {
            if bound.numer() <= 0 {
                return Ok(InequalitySet::all());
            }
            let upper = solve_polynomial_inequality(subtract, Rel::Ge)?;
            let lower = solve_polynomial_inequality(add, Rel::Le)?;
            upper.union(&lower)
        }
    }
}

// ---- rational inequalities ----

fn rational_inequality(line: &str) -> Result<InequalitySet, StepError> {
    let mut set = InequalitySet::empty();
    for piece in split_disjunction(line)? {
        let ops = relation_ops(piece);
        if ops.is_empty() {
            return Err(StepError::NoEquals);
        }
        let parts = operands(piece, &ops)?;
        let mut functions = Vec::with_capacity(parts.len());
        for part in parts {
            let expr = parse(part).map_err(StepError::Parse)?;
            if expr.has_special() {
                return Err(StepError::Canon(CanonError::NotPolynomial));
            }
            functions.push(RationalFunction::from_expr(&expr).map_err(StepError::Canon)?);
        }
        let mut piece_set = InequalitySet::all();
        for (at, &(_, _, op)) in ops.iter().enumerate() {
            let rel = match op {
                Op::Eq => return Err(StepError::MixedRelations),
                Op::Lt | Op::Le | Op::Gt | Op::Ge => relation(op),
            };
            let difference = functions[at]
                .add(&functions[at + 1], true)
                .map_err(StepError::Canon)?;
            piece_set = piece_set.intersect(&solve_rational_inequality(&difference, rel)?)?;
        }
        set = set.union(&piece_set)?;
    }
    Ok(set)
}

/// Builds the exact sign intervals of `numerator / denominator`. Every root of
/// the written denominator and every written exclusion is a boundary, even
/// when a numerator factor cancels it, so a hole can never be filled in.
fn solve_rational_inequality(
    function: &RationalFunction,
    rel: Rel,
) -> Result<InequalitySet, StepError> {
    let mut boundary = if function.numerator.is_zero() {
        Polynomial::constant(Rational::ONE)
    } else {
        function.numerator.clone()
    };
    boundary = boundary
        .mul(&function.denominator)
        .map_err(StepError::Canon)?;
    for exclusion in &function.exclusions {
        boundary = boundary.mul(exclusion).map_err(StepError::Canon)?;
    }
    let boundary = boundary.squarefree().map_err(StepError::Canon)?;
    let mut roots = rational_roots(&boundary).map_err(StepError::Canon)?;
    sort_rationals(&mut roots)?;
    roots.dedup();
    if boundary.real_roots().map_err(StepError::Canon)? != roots.len() {
        return Err(StepError::NoRationalBoundary);
    }

    if roots.is_empty() {
        let order = sign_at(function, Rational::ZERO)?;
        return Ok(if rel.matches(order) {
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
        if rel.matches(sign_at(function, sample)?) {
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
    }
    if rel.closed() {
        for root in &roots {
            if defined_at(function, *root)?
                && function
                    .numerator
                    .evaluate(*root)
                    .ok_or(StepError::Overflow)?
                    .is_zero()
            {
                spans.push(Span::point(*root));
            }
        }
    }
    InequalitySet::new(spans)
}

fn sign_at(function: &RationalFunction, at: Rational) -> Result<Ordering, StepError> {
    let numerator = function
        .numerator
        .evaluate(at)
        .ok_or(StepError::Overflow)?;
    let denominator = function
        .denominator
        .evaluate(at)
        .ok_or(StepError::Overflow)?;
    if denominator.is_zero() {
        return Err(StepError::NoRationalBoundary);
    }
    if numerator.is_zero() {
        return Ok(Ordering::Equal);
    }
    Ok(if (numerator.numer() < 0) == (denominator.numer() < 0) {
        Ordering::Greater
    } else {
        Ordering::Less
    })
}

fn defined_at(function: &RationalFunction, at: Rational) -> Result<bool, StepError> {
    if function
        .denominator
        .evaluate(at)
        .ok_or(StepError::Overflow)?
        .is_zero()
    {
        return Ok(false);
    }
    for exclusion in &function.exclusions {
        if exclusion
            .evaluate(at)
            .ok_or(StepError::Overflow)?
            .is_zero()
        {
            return Ok(false);
        }
    }
    Ok(true)
}
