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
        if ops.is_empty() || ops.iter().any(|(_, _, op)| matches!(op, Op::Eq | Op::Ne)) {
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
        Op::Ne => Op::Ne,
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
        Op::Eq | Op::Ne => unreachable!("an equation is not an interval relation"),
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
    let bound = linear_expression(bound)?;
    // `2 < |x|` is `|x| > 2`, not `|x| < 2`.
    let op = if flipped { reverse(written) } else { written };
    match op {
        Op::Eq => absolute_equation(&argument, &bound),
        Op::Ne => Err(StepError::AbsForm),
        Op::Lt | Op::Le | Op::Gt | Op::Ge => {
            absolute_inequality(&argument, &bound, relation(op)).map(LineSet::Inequality)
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
    linear_expression(inner)
}

/// A polynomial of degree at most one. A variable denominator or an excluded
/// domain point would make the branch condition itself partial, so those forms
/// are refused rather than folded into an interval.
fn linear_expression(text: &str) -> Result<Polynomial, StepError> {
    let expr = parse(text).map_err(StepError::Parse)?;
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

fn finite_solutions(roots: &[Rational]) -> Result<SolutionList, StepError> {
    Ok(SolutionList {
        everything: false,
        excluded: Polynomial::constant(Rational::ZERO),
        roots: polynomial_from_roots(roots)?,
    })
}

/// One branch of `|u| = v`. A non-identity branch has at most one root; an
/// identity branch is exactly the half-line where `v >= 0`.
enum BranchSet {
    Empty,
    Point(Rational),
    Condition(InequalitySet),
}

fn branch_set(branch: &Polynomial, bound: &Polynomial) -> Result<BranchSet, StepError> {
    if branch.is_zero() {
        return solve_polynomial_inequality(bound.clone(), Rel::Ge).map(BranchSet::Condition);
    }
    if branch.degree() != Some(1) {
        return Ok(BranchSet::Empty);
    }
    let root = branch
        .coeff(0)
        .negated()
        .and_then(|value| value.over(branch.coeff(1)))
        .ok_or(StepError::Overflow)?;
    let value = bound.evaluate(root).ok_or(StepError::Overflow)?;
    Ok(if value.numer() < 0 {
        BranchSet::Empty
    } else {
        BranchSet::Point(root)
    })
}

/// `|u| = v` is the union of `u = v` and `u = -v`, each kept only where
/// `v >= 0`. A non-identity branch contributes one exact point; an identity
/// branch contributes an exact half-line (or all reals), so the result is
/// either a finite solution list or an exact interval set.
fn absolute_equation(argument: &Polynomial, bound: &Polynomial) -> Result<LineSet, StepError> {
    let minus = argument.sub(bound).map_err(StepError::Canon)?;
    let plus = argument.add(bound).map_err(StepError::Canon)?;
    let mut roots = Vec::new();
    let mut spans = Vec::new();
    let mut has_condition = false;
    for branch in [
        branch_set(&minus, bound)?,
        branch_set(&plus, bound)?,
    ] {
        match branch {
            BranchSet::Empty => {}
            BranchSet::Point(root) => {
                roots.push(root);
                spans.push(Span::point(root));
            }
            BranchSet::Condition(set) => {
                if !set.spans.is_empty() {
                    has_condition = true;
                    spans.extend(set.spans);
                }
            }
        }
    }
    if !has_condition {
        sort_rationals(&mut roots)?;
        roots.dedup();
        return finite_solutions(&roots).map(LineSet::Equation);
    }
    let set = InequalitySet::new(spans)?;
    // A constant identity such as `|0| = 0` covers every real. Express it as
    // the existing "everything" equation set so it still reconciles with a
    // constant equation line instead of becoming a cross-form mismatch.
    if set.spans.len() == 1 && set.spans[0].lo.is_none() && set.spans[0].hi.is_none() {
        return Ok(LineSet::Equation(SolutionList {
            everything: true,
            excluded: Polynomial::constant(Rational::ZERO),
            roots: Polynomial::constant(Rational::ONE),
        }));
    }
    Ok(LineSet::Inequality(set))
}

/// `|u| < v` is the intersection of `u < v` and `u > -v`; `|u| > v` is their
/// union. The same formulas hold when `v` is linear, including negative
/// regions, so exact interval construction handles all strict and inclusive
/// cases without a separate constant-bound branch.
fn absolute_inequality(
    argument: &Polynomial,
    bound: &Polynomial,
    rel: Rel,
) -> Result<InequalitySet, StepError> {
    let difference = argument.sub(bound).map_err(StepError::Canon)?;
    let sum = argument.add(bound).map_err(StepError::Canon)?;
    match rel {
        Rel::Lt => solve_polynomial_inequality(difference, Rel::Lt)?
            .intersect(&solve_polynomial_inequality(sum, Rel::Gt)?),
        Rel::Le => solve_polynomial_inequality(difference, Rel::Le)?
            .intersect(&solve_polynomial_inequality(sum, Rel::Ge)?),
        Rel::Gt => solve_polynomial_inequality(difference, Rel::Gt)?
            .union(&solve_polynomial_inequality(sum, Rel::Lt)?),
        Rel::Ge => solve_polynomial_inequality(difference, Rel::Ge)?
            .union(&solve_polynomial_inequality(sum, Rel::Le)?),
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
                Op::Eq | Op::Ne => return Err(StepError::MixedRelations),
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
