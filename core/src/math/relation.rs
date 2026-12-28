use super::*;

#[derive(Clone, Debug)]
pub(super) enum LineSet {
    Equation(SolutionList),
    Inequality(InequalitySet),
}

/// Whether a chain is really equations side by side, as in `x=2 x=3`: a middle
/// part that is one equation's number and the next one's left side, which is
/// the first one's again or comes after a space. Read as `x = 2x = 3` it would
/// make two true roots false.
fn side_by_side(parts: &[&str]) -> bool {
    let Some(first) = parts.first().map(|part| part.trim()).filter(|first| first.contains('x')) else { return false };
    let closed = |text: &str| parse(text).ok().filter(|e| !e.names_x()).map(|e| e.constant());
    parts.windows(3).any(|three| {
        let middle = three[1].trim();
        middle.strip_suffix(first).is_some_and(|number| closed(number).is_some())
            || middle.match_indices(' ').any(|(at, _)| {
                let next = middle[at..].trim_start();
                next.starts_with(|c: char| c == '(' || c.is_alphanumeric()) && next.contains('x') && closed(&middle[..at]).is_some()
            })
            || middle.split_once('x').is_some_and(|(number, _)| closed(number) == Some(Some(Rational::ZERO)))
    })
}

/// Solves one `=` conjunct. A single equation goes to the equation lane
/// unchanged; a chain intersects the pairwise equations, so `x=2=2` reads
/// as `x=2` and `x=2=3` has no solution.
fn solve_eq_conjunct(input: &str, ops: &[(usize, usize, Op)]) -> Result<SolutionList, StepError> {
    if ops.len() == 1 {
        return solve_list(input);
    }
    let parts = operands(input, ops).map_err(|e| {
        if matches!(e, StepError::EmptySide) {
            StepError::ManyEquals
        } else {
            e
        }
    })?;
    if side_by_side(&parts) {
        return Err(StepError::ManyEquals);
    }
    let mut list: Option<SolutionList> = None;
    for pair in parts.windows(2) {
        let text = format!("{}={}", pair[0], pair[1]);
        let solved = solve_equation(&text)?;
        let piece = if solved.everything {
            SolutionList {
                everything: true,
                excluded: solved.roots,
                roots: Polynomial::constant(Rational::ONE),
            }
        } else {
            SolutionList {
                everything: false,
                excluded: Polynomial::constant(Rational::ZERO),
                roots: solved.roots,
            }
        };
        list = Some(match list {
            None => piece,
            Some(acc) => intersect_solution_lists(&acc, &piece)?,
        });
    }
    list.ok_or(StepError::ManyEquals)
}

/// Parses one relation line. `or` separates alternatives; `and` inside one
/// alternative intersects its conjuncts. A conjunct is an equality chain, a
/// not-equal chain, or an inequality chain — never a mix — and a line never
/// mixes equation alternatives with inequality ones.
pub(super) fn parse_relation_line(input: &str) -> Result<LineSet, StepError> {
    let pieces = split_disjunction(input)?;
    let (mut has_equation, mut has_inequality) = (false, false);
    let mut inequalities = InequalitySet::empty();
    let mut equations: Option<SolutionList> = None;
    for piece in pieces {
        let conjuncts = split_conjunction(piece)?;
        let mut piece_equations: Option<SolutionList> = None;
        let mut piece_inequalities: Option<InequalitySet> = None;
        for conjunct in conjuncts {
            let ops = relation_ops(conjunct);
            if ops.is_empty() {
                return Err(StepError::NoEquals);
            }
            let all_eq = ops.iter().all(|(_, _, op)| *op == Op::Eq);
            let all_ne = ops.iter().all(|(_, _, op)| *op == Op::Ne);
            let all_ineq = ops
                .iter()
                .all(|(_, _, op)| matches!(op, Op::Lt | Op::Le | Op::Gt | Op::Ge));
            if all_eq {
                if piece_inequalities.is_some() {
                    return Err(StepError::MixedRelations);
                }
                let found = solve_eq_conjunct(conjunct, &ops)?;
                piece_equations = Some(match piece_equations {
                    None => found,
                    Some(acc) => intersect_solution_lists(&acc, &found)?,
                });
            } else if all_ne || all_ineq {
                if piece_equations.is_some() {
                    return Err(StepError::MixedRelations);
                }
                let found = if all_ne {
                    solve_ne_piece(conjunct, &ops)?
                } else {
                    solve_inequality_piece(conjunct, &ops)?
                };
                piece_inequalities = Some(match piece_inequalities {
                    None => found,
                    Some(acc) => acc.intersect(&found)?,
                });
            } else {
                return Err(StepError::MixedRelations);
            }
        }
        match (piece_equations, piece_inequalities) {
            (Some(list), None) => {
                has_equation = true;
                equations = Some(match equations {
                    None => list,
                    Some(acc) => union_solution_lists(acc, &list)?,
                });
            }
            (None, Some(set)) => {
                has_inequality = true;
                inequalities = inequalities.union(&set)?;
            }
            _ => return Err(StepError::MixedRelations),
        }
    }
    if has_equation && has_inequality {
        return Err(StepError::MixedRelations);
    }
    if has_equation {
        return Ok(LineSet::Equation(
            equations.ok_or(StepError::MixedRelations)?,
        ));
    }
    Ok(LineSet::Inequality(inequalities))
}

/// A constant claim with a radical on either side, such as `sqrt(2) = 1.414`
/// or `sqrt(2) < 3/2`. It names no variable, so it is a self-contained
/// exercise rather than a step in a derivation. A written union, a mixed
/// radicand or any other shape the radical lane refuses stays out of this
/// predicate, so it keeps its grey.
pub fn is_radical_claim(input: &str) -> bool {
    // Past the budget the line is grey anyway; do not parse it here.
    if input.trim().len() > MAX_LINE_BYTES {
        return false;
    }
    let ops = relation_ops(input);
    if ops.is_empty() {
        return false;
    }
    let Ok(parts) = operands(input, &ops) else {
        return false;
    };
    let mut radical = false;
    for part in parts {
        let Ok(expr) = parse(part) else {
            return false;
        };
        if expr.names_x() {
            return false;
        }
        radical |= expr.contains_sqrt();
    }
    radical
}

/// Whether a side is built only from constants this checker reads exactly:
/// numbers, `pi` and `e`, arithmetic, integer powers, roots, written powers
/// and logarithms. A variable, a trigonometric form or a written angle
/// keeps the line with its own lane.
fn constant_shape(expr: &Expr) -> bool {
    match expr {
        Expr::Number(_) | Expr::Pi | Expr::E => true,
        Expr::X => false,
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Abs(a) | Expr::Pow(a, _) => constant_shape(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            constant_shape(a) && constant_shape(b)
        }
        Expr::Exp(a, b) => constant_shape(a) && constant_shape(b),
        Expr::Log { base, arg } => constant_shape(base) && constant_shape(arg),
        Expr::Sin(_)
        | Expr::Cos(_)
        | Expr::Tan(_)
        | Expr::Sec(_)
        | Expr::Csc(_)
        | Expr::Cot(_)
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_)
        | Expr::Angle(_, _) => false,
    }
}

/// An exact constant claim: one relation between two constant sides, at
/// least one of them special (a radical, a logarithm, `pi`, `e`, a written
/// exponent). It names no variable, so it is a self-contained exercise
/// judged on its own exact values, like a radical claim. A parenthesized
/// fractional power that folds to a rational at parse time (`8^(1/3)`)
/// counts through its written form, since the folded side alone would
/// look like a plain number.
pub fn is_constant_claim(input: &str) -> bool {
    // Past the budget the line is grey anyway; do not parse it here.
    if input.trim().len() > MAX_LINE_BYTES {
        return false;
    }
    let ops = relation_ops(input);
    if ops.len() != 1 {
        return false;
    }
    let Ok(parts) = operands(input, &ops) else {
        return false;
    };
    let mut special = false;
    for part in &parts {
        let Ok(expr) = parse(part) else {
            return false;
        };
        if expr.names_x() || !constant_shape(&expr) {
            return false;
        }
        special |= expr.has_special() || part.contains("^(") || part.contains("sqrt[");
    }
    special
}

/// Checks a standalone closed rational arithmetic relation such as `6+2=6`,
/// `3+2=6`, or `4+4=8`. Returns `None` when the line names a variable,
/// contains a special constant (handled by `constants`/`radicals`), or is
/// not a single numeric relation.
pub fn plain_arithmetic_claim(input: &str) -> Option<Step> {
    if input.trim().len() > MAX_LINE_BYTES {
        return None;
    }
    let ops = relation_ops(input);
    if ops.len() != 1 {
        return None;
    }
    let parts = operands(input, &ops).ok()?;
    let left = parse(parts[0]).ok()?;
    let right = parse(parts[1]).ok()?;
    if left.names_x() || right.names_x() || !constant_shape(&left) || !constant_shape(&right) {
        return None;
    }
    if left.has_special()
        || right.has_special()
        || parts[0].contains("^(")
        || parts[1].contains("^(")
        || parts[0].contains("sqrt[")
        || parts[1].contains("sqrt[")
    {
        return None;
    }
    let a = left.constant()?;
    let b = right.constant()?;
    let ord = super::constants::order(a, b)?;
    if super::constants::holds(ops[0].2, ord) {
        Some(Step::Right)
    } else {
        Some(Step::Wrong {
            counterexample: Counterexample::numbers(a, b),
        })
    }
}

/// Checks a standalone single-variable polynomial equation (`3(x+2)=3x+6`,
/// `3(x+2)=3x+3`, or using any single letter such as `y`, `t`, `a`) on a blank
/// freeform page:
/// - Identically true (`LHS - RHS == 0`): `Some((Step::Right, Rational::ZERO, var))`.
/// - Contradiction (`LHS - RHS == c ≠ 0`): `Some((Step::Wrong { counterexample }, c, var))`.
/// - Conditional equation (depends on the variable, e.g. `2x+6=14`), multi-variable
///   equation, rational equation with the variable in a denominator, or
///   non-polynomial: `None`.
pub fn plain_polynomial_claim(input: &str) -> Option<(Step, Rational, char)> {
    if input.trim().len() > MAX_LINE_BYTES {
        return None;
    }
    let (var, normalized) = single_variable_as_x(input)?;
    let ops = relation_ops(&normalized);
    if ops.len() != 1 || ops[0].2 != Op::Eq {
        return None;
    }
    let parts = operands(&normalized, &ops).ok()?;
    let left_expr = parse(parts[0]).ok()?;
    let right_expr = parse(parts[1]).ok()?;
    if (!left_expr.names_x() && !right_expr.names_x())
        || left_expr.has_special()
        || right_expr.has_special()
    {
        return None;
    }
    let left = RationalFunction::from_expr(&left_expr).ok()?;
    let right = RationalFunction::from_expr(&right_expr).ok()?;
    if left.denominator.degree().unwrap_or(0) != 0
        || right.denominator.degree().unwrap_or(0) != 0
        || !left.exclusions.is_empty()
        || !right.exclusions.is_empty()
    {
        return None;
    }
    let a = left.numerator.mul(&right.denominator).ok()?;
    let b = right.numerator.mul(&left.denominator).ok()?;
    let diff = a.sub(&b).ok()?;
    match diff.degree() {
        None => Some((Step::Right, Rational::ZERO, var)),
        Some(0) => {
            let l0 = left.numerator.evaluate(Rational::ZERO)?;
            let ld = left.denominator.evaluate(Rational::ZERO)?;
            let r0 = right.numerator.evaluate(Rational::ZERO)?;
            let rd = right.denominator.evaluate(Rational::ZERO)?;
            let c = l0.over(ld)?.minus(r0.over(rd)?)?;
            let at = identity_point(&diff, &left, &right).ok()?;
            let mut counterexample = Counterexample::identity(at);
            if var != 'x' {
                counterexample.rename_unknown(var);
            }
            Some((Step::Wrong { counterexample }, c, var))
        }
        Some(_) => None,
    }
}

/// If `input` contains exactly one distinct ASCII variable letter (no
/// multi-letter names/functions and no reserved constant letters `e`/`i`),
/// returns that letter and a copy rewritten to `x`.
fn single_variable_as_x(input: &str) -> Option<(char, String)> {
    let bytes = input.as_bytes();
    let mut var: Option<char> = None;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                i += 1;
            }
            if i - start > 1 {
                return None;
            }
            let c = bytes[start] as char;
            if matches!(c, 'e' | 'E' | 'i' | 'I') {
                return None;
            }
            match var {
                None => var = Some(c),
                Some(prev) if prev == c => {}
                Some(_) => return None,
            }
        } else {
            i += 1;
        }
    }
    let var = var?;
    if var == 'x' {
        return Some((var, input.to_string()));
    }
    let rewritten: String = input
        .chars()
        .map(|c| if c == var { 'x' } else { c })
        .collect();
    Some((var, rewritten))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_polynomial_claim_rejects_domain_exclusions() {
        for expr in ["x^0 = 1", "1/(1/x) = x", "(1/x)^(-1) = x", "(1/x)^0 = 1"] {
            assert!(
                plain_polynomial_claim(expr).is_none(),
                "domain-excluded identity must not return standalone green: {expr}"
            );
        }
        assert!(matches!(
            plain_polynomial_claim("3(x+2)=3x+6"),
            Some((Step::Right, _, 'x'))
        ));
    }
}
