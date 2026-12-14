use super::*;

#[derive(Clone, Debug)]
pub(super) enum LineSet {
    Equation(SolutionList),
    Inequality(InequalitySet),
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
        Expr::Neg(a) | Expr::Sqrt(a) | Expr::Pow(a, _) => constant_shape(a),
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
