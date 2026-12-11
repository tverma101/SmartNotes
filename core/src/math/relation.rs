use super::*;

#[derive(Clone, Debug)]
pub(super) enum LineSet {
    Equation(SolutionList),
    Inequality(InequalitySet),
}

pub(super) fn parse_relation_line(input: &str) -> Result<LineSet, StepError> {
    let pieces = split_disjunction(input)?;
    let (mut has_equation, mut has_inequality) = (false, false);
    let mut set = InequalitySet::empty();
    for piece in pieces {
        let ops = relation_ops(piece);
        if ops.is_empty() {
            return Err(StepError::NoEquals);
        }
        let equals = ops.iter().filter(|(_, _, op)| *op == Op::Eq).count();
        if equals > 0 {
            if ops.len() != 1 {
                return Err(if equals == ops.len() {
                    StepError::ManyEquals
                } else {
                    StepError::MixedRelations
                });
            }
            has_equation = true;
        } else {
            has_inequality = true;
            set = set.union(&solve_inequality_piece(piece, &ops)?)?;
        }
    }
    if has_equation && has_inequality {
        return Err(StepError::MixedRelations);
    }
    if has_equation {
        return Ok(LineSet::Equation(solve_list(input)?));
    }
    Ok(LineSet::Inequality(set))
}
