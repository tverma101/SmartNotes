use super::*;

/// Whether a typed paragraph is a complete relation that belongs in a
/// derivation chain. A sum such as `12 × 4 =` has an empty side and is not.
pub fn is_relation(input: &str) -> bool {
    // A mean equation with one missing list value is an ordinary
    // one-variable equation for that value.
    if super::stats::mean_equation(input).is_some() {
        return true;
    }
    if is_limit(input)
        || is_derivative(input)
        || is_application_claim(input)
        || is_integral_claim(input)
        || is_multivar_claim(input)
        || is_series_claim(input)
        || is_sequence_claim(input)
        || is_taylor_claim(input)
        || is_stats_claim(input)
    {
        return true;
    }
    if is_trig_claim(input)
        || is_unit_claim(input)
        || is_percent_claim(input)
        || is_proportion_claim(input)
        || is_discrete_claim(input)
        || is_coord_claim(input)
        || is_complex_claim(input)
        || is_mat172_claim(input)
    {
        return true;
    }
    if crate::system::shaped(input) {
        return crate::system::parses(input);
    }
    if crate::numeric::is_relation(input) {
        return true;
    }
    let Ok(pieces) = split_disjunction(input) else {
        return false;
    };
    pieces.iter().all(|piece| {
        let ops = relation_ops(piece);
        !ops.is_empty() && operands(piece, &ops).is_ok()
    })
}

/// Whether a line is a complete claim, judged on its own rather than as one
/// step of a derivation. Its question part is fixed: a repair may only change
/// the answer.
pub fn is_self_contained(input: &str) -> bool {
    is_limit(input)
        || is_derivative(input)
        || is_application_claim(input)
        || is_integral_claim(input)
        || is_improper_claim(input)
        || is_multivar_claim(input)
        || is_series_claim(input)
        || is_sequence_claim(input)
        || is_taylor_claim(input)
        || is_stats_claim(input)
        || is_trig_claim(input)
        || is_unit_claim(input)
        || is_percent_claim(input)
        || is_proportion_claim(input)
        || is_discrete_claim(input)
        || is_coord_claim(input)
        || is_complex_claim(input)
        || is_mat172_claim(input)
        || is_method_claim(input)
        || is_division_claim(input)
        || is_matrix_claim(input)
        || is_vector_claim(input)
        || is_bounded_trig_equation(input)
        || is_constant_claim(input)
        || is_radical_claim(input)
}

/// Whether a typed paragraph is one expression, with no relation, that can be
/// compared as an identity rewrite. It must name `x`, so prose and bare
/// numbers do not become math steps.
pub fn is_identity(input: &str) -> bool {
    let s = input.trim();
    if s.is_empty()
        || has_trig_word(s)
        || s.chars()
            .any(|c| matches!(c, '=' | '≈' | '<' | '>' | '≤' | '≥' | '≠'))
    {
        return false;
    }
    parse(s).is_ok_and(|expr| expr.names_x())
}

/// Whether a paragraph is one or more complete equations, with no inequality.
/// This keeps equation-only hints away from inequality lines.
pub fn is_equation(input: &str) -> bool {
    // A mean equation with one missing list value is a complete equation,
    // so a wrong answer line can still find it as context for a hint.
    if super::stats::mean_equation(input).is_some() {
        return true;
    }
    if is_limit(input)
        || is_derivative(input)
        || is_application_claim(input)
        || is_integral_claim(input)
        || is_multivar_claim(input)
        || is_series_claim(input)
        || is_sequence_claim(input)
        || is_taylor_claim(input)
        || is_trig_claim(input)
        || is_unit_claim(input)
        || is_percent_claim(input)
        || is_proportion_claim(input)
        || is_discrete_claim(input)
        || is_stats_claim(input)
        || is_coord_claim(input)
        || is_complex_claim(input)
        || is_mat172_claim(input)
        || crate::system::shaped(input)
    {
        return false;
    }
    let Ok(pieces) = split_disjunction(input) else {
        return false;
    };
    pieces.iter().all(|piece| {
        let ops = relation_ops(piece);
        !ops.is_empty()
            && ops.iter().all(|(_, _, op)| *op == Op::Eq)
            && operands(piece, &ops).is_ok()
    })
}

/// Whether a line is a bounded trig equation with its own finite interval.
/// Like a limit or derivative claim it is a self-contained exercise, and it
/// must not be judged as an algebra step.
pub fn is_bounded_trig_equation(input: &str) -> bool {
    trig_solutions::looks_like_equation(input)
}

/// Whether a line can be the solution set of the bounded equation above it.
pub fn is_bounded_trig_solution(input: &str) -> bool {
    trig_solutions::looks_like_solution(input)
}

/// Whether a line belongs to the self-contained trig lane. Malformed trig
/// lines still count when they have an equality; they must be refused by this
/// lane rather than fall through to algebra.
pub fn is_trig_claim(input: &str) -> bool {
    !is_limit(input)
        && !is_derivative(input)
        && has_trig_word(input)
        && split_exact_equality(input).is_some()
}

/// Hard input budget for one line, in bytes, not counting leading and
/// trailing spaces. Past it a line is grey
/// (`Overflow`) rather than proven, so no single line can force unbounded
/// checker work. This is only a cheap pre-filter before lane proofs; the
/// parser and algebra keep their own structural caps. The budget sits above
/// the reader's 4096-byte cap, so no realistic line hits it: a line past it
/// loses any verdict and its successor loses context, exactly as after any
/// other unsupported line.
pub const MAX_LINE_BYTES: usize = 8192;

/// Checks whether `current` has the same exact solution set as `previous`.
/// `previous` is context, not proof that it is correct; a Right result says
/// nothing about the first line of a derivation on its own.
///
/// A line with `±` is split into its `+` and `-` readings, never rewritten:
/// both must hold for green, both must fail for red, and one alone stays
/// grey (see [`check_plus_minus`]).
pub fn check_step(previous: &str, current: &str) -> Step {
    if previous.contains('±') || current.contains('±') {
        return check_plus_minus(previous, current);
    }
    check_step_plain(previous, current)
}

/// The checker proper, on text with no `±` left. `check_step` is the only
/// caller allowed to expand a written `±`; a lane never invents a sign.
fn check_step_plain(previous: &str, current: &str) -> Step {
    if previous.trim().len() > MAX_LINE_BYTES || current.trim().len() > MAX_LINE_BYTES {
        return Step::Unsupported(StepError::Overflow);
    }
    // A unit shape with a quantity on only one side is not an algebra step.
    // The typed path keeps these lines out before it reaches here; the reader
    // path does not, so refuse them here as well instead of turning `2 m=10`
    // into a false red scalar equation.
    if is_one_sided_unit_line(previous) || is_one_sided_unit_line(current) {
        return Step::Unsupported(StepError::UnsupportedQuantity);
    }
    if let Some((previous, current, name)) = normalize_pair(previous, current) {
        return restore(check_step(&previous, &current), name);
    }
    // A bracket-matrix claim states its whole result, so it is judged on
    // its own and is never compared with another lane's line. It is routed
    // before the vector lane, whose detector also matches a nested
    // bracket, so no matrix line is ever read as a vector.
    let prev_matrix = is_matrix_claim(previous);
    let cur_matrix = is_matrix_claim(current);
    if prev_matrix || cur_matrix {
        if !cur_matrix {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match matrix_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A bracket-vector claim states its whole result, so it is judged on its
    // own and is never compared with another lane's line.
    let prev_vector = is_vector_claim(previous);
    let cur_vector = is_vector_claim(current);
    if prev_vector || cur_vector {
        if !cur_vector {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match vector_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A two-variable claim states its whole result, so it is judged on its
    // own and is never compared with another lane's line.
    let prev_two = is_multivar_claim(previous);
    let cur_two = is_multivar_claim(current);
    if prev_two || cur_two {
        if !cur_two {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match multivar_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A coordinate-geometry line is judged in its own lane: a value claim
    // on its own, a circle equation against the circle above it, and a
    // bare formula against the formula above it.
    let prev_coord = is_coord_claim(previous) || is_coord_formula(previous);
    let cur_coord = is_coord_claim(current) || is_coord_formula(current);
    if prev_coord || cur_coord {
        return match coord_step_pair(previous, current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An integration-method step is self-contained too: it states the whole
    // method result, so it is never compared with another lane's line.
    let prev_method = is_method_claim(previous);
    let cur_method = is_method_claim(current);
    if prev_method || cur_method {
        if !cur_method {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match method_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A quotient-and-remainder claim is self-contained: it asserts an identity
    // and a degree rule, not a step from the previous line.
    let prev_division = is_division_claim(previous);
    let cur_division = is_division_claim(current);
    if prev_division || cur_division {
        if !cur_division {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match division_claim(current) {
            Ok(division::DivisionCheck::Right) => Step::Right,
            Ok(division::DivisionCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::division(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An improper integral is self-contained and is routed before the proper
    // integral lane, whose syntax it shares. A line that mixes it with another
    // lane is refused, so no line is judged twice.
    let prev_improper = is_improper_claim(previous);
    let cur_improper = is_improper_claim(current);
    if prev_improper || cur_improper {
        if !cur_improper || (is_integral_claim(previous) && !prev_improper) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match improper_claim(current) {
            Ok(ImproperCheck::Right(_)) => Step::Right,
            Ok(ImproperCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(IntegralEvidence::Improper(evidence)),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An integration claim is self-contained. A line that mixes it with
    // another lane is refused, so no line is judged twice.
    let prev_integral = is_integral_claim(previous);
    let cur_integral = is_integral_claim(current);
    if prev_integral || cur_integral {
        if !cur_integral {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match integral_claim(current) {
            Ok(IntegralCheck::Antiderivative { .. })
            | Ok(IntegralCheck::Definite)
            | Ok(IntegralCheck::Area) => Step::Right,
            Ok(IntegralCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A Taylor polynomial or power-series claim is self-contained too. It
    // asserts a coefficient, radius or endpoint verdict, not a step from the
    // previous line.
    let prev_taylor = is_taylor_claim(previous);
    let cur_taylor = is_taylor_claim(current);
    if prev_taylor || cur_taylor {
        if !cur_taylor {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match taylor_claim(current) {
            Ok(SeriesCheck::Right(_)) => Step::Right,
            Ok(SeriesCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::series(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A sequence, finite-sum or series claim is self-contained too. It
    // asserts a verdict or value, not a step from the previous line.
    let prev_series = is_series_claim(previous);
    let cur_series = is_series_claim(current);
    if prev_series || cur_series {
        if !cur_series {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match series_claim(current) {
            Ok(SeriesCheck::Right(_)) => Step::Right,
            Ok(SeriesCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::series(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An nth-term claim is judged against the sequence context of its two
    // lines alone here: a listed start, a stated term with its parameter, or
    // a given definition beside the claim. Box-scoped judging with more
    // context lines lives in the derivation and typed-box paths.
    let prev_sequence = is_sequence_claim(previous);
    let cur_sequence = is_sequence_claim(current);
    if prev_sequence || cur_sequence {
        let scope = SequenceScope::new(&[previous, current]);
        if scope.claims_line(0) || scope.claims_line(1) {
            if !scope.claims_line(1) {
                return Step::Unsupported(StepError::MixedForms);
            }
            return match scope.check_at(1, current) {
                Ok(SequenceVerdict::Right { .. }) => Step::Right,
                Ok(SequenceVerdict::Wrong { evidence, .. }) => Step::Wrong {
                    counterexample: Counterexample::series(evidence),
                },
                Ok(SequenceVerdict::Context) => Step::Unsupported(StepError::UnsupportedSeries),
                Err(error) => Step::Unsupported(error),
            };
        }
    }
    // A percent claim is self-contained and exact. It names no variable, so
    // it neither supplies nor breaks algebra context.
    if is_percent_claim(previous) || is_percent_claim(current) {
        if !is_percent_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return percent_claim(current).unwrap_or_else(Step::Unsupported);
    }
    // A unit claim is self-contained too. The previous line only refuses a
    // line that mixes units with another lane, so no line is judged twice.
    let prev_unit = is_unit_claim(previous);
    let cur_unit = is_unit_claim(current);
    if prev_unit || cur_unit {
        if !cur_unit {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match unit_claim(current) {
            Ok(UnitCheck::Right) => Step::Right,
            Ok(UnitCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::unit(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A limit claim is self-contained: it asserts an exact value, not a step
    // from the previous line. The previous line is only used to refuse a line
    // that mixes a limit with algebra, so two lanes never judge one line.
    let prev_limit = is_limit(previous);
    let cur_limit = is_limit(current);
    if prev_limit || cur_limit {
        if !cur_limit || is_derivative(previous) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match limit_claim(current) {
            Ok(claim) if claim.holds() => Step::Right,
            Ok(claim) => Step::Wrong {
                counterexample: Counterexample::limit(
                    claim.actual,
                    claim.claimed,
                    claim.continuity,
                ),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    let prev_derivative = is_derivative(previous);
    let cur_derivative = is_derivative(current);
    if prev_derivative || cur_derivative {
        if !cur_derivative {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match derivative_claim(current) {
            Ok(DerivativeCheck::Right { .. }) => Step::Right,
            Ok(DerivativeCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::derivative(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A tangent, monotonic or extremum claim is self-contained: it asserts a
    // verdict about one function, not a step from the previous line.
    let prev_application = is_application_claim(previous);
    let cur_application = is_application_claim(current);
    if prev_application || cur_application {
        if !cur_application {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match application_claim(current) {
            Ok(ApplicationCheck::Right) => Step::Right,
            Ok(ApplicationCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::application(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A logic, finite-set, congruence, counting or Big-O claim is
    // self-contained too. It asserts a truth-table, membership, residue,
    // value or degree verdict, not a step from the previous line. The
    // previous line only refuses a mixed transition, so no line is judged
    // twice.
    if is_discrete_claim(previous) || is_discrete_claim(current) {
        if !is_discrete_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match discrete_claim(current) {
            Ok(DiscreteCheck::Right) => Step::Right,
            Ok(DiscreteCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::discrete(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A descriptive-statistics claim is self-contained: an inline claim
    // carries its own data list, while a scoped claim needs its box,
    // which this pair checker cannot see, so it stays grey here. The
    // derivation checker supplies the box scope for scoped claims.
    if is_stats_claim(previous) || is_stats_claim(current) {
        if !is_stats_claim(current) {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match stats_claim(current) {
            Ok(StatsCheck::Right) => Step::Right,
            Ok(StatsCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::stats(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // A mean equation with one missing list value is solved for that value
    // and compared as an ordinary one-variable equation. The written letter
    // is kept in the evidence.
    if let Some(step) = super::stats::mean_equation_step(previous, current) {
        return step;
    }
    // A bounded trig equation and its claimed finite solution set are one
    // lane. They are recognized before the trig value/identity lane so the
    // same line is never judged twice.
    if trig_solutions::looks_like_equation(previous)
        || trig_solutions::looks_like_equation(current)
    {
        return match trig_solutions::check(previous, current) {
            Ok(step) => step,
            Err(error) => Step::Unsupported(error),
        };
    }
    let prev_trig = is_trig_claim(previous);
    let cur_trig = is_trig_claim(current);
    if prev_trig || cur_trig {
        if !cur_trig {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match trig_claim(current) {
            // A step has no yellow of its own: a domain-only identity is
            // proven equal wherever both sides are defined, which is the
            // step answer. The derivation checker judges trig lines on
            // their own and keeps the yellow verdict and its witness.
            Ok(TrigCheck::Right(_) | TrigCheck::DomainOnly(_)) => Step::Right,
            Ok(TrigCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::trig(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    // An exact complex-arithmetic claim states both exact sides, so it is
    // judged on its own and never compared with another lane's line.
    let prev_complex = is_complex_claim(previous);
    let cur_complex = is_complex_claim(current);
    if prev_complex || cur_complex {
        if !cur_complex {
            return Step::Unsupported(StepError::MixedForms);
        }
        return complex_claim(current);
    }
    // A Wake Tech MAT-172 self-contained claim is judged on its own and never
    // compared with another lane's line.
    let prev_mat172 = is_mat172_claim(previous);
    let cur_mat172 = is_mat172_claim(current);
    if prev_mat172 || cur_mat172 {
        if !cur_mat172 {
            return Step::Unsupported(StepError::MixedForms);
        }
        return match mat172_claim(current) {
            Ok(MethodCheck::Right) => Step::Right,
            Ok(MethodCheck::Wrong { evidence }) => Step::Wrong {
                counterexample: Counterexample::integral(evidence),
            },
            Err(error) => Step::Unsupported(error),
        };
    }
    match check_relations(previous, current) {
        Ok(step) => step,
        Err(e) => Step::Unsupported(e),
    }
}

/// Judges one written claim or step with `±` on both signed readings. The
/// two readings are checked separately, so a stored line is never rewritten
/// and no sign is ever invented. Both readings right is green; neither right
/// but both proven wrong is red; anything else (one reading alone, or a
/// reading the checker cannot decide) is grey. When the line names `x`, the
/// union of the two readings is also judged as one solution set, so
/// `x = (5 ± sqrt(1))/2` can prove the complete roots `2` and `3` that a
/// single reading leaves incomplete.
fn check_plus_minus(previous: &str, current: &str) -> Step {
    // More than one ± on a line can mean independent signs. Two matching
    // readings do not prove every combination, so such a line stays grey.
    if previous.matches('±').count() > 1 || current.matches('±').count() > 1 {
        return Step::Unsupported(StepError::MixedBranches);
    }
    let plus = check_step_plain(
        &previous.replace('±', "+"),
        &current.replace('±', "+"),
    );
    let minus = check_step_plain(
        &previous.replace('±', "-"),
        &current.replace('±', "-"),
    );
    match (&plus, &minus) {
        (Step::Right, Step::Right) => return Step::Right,
        (Step::Right, _) | (_, Step::Right) => {
            return Step::Unsupported(StepError::MixedBranches)
        }
        _ => {}
    }
    if previous.contains('x') || current.contains('x') {
        let branches = |line: &str| {
            if line.contains('±') {
                format!("{} or {}", line.replace('±', "+"), line.replace('±', "-"))
            } else {
                line.to_string()
            }
        };
        match check_step_plain(&branches(previous), &branches(current)) {
            Step::Right => return Step::Right,
            Step::Wrong { counterexample } => return Step::Wrong { counterexample },
            Step::Unsupported(_) => {}
        }
    }
    match (plus, minus) {
        (Step::Wrong { counterexample }, Step::Wrong { .. }) => Step::Wrong { counterexample },
        _ => Step::Unsupported(StepError::MixedBranches),
    }
}

fn check_relations(previous: &str, current: &str) -> Result<Step, StepError> {
    // An expression in `x` and `y`, with no relation, is compared as a
    // two-variable identity. This comes first because the linear-system lane
    // claims every bare `y` and can only refuse an expression; a line with a
    // relation is never matched here, so every system keeps its verdict.
    let (left_two, right_two) = (
        is_two_var_identity(previous),
        is_two_var_identity(current),
    );
    if left_two || right_two {
        if !(left_two && right_two) {
            return Err(StepError::MixedForms);
        }
        return two_var_identity(previous, current);
    }
    if crate::system::shaped(previous) || crate::system::shaped(current) {
        return crate::system::check(previous, current);
    }
    // Absolute values and rational inequalities are one relation lane. It
    // reconciles its own lines with ordinary solution-set and interval lines
    // through the same exact representations, so no line is judged twice.
    if rational_abs::is_claim(previous) || rational_abs::is_claim(current) {
        return rational_abs::check(previous, current);
    }
    let (left_identity, right_identity) = (is_identity(previous), is_identity(current));
    if left_identity || right_identity {
        if !(left_identity && right_identity) {
            return Err(StepError::MixedForms);
        }
        return check_identity(previous, current);
    }
    let (left_numeric, right_numeric) = (
        crate::numeric::is_relation(previous),
        crate::numeric::is_relation(current),
    );
    if left_numeric || right_numeric {
        if !(left_numeric && right_numeric) {
            return Err(StepError::NumericForm);
        }
        return crate::numeric::check(previous, current);
    }
    // A quadratic root or boundary written with a square root is judged on
    // its exact value. A rounded decimal never stands in for an exact root.
    if let Some(step) = quadratic::check(previous, current) {
        return Ok(step);
    }
    // An exact constant claim (a folded fractional power, constant
    // logarithms, a polynomial in `pi`) is judged on its own exact values.
    // Comparing its solution set with itself would call a wrong twin such
    // as `log_10(100) = 3` right, so it never falls through to that lane.
    if let Some(step) = constants::check(previous, current) {
        return Ok(step);
    }
    // A constant log or radical equation can reduce to all real solutions.
    // Comparing it to a variable equation would report a spurious lost root.
    if (previous.contains('x') && constant_special_equality(current))
        || (current.contains('x') && constant_special_equality(previous))
    {
        return Err(StepError::NumericForm);
    }
    match (
        parse_relation_line(previous)?,
        parse_relation_line(current)?,
    ) {
        (LineSet::Equation(a), LineSet::Equation(b)) => compare_equation_lists(&a, &b),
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

fn constant_special_equality(input: &str) -> bool {
    let Some((left, right)) = split_exact_equality(input) else {
        return false;
    };
    let (Ok(left), Ok(right)) = (parse(left), parse(right)) else {
        return false;
    };
    (left.has_special() || right.has_special())
        && left.constant().is_some()
        && right.constant().is_some()
}
