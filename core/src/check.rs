//! Tracks a written derivation line by line: which line first went wrong,
//! which later lines are carried by that mistake, and where work recovers.
//!
//! The first supported algebra line is context, never automatically correct
//! work. A self-contained limit or derivative claim is checked on its own
//! instead. Nothing here draws or writes a hint.

use crate::math::{
    application_claim, check_step, derivative_claim, discrete_claim, improper_claim,
    integral_claim, is_application_claim, is_bounded_trig_equation, is_bounded_trig_solution,
    is_derivative, is_discrete_claim, is_discrete_set_claim, is_improper_claim, is_integral_claim,
    is_limit, is_series_claim, is_stats_claim, is_taylor_claim, is_trig_claim, is_unit_claim,
    limit_claim, series_claim, DiscreteScope, StatsScope,
    taylor_claim, trig_claim, unit_claim, ApplicationCheck, Continuity, Counterexample,
    DerivativeCheck, DerivativeDomain, DiscreteCheck, ImproperCheck, ImproperVerdict,
    IntegralCheck, IntegralEvidence, LimitValue, SeriesCheck, SeriesResult, StatsCheck, Step,
    StepError,
    TrigCheck, TrigProof, UnitCheck,
};

/// One line's state in a derivation. Unsupported and carried lines never
/// become green.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineState {
    /// The first supported line supplies context; it is not proof.
    Premise,
    /// This line agrees with the latest proven line.
    Proven,
    /// The first line that does not follow the latest proven line.
    Wrong { counterexample: Counterexample },
    /// A later line that still disagrees with the latest proven line, carried
    /// by the root error at line `root`.
    Carried { root: usize, counterexample: Counterexample },
    /// A line that agrees with the latest proven line after a wrong line.
    Recovered,
    /// A self-contained limit claim was proven, with its exact value and
    /// whether the written expression is defined at the approach point.
    Limit { value: LimitValue, continuity: Continuity },
    /// A self-contained derivative claim was proven on the original
    /// function's written domain.
    Derivative { domain: DerivativeDomain },
    /// A self-contained trig value or identity was proven exactly.
    Trig { proof: TrigProof },
    /// A self-contained unit conversion or dimensional arithmetic claim was
    /// proven in exact base units.
    Unit,
    /// A self-contained tangent, monotonic or extremum claim was proven
    /// exactly on its stated function and interval.
    Application,
    /// A self-contained antiderivative was proven by exact differentiation.
    /// `family` records an explicit `+ C`.
    Integral {
        family: bool,
        domain: DerivativeDomain,
    },
    /// A proper definite integral was evaluated exactly.
    Definite,
    /// An improper integral was split at every infinite endpoint or pole and
    /// each one-sided limit was proven exactly.
    Improper { verdict: ImproperVerdict },
    /// An area claim was evaluated as an exact positive area, not a signed
    /// integral.
    Area,
    /// A self-contained sequence, finite-sum or series claim was proven
    /// exactly. A series sum is present only when it was established.
    Series { result: SeriesResult },
    /// A claim that uses a function defined by `given` in this typed box was
    /// proven exactly. Givens never cross boxes.
    Given,
    /// A self-contained logic, finite-set, congruence, counting or Big-O
    /// claim was proven exactly within its documented bounds.
    Discrete,
    /// A Bernoulli or binomial claim was proven exactly against a model
    /// stated in the same typed box.
    Probability,
    /// A self-contained descriptive-statistics claim was proven exactly
    /// against its inline list or the one `data` list in this box or
    /// question. A `data` declaration itself is context, shown as premise.
    Stats,
    /// The line could not be read or proven. It breaks the chain.
    Unsupported(StepError),
}

/// The state of every line, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    pub lines: Vec<LineState>,
}

/// Checks an ordered derivation. Every line after the first is compared with
/// the latest proven line, not with the line immediately above it.
pub fn check(lines: &[&str]) -> Derivation {
    let mut states = Vec::with_capacity(lines.len());
    let mut last_proven: Option<&str> = None;
    let mut root: Option<usize> = None;
    let mut broken = false;
    // A bounded trig equation is the premise for its own solution set. The
    // exercise is self-contained, so it keeps its own root and leaves the
    // algebra context untouched.
    let mut bounded: Option<&str> = None;
    let mut bounded_root: Option<usize> = None;
    // One explicit data list may serve every statistics claim in this
    // box or question, before or after the declaration line.
    let stats_scope = StatsScope::new(lines);
    // Finite-set definitions scope every set claim in this box or question,
    // exactly as in a typed box, so both paths judge a claim the same way.
    let discrete_scope = DiscreteScope::new(lines);
    for (i, line) in lines.iter().enumerate() {
        // A unit claim is a self-contained exercise. It is judged on its own
        // and neither supplies nor breaks algebra context. It also ends a
        // pending bounded trig equation: the solution must follow it directly.
        if is_unit_claim(line) {
            bounded = None;
            bounded_root = None;
            match unit_claim(line) {
                Ok(UnitCheck::Right) => states.push(LineState::Unit),
                Ok(UnitCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::unit(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A limit claim is an exercise in itself, not a step from the line
        // above. It is judged even when it is the first line, and it neither
        // supplies nor breaks context for an algebra derivation.
        if is_limit(line) {
            bounded = None;
            bounded_root = None;
            match limit_claim(line) {
                Ok(claim) if claim.holds() => states.push(LineState::Limit {
                    value: claim.actual,
                    continuity: claim.continuity,
                }),
                Ok(claim) => states.push(LineState::Wrong {
                    counterexample: Counterexample::limit(
                        claim.actual,
                        claim.claimed,
                        claim.continuity,
                    ),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A derivative claim is also an exercise in itself. It is checked on
        // its own, and it neither supplies nor breaks algebra context.
        if is_derivative(line) {
            bounded = None;
            bounded_root = None;
            match derivative_claim(line) {
                Ok(DerivativeCheck::Right { domain }) => {
                    states.push(LineState::Derivative { domain })
                }
                Ok(DerivativeCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::derivative(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // An improper integral is checked before the proper integral lane,
        // whose notation it shares. Each piece is measured by its own limit.
        if is_improper_claim(line) {
            bounded = None;
            bounded_root = None;
            match improper_claim(line) {
                Ok(ImproperCheck::Right(verdict)) => {
                    states.push(LineState::Improper { verdict })
                }
                Ok(ImproperCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::integral(IntegralEvidence::Improper(evidence)),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // An integration claim is self-contained too: an antiderivative is
        // proven by differentiating it, and a definite integral has its own
        // exact value. It neither supplies nor breaks algebra context.
        if is_integral_claim(line) {
            bounded = None;
            bounded_root = None;
            match integral_claim(line) {
                Ok(IntegralCheck::Antiderivative { family, domain }) => {
                    states.push(LineState::Integral { family, domain })
                }
                Ok(IntegralCheck::Definite) => states.push(LineState::Definite),
                Ok(IntegralCheck::Area) => states.push(LineState::Area),
                Ok(IntegralCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A Taylor or power-series claim is self-contained too. Its proof is
        // coefficient-by-coefficient, and an approximation is never treated as
        // equality with the original function.
        if is_taylor_claim(line) {
            bounded = None;
            bounded_root = None;
            match taylor_claim(line) {
                Ok(SeriesCheck::Right(result)) => states.push(LineState::Series { result }),
                Ok(SeriesCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::series(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A sequence, finite-sum or series claim is self-contained too. Its
        // proof never treats a partial sum or a plausible answer as evidence.
        if is_series_claim(line) {
            bounded = None;
            bounded_root = None;
            match series_claim(line) {
                Ok(SeriesCheck::Right(result)) => states.push(LineState::Series { result }),
                Ok(SeriesCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::series(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A `data` declaration is context for this box or question, not a
        // graded claim. A valid one is premise-shaped context; a malformed
        // or conflicting one is grey where written. Either way it leaves
        // the algebra chain untouched.
        if stats_scope.is_declaration(i) {
            bounded = None;
            bounded_root = None;
            states.push(match stats_scope.declaration_error(i) {
                Some(error) => LineState::Unsupported(error),
                None => LineState::Premise,
            });
            continue;
        }
        // A descriptive-statistics claim is self-contained too. An inline
        // claim carries its own list; a scoped claim reads this box's one
        // list from the scope above.
        if is_stats_claim(line) {
            bounded = None;
            bounded_root = None;
            match stats_scope.check(line) {
                Ok(StatsCheck::Right) => states.push(LineState::Stats),
                Ok(StatsCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::stats(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A tangent, monotonic or extremum claim is also self-contained. It is
        // judged on its own and neither supplies nor breaks algebra context.
        if is_application_claim(line) {
            bounded = None;
            bounded_root = None;
            match application_claim(line) {
                Ok(ApplicationCheck::Right) => states.push(LineState::Application),
                Ok(ApplicationCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::application(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A finite-set definition is context, not a graded claim, exactly
        // as in a typed box. A valid definition neither supplies nor breaks
        // algebra context; a malformed or conflicting one stays grey in
        // place and breaks the chain, as a broken group does in `words`.
        if discrete_scope.is_definition(i) {
            bounded = None;
            bounded_root = None;
            match discrete_scope.definition_error(i) {
                None => states.push(LineState::Premise),
                Some(error) => {
                    states.push(LineState::Unsupported(error));
                    last_proven = None;
                    root = None;
                }
            }
            continue;
        }
        // A finite-set claim is judged with this box's definitions and
        // universe, exactly as in a typed box.
        if is_discrete_set_claim(line) {
            bounded = None;
            bounded_root = None;
            match discrete_scope.check(line) {
                Ok(DiscreteCheck::Right) => states.push(LineState::Discrete),
                Ok(DiscreteCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::discrete(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A logic, congruence, counting or Big-O claim is self-contained
        // too. It is judged on its own finite witness space and neither
        // supplies nor breaks algebra context.
        if is_discrete_claim(line) {
            bounded = None;
            bounded_root = None;
            match discrete_claim(line) {
                Ok(DiscreteCheck::Right) => states.push(LineState::Discrete),
                Ok(DiscreteCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::discrete(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A bounded trig equation is a self-contained exercise too. It is the
        // premise of its own solution set and neither supplies nor breaks
        // algebra context.
        if is_bounded_trig_equation(line) {
            match check_step(line, line) {
                Step::Right => {
                    states.push(LineState::Premise);
                    bounded = Some(line);
                    bounded_root = None;
                }
                Step::Unsupported(error) => {
                    states.push(LineState::Unsupported(error));
                    bounded = None;
                    bounded_root = None;
                }
                // An identical bounded equation always agrees with itself.
                Step::Wrong { .. } => {
                    states.push(LineState::Unsupported(StepError::NoCounterexample));
                    bounded = None;
                    bounded_root = None;
                }
            }
            continue;
        }
        // The line after a bounded equation is its solution set, judged
        // against that equation only. Missing and extra angles are exact.
        if let Some(equation) = bounded {
            if !is_bounded_trig_solution(line) {
                bounded = None;
                bounded_root = None;
            } else {
                match check_step(equation, line) {
                    Step::Right => {
                        states.push(if bounded_root.is_some() {
                            LineState::Recovered
                        } else {
                            LineState::Proven
                        });
                        bounded = None;
                        bounded_root = None;
                    }
                    Step::Wrong { counterexample } => {
                        if let Some(root) = bounded_root {
                            states.push(LineState::Carried { root, counterexample });
                        } else {
                            states.push(LineState::Wrong { counterexample });
                            bounded_root = Some(i);
                        }
                    }
                    Step::Unsupported(error) => {
                        states.push(LineState::Unsupported(error));
                        bounded = None;
                        bounded_root = None;
                    }
                }
                continue;
            }
        }
        // A trig value or identity is also a self-contained exercise. It is
        // judged on its own and neither supplies nor breaks algebra context.
        if is_trig_claim(line) {
            bounded = None;
            bounded_root = None;
            match trig_claim(line) {
                Ok(TrigCheck::Right(proof)) => states.push(LineState::Trig { proof }),
                Ok(TrigCheck::Wrong { evidence }) => states.push(LineState::Wrong {
                    counterexample: Counterexample::trig(evidence),
                }),
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // The first supported algebra line is the premise, wherever it
        // sits: valid definitions and data declarations before it are
        // context lines and do not take its place. A self-contained claim
        // first still leaves following algebra without context, exactly as
        // a limit first does on the main checker.
        if last_proven.is_none()
            && !broken
            && states.iter().all(|state| matches!(state, LineState::Premise))
        {
            match check_step(line, line) {
                Step::Right => {
                    states.push(LineState::Premise);
                    last_proven = Some(line);
                }
                Step::Unsupported(e) => {
                    states.push(LineState::Unsupported(e));
                    broken = true;
                }
                // An identical equation always has the same solutions; this
                // only happens if the step checker itself is inconsistent.
                Step::Wrong { .. } => {
                    states.push(LineState::Unsupported(StepError::NoCounterexample));
                    broken = true;
                }
            }
            continue;
        }
        if broken {
            states.push(LineState::Unsupported(StepError::NoContext));
            continue;
        }
        let Some(last) = last_proven else {
            states.push(LineState::Unsupported(StepError::NoContext));
            continue;
        };
        match check_step(last, line) {
            Step::Right => {
                states.push(if root.is_some() { LineState::Recovered } else { LineState::Proven });
                last_proven = Some(line);
                root = None;
            }
            Step::Wrong { counterexample } => {
                if let Some(root) = root {
                    states.push(LineState::Carried { root, counterexample });
                } else {
                    states.push(LineState::Wrong { counterexample });
                    root = Some(i);
                }
            }
            Step::Unsupported(e) => {
                states.push(LineState::Unsupported(e));
                last_proven = None;
                root = None;
                broken = true;
            }
        }
    }
    Derivation { lines: states }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::{DerivativeDomain, Rational};

    fn wrong(x: i128) -> LineState {
        LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(x)) }
    }
    fn carried(root: usize, x: i128) -> LineState {
        LineState::Carried { root, counterexample: Counterexample::x(Rational::from_int(x)) }
    }

    #[test]
    fn a_correct_chain_is_premise_then_proven() {
        assert_eq!(
            check(&["2x+6=14", "2x=8", "x=4"]).lines,
            vec![LineState::Premise, LineState::Proven, LineState::Proven]
        );
        assert_eq!(check(&["x=4"]).lines, vec![LineState::Premise]);
        assert!(check(&[]).lines.is_empty());
    }

    #[test]
    fn a_correction_is_judged_against_the_last_proven_line() {
        assert_eq!(
            check(&["2x+6=14", "2x=14", "2x=8", "x=4"]).lines,
            vec![LineState::Premise, wrong(4), LineState::Recovered, LineState::Proven]
        );
    }

    #[test]
    fn continued_wrong_work_is_carried() {
        assert_eq!(
            check(&["2x+6=14", "2x=14", "2x=15", "x=4"]).lines,
            vec![LineState::Premise, wrong(4), carried(1, 4), LineState::Recovered]
        );
    }

    #[test]
    fn a_lone_derivative_claim_is_checked_and_does_not_supply_context() {
        assert_eq!(
            check(&["d/dx (x^2) = 2x"]).lines,
            vec![LineState::Derivative { domain: DerivativeDomain::AllReals }]
        );
        assert!(matches!(
            check(&["d/dx (x^2) = 3x"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
        assert_eq!(
            check(&["2x+6=14", "d/dx (x^2) = 2x", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Derivative { domain: DerivativeDomain::AllReals },
                LineState::Proven,
            ]
        );
    }

    #[test]
    fn set_definitions_scope_set_claims_in_the_reader_path() {
        // Scoped claims judge with the box definitions, as in typed boxes.
        assert_eq!(
            check(&["A = {1,2}", "A ∪ {3} = {1,2,3}"]).lines,
            vec![LineState::Premise, LineState::Discrete]
        );
        assert_eq!(
            check(&["U = {1,2,3}", "{1}' = {2,3}"]).lines,
            vec![LineState::Premise, LineState::Discrete]
        );
        // Conflicting definitions stay grey wherever the name is used.
        let states = check(&["A = {1,2}", "A = {1,3}", "A ∪ {3} = {1,2,3}"]).lines;
        for state in &states {
            assert_eq!(
                *state,
                LineState::Unsupported(StepError::ConflictingDiscreteSet)
            );
        }
        // A valid definition first is context: the next algebra line is
        // the premise, wherever it sits.
        assert_eq!(
            check(&["U = {1,2,3}", "2x+6=14", "2x=8"]).lines,
            vec![LineState::Premise, LineState::Premise, LineState::Proven]
        );
        // A malformed definition breaks the chain it sits in.
        let states = check(&["2x+6=14", "U = {1,,2}", "2x=8"]).lines;
        assert_eq!(states[0], LineState::Premise);
        assert!(matches!(states[1], LineState::Unsupported(_)));
        assert_eq!(states[2], LineState::Unsupported(StepError::NoContext));
        // A self-contained claim first still leaves following algebra
        // without context, exactly as a limit first does.
        let states = check(&["C(5,2) = 10", "2x+6=14", "2x=8"]).lines;
        assert_eq!(states[0], LineState::Discrete);
        assert_eq!(states[1], LineState::Unsupported(StepError::NoContext));
        assert_eq!(states[2], LineState::Unsupported(StepError::NoContext));
    }

    #[test]
    fn probability_shape_with_braces_keeps_the_reader_lane() {
        // `E[X] = {}` is a probability-shaped line, not a set claim: the
        // scoped set-claim entry path excludes it exactly as the typed
        // path does, so the reader keeps its main-lane grey.
        assert_eq!(
            check(&["E[X] = {}"]).lines,
            vec![LineState::Unsupported(StepError::Parse(
                crate::math::ParseError::UnsupportedVariable('E')
            ))]
        );
        assert!(!is_discrete_set_claim("E[X] = {}"));
    }

    #[test]
    fn a_new_root_error_starts_after_recovery() {
        assert_eq!(
            check(&["2x+6=14", "2x=14", "2x=8", "x=9"]).lines,
            vec![LineState::Premise, wrong(4), LineState::Recovered, wrong(4)]
        );
    }

    #[test]
    fn unsupported_lines_break_the_chain_without_green() {
        let states = check(&["2x+6=14", "2x=14", "2x+=8", "x=4"]).lines;
        assert_eq!(states[0], LineState::Premise);
        assert_eq!(states[1], wrong(4));
        assert!(matches!(states[2], LineState::Unsupported(_)));
        assert_eq!(states[3], LineState::Unsupported(StepError::NoContext));
        assert_eq!(
            check(&["x^2=2", "x^2=3", "x=2"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::NoCounterexample),
                LineState::Unsupported(StepError::NoContext),
            ]
        );
        assert_eq!(
            check(&["x^2=2", "x=1.414"]).lines,
            vec![
                LineState::Premise,
                LineState::Wrong { counterexample: Counterexample::x(Rational::new(707, 500).unwrap()) },
            ]
        );
    }

    #[test]
    fn a_lone_limit_claim_is_checked_and_does_not_supply_context() {
        assert_eq!(
            check(&["lim_{x->1} (x^2-1)/(x-1) = 2"]).lines,
            vec![LineState::Limit {
                value: LimitValue::Finite(Rational::from_int(2)),
                continuity: Continuity::NotContinuousAt(Rational::from_int(1)),
            }]
        );
        assert!(matches!(
            check(&["lim_{x->1} (x+1) = 3"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
        assert_eq!(
            check(&["2x+6=14", "lim_{x->1} (x^2-1)/(x-1) = 3", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Wrong {
                    counterexample: Counterexample::limit(
                        LimitValue::Finite(Rational::from_int(2)),
                        LimitValue::Finite(Rational::from_int(3)),
                        Continuity::NotContinuousAt(Rational::from_int(1)),
                    ),
                },
                LineState::Proven,
            ]
        );
    }

    #[test]
    fn a_lone_trig_claim_is_checked_and_does_not_supply_context() {
        assert!(matches!(
            check(&["sin(pi/6) = 1/2"]).lines.as_slice(),
            [LineState::Trig { .. }]
        ));
        assert!(matches!(
            check(&["sin(pi/6) = sqrt(3)/2"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
        assert_eq!(
            check(&["2x+6=14", "sin(x)^2 + cos(x)^2 = 1", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Trig { proof: TrigProof::Identity { exclusions: false } },
                LineState::Proven,
            ]
        );
        // A trig equation is grey, but as a self-contained claim it neither
        // breaks nor supplies the algebra chain around it.
        assert_eq!(
            check(&["2x+6=14", "sin(x)=0", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::TrigEquation),
                LineState::Proven,
            ]
        );
    }

    #[test]
    fn a_lone_unit_claim_is_checked_and_does_not_supply_context() {
        assert_eq!(check(&["100 cm = 1 m"]).lines, vec![LineState::Unit]);
        assert!(matches!(
            check(&["100 cm = 2 m"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
        assert_eq!(
            check(&["2x+6=14", "1 m = 1 s", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Wrong {
                    counterexample: Counterexample::unit(
                        crate::math::UnitEvidence::Dimensions {
                            actual: "1 m".into(),
                            claimed: "1 s".into(),
                        }
                    )
                },
                LineState::Proven,
            ]
        );
    }

    #[test]
    fn a_lone_discrete_claim_is_checked_and_does_not_supply_context() {
        assert_eq!(check(&["5! = 120"]).lines, vec![LineState::Discrete]);
        assert!(matches!(
            check(&["5! = 24"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
        // A complement with no universe in scope is grey here; the typed
        // box path supplies definitions from the same box.
        assert_eq!(
            check(&["{1}' = {2,3}"]).lines,
            vec![LineState::Unsupported(StepError::UnsupportedDiscrete)]
        );
        assert_eq!(
            check(&["2x+6=14", "C(5,2) = 10", "2x=8"]).lines,
            vec![LineState::Premise, LineState::Discrete, LineState::Proven]
        );
        assert_eq!(
            check(&["2x+6=14", "C(5,2) = 12", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Wrong {
                    counterexample: Counterexample::discrete(crate::math::DiscreteEvidence::Values {
                        left: Rational::from_int(10),
                        right: Rational::from_int(12),
                    }),
                },
                LineState::Proven,
            ]
        );
        // A set definition is context in this path too, never a green
        // verdict; a malformed definition stays grey in place.
        assert_eq!(check(&["A = {1,2}"]).lines, vec![LineState::Premise]);
        assert_eq!(
            check(&["2x+6=14", "A = {1,2}", "2x=8"]).lines,
            vec![LineState::Premise, LineState::Premise, LineState::Proven]
        );
        assert_eq!(
            check(&["U = {1,,2}"]).lines,
            vec![LineState::Unsupported(StepError::DiscreteForm)]
        );
    }

    #[test]
    fn a_lost_quadratic_root_is_wrong_with_exact_evidence() {
        assert_eq!(
            check(&["x^2=9", "x=3", "(x-3)(x+3)=0"]).lines,
            vec![LineState::Premise, wrong(-3), LineState::Recovered]
        );
    }

    #[test]
    fn a_scoped_stats_claim_uses_the_questions_data_list() {
        let states = check(&[
            "data = [2, 3, 3, 7, 10]",
            "mean = 5",
            "median = 4",
            "mode = 3",
        ])
        .lines;
        assert_eq!(states[0], LineState::Premise);
        assert_eq!(states[1], LineState::Stats);
        let LineState::Wrong { counterexample } = &states[2] else {
            panic!("a wrong median must be red: {states:?}");
        };
        assert_eq!(
            counterexample.stats_evidence(),
            Some(&crate::math::StatsEvidence::Value {
                statistic: crate::math::StatKind::Median,
                actual: Rational::from_int(3),
                claimed: Rational::from_int(4),
            })
        );
        assert_eq!(states[3], LineState::Stats);
        // Without a data declaration the same claim stays grey.
        assert_eq!(
            check(&["mean = 5"]).lines,
            vec![LineState::Unsupported(StepError::StatsContext)]
        );
        assert!(matches!(
            check(&["mean of [1, 2, 3] = 3"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
    }

    #[test]
    fn a_stats_line_neither_supplies_nor_breaks_algebra_context() {
        assert_eq!(
            check(&["2x+6=14", "data = [1, 2, 3]", "mean = 2", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Premise,
                LineState::Stats,
                LineState::Proven,
            ]
        );
    }
}
