//! Tracks a written derivation line by line: which line first went wrong,
//! which later lines are carried by that mistake, and where work recovers.
//!
//! The first supported algebra line is context, never automatically correct
//! work. A self-contained limit or derivative claim is checked on its own
//! instead. Nothing here draws or writes a hint.

use crate::math::{
    application_claim, check_step, derivative_claim, discrete_claim, improper_claim,
    integral_claim, is_application_claim, is_bounded_trig_equation, is_bounded_trig_solution,
    is_derivative, is_discrete_claim, is_discrete_set_claim, is_division_claim, division_claim,
    is_constant_claim, is_improper_claim, is_integral_claim, is_method_claim, is_multivar_claim,
    is_radical_claim, plain_arithmetic_claim, plain_polynomial_claim,
    is_vector_claim, is_matrix_claim, coord_claim, is_coord_value_claim, complex_claim,
    is_complex_claim, is_mat172_claim, mat172_claim, method_claim, multivar_claim, vector_claim, matrix_claim, DivisionCheck,
    MethodCheck,
    is_limit, is_one_sided_unit_line, is_percent_claim, is_series_claim, is_stats_claim,
    is_taylor_claim, is_trig_claim, is_unit_claim, percent_claim,
    is_sequence_claim, limit_claim, series_claim, DiscreteScope, GivenScope, ProbabilityScope,
    QuantityLine, QuantityScope, SequenceScope, SequenceVerdict, StatsScope,
    taylor_claim, trig_claim, unit_claim, ApplicationCheck, Continuity, Counterexample,
    DerivativeCheck, DerivativeDomain, DiscreteCheck, ImproperCheck, ImproperVerdict,
    IntegralCheck, IntegralEvidence, LimitValue, SeriesCheck, SeriesResult, StatsCheck, Step,
    StepError, TrigCheck, TrigProof, UnitCheck, MAX_LINE_BYTES,
};
use std::collections::HashMap;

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
    /// A self-contained trig identity proven equal wherever both written
    /// sides are defined, whose written domains differ at the exact angle
    /// (or pair) in the evidence: yellow, never a guess and never red.
    /// Like the other identity claims it neither supplies nor breaks
    /// derivation context.
    TrigDomainOnly { evidence: Box<crate::math::TrigEvidence> },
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
    /// One grouped line of a complete long-division scaffold record
    /// holds exactly the value that cell requires.
    LongDivision,
    /// The line could not be read or proven. It breaks the chain.
    Unsupported(StepError),
}

/// The state of every line, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    pub lines: Vec<LineState>,
}

/// Memoized checker results, keyed by (previous-line context, line text)
/// and stamped with the reader's `CHECKER_VERSION`, so results never
/// survive a change in proof meaning. A step result depends only on its
/// two lines and a self-contained claim only on its own line, so cached
/// states are identical to freshly computed ones; editing one line
/// rechecks only the steps that touch it.
///
/// Lane contract: a lane whose verdict depends on box scope must never use
/// this cache. That covers givens, statistics, probability, discrete
/// definitions and sequence context: build the scope from the full box,
/// check the claim fresh and uncached, and keep it out of cached runs (statistics in this
/// module and givens and probability in `words` already work this way).
/// Only line-pure lanes, whose verdict is fixed by the line (and previous
/// line) alone, may cache. Routing splits by scope dependence, not by lane
/// name, so one lane may cache its pure subcases and stay fresh for its scoped ones.
#[derive(Default)]
pub struct CheckCache {
    steps: HashMap<u64, (String, String, Step)>,
    claims: HashMap<u64, (String, LineState)>,
    flags: HashMap<String, u32>,
    hits: usize,
    misses: usize,
}

const MAX_CACHED_STEPS: usize = 4096;
const MAX_CACHED_CLAIMS: usize = 2048;
const MAX_CACHED_FLAGS: usize = 4096;

impl CheckCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Lookups served from the cache.
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Lookups that ran the checker.
    pub fn misses(&self) -> usize {
        self.misses
    }

    #[cfg(test)]
    pub(crate) fn flags_len(&self) -> usize {
        self.flags.len()
    }
}

const UNIT: u32 = 1 << 0;
const LIMIT: u32 = 1 << 1;
const DERIVATIVE: u32 = 1 << 2;
const IMPROPER: u32 = 1 << 3;
const INTEGRAL: u32 = 1 << 4;
const METHOD: u32 = 1 << 5;
const MATRIX: u32 = 1 << 6;
const VECTOR: u32 = 1 << 7;
const MULTIVAR: u32 = 1 << 8;
const COORD: u32 = 1 << 9;
const DIVISION: u32 = 1 << 10;
const TAYLOR: u32 = 1 << 11;
const SERIES: u32 = 1 << 12;
const SEQUENCE_CLAIM: u32 = 1 << 14;
const STATS_CLAIM: u32 = 1 << 16;
const APPLICATION: u32 = 1 << 17;
const DISCRETE_SET: u32 = 1 << 19;
const DISCRETE_CLAIM: u32 = 1 << 20;
const BOUNDED: u32 = 1 << 21;
const TRIG: u32 = 1 << 22;
const COMPLEX: u32 = 1 << 23;
const RADICAL: u32 = 1 << 24;
const CONSTANT: u32 = 1 << 25;
const PERCENT: u32 = 1 << 26;
const MAT172: u32 = 1 << 27;
fn line_flags(line: &str) -> u32 {
    let mut flags = 0;
    for (bit, found) in [
        (UNIT, is_unit_claim(line)),
        (LIMIT, is_limit(line)),
        (DERIVATIVE, is_derivative(line)),
        (IMPROPER, is_improper_claim(line)),
        (INTEGRAL, is_integral_claim(line)),
        (METHOD, is_method_claim(line)),
        (MATRIX, is_matrix_claim(line)),
        (VECTOR, is_vector_claim(line)),
        (MULTIVAR, is_multivar_claim(line)),
        (COORD, is_coord_value_claim(line)),
        (DIVISION, is_division_claim(line)),
        (TAYLOR, is_taylor_claim(line)),
        (SERIES, is_series_claim(line)),
        (SEQUENCE_CLAIM, is_sequence_claim(line)),
        (STATS_CLAIM, is_stats_claim(line)),
        (APPLICATION, is_application_claim(line)),
        (DISCRETE_SET, is_discrete_set_claim(line)),
        (DISCRETE_CLAIM, is_discrete_claim(line)),
        (BOUNDED, is_bounded_trig_equation(line)),
        (TRIG, is_trig_claim(line)),
        (COMPLEX, is_complex_claim(line)),
        (MAT172, is_mat172_claim(line)),
        (RADICAL, is_radical_claim(line)),
        (CONSTANT, is_constant_claim(line)),
        (PERCENT, is_percent_claim(line)),
    ] {
        if found {
            flags |= bit;
        }
    }
    flags
}
fn cached_flags(cache: &mut Option<&mut CheckCache>, line: &str) -> u32 {
    let Some(cache) = cache.as_deref_mut() else {
        return line_flags(line);
    };
    if let Some(flags) = cache.flags.get(line) {
        return *flags;
    }
    let flags = line_flags(line);
    if cache.flags.len() >= MAX_CACHED_FLAGS {
        cache.flags.clear();
    }
    cache.flags.insert(line.to_string(), flags);
    flags
}
fn cache_key(previous: &str, current: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64
        ^ crate::reader::CHECKER_VERSION.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    for part in [previous, current] {
        for byte in part.bytes() {
            h ^= byte as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}


fn cached_step(cache: &mut Option<&mut CheckCache>, previous: &str, current: &str) -> Step {
    let Some(cache) = cache.as_deref_mut() else {
        return check_step(previous, current);
    };
    let key = cache_key(previous, current);
    let hit = cache
        .steps
        .get(&key)
        .filter(|(p, c, _)| p == previous && c == current)
        .map(|entry| entry.2.clone());
    if let Some(step) = hit {
        cache.hits += 1;
        return step;
    }
    cache.misses += 1;
    let step = check_step(previous, current);
    if cache.steps.len() >= MAX_CACHED_STEPS {
        cache.steps.clear();
    }
    cache.steps.insert(key, (previous.to_string(), current.to_string(), step.clone()));
    step
}

fn cached_line(
    cache: &mut Option<&mut CheckCache>,
    line: &str,
    make: impl FnOnce(&str) -> LineState,
) -> LineState {
    let Some(cache) = cache.as_deref_mut() else {
        return make(line);
    };
    let key = cache_key(line, "");
    let hit = cache
        .claims
        .get(&key)
        .filter(|(text, _)| text == line)
        .map(|entry| entry.1.clone());
    if let Some(state) = hit {
        cache.hits += 1;
        return state;
    }
    cache.misses += 1;
    let state = make(line);
    if cache.claims.len() >= MAX_CACHED_CLAIMS {
        cache.claims.clear();
    }
    cache.claims.insert(key, (line.to_string(), state.clone()));
    state
}

/// Checks an ordered derivation. Every line after the first is compared with
/// the latest proven line, not with the line immediately above it. A box
/// that names one free variable under another name reads that name as `x`
/// for proof and keeps the written name in evidence; two names keep their
/// written spelling exactly (see `math::unknown`).
pub fn check(lines: &[&str]) -> Derivation {
    check_inner_with_deps(lines, None, None, false).0
}

/// Like [`check`], reusing results in `cache` for lines and steps already
/// seen. The derivation is identical either way.
pub fn check_with_cache(lines: &[&str], cache: &mut CheckCache) -> Derivation {
    check_inner_with_deps(lines, Some(cache), None, false).0
}

/// Like [`check`], plus for each line the exact set of other line indices
/// its verdict depended on. A `Wrong` or `Carried` line carries `Some`:
/// the last proven line an algebra step (or a bounded trig solution) was
/// judged against, every scope or declaration line a scoped claim used,
/// the root of a `Carried` line, or an empty set for a claim judged on its
/// own line alone. Every other line carries `None`: its verdict is not a
/// red verdict, so no dependency set is recorded for it. The sets are
/// computed in the same code paths that choose each reference, so they
/// cannot drift from the verdicts; [`check`] discards them and reports
/// exactly the derivation it always has.
pub fn check_with_deps(lines: &[&str]) -> (Derivation, Vec<Option<Vec<usize>>>) {
    check_inner_with_deps(lines, None, None, false)
}

/// Like [`check_with_cache`], for callers (such as typed text boxes) that have
/// already run `QuantityScope` over the full box with all reserved names and
/// must not re-discover scalar quantities from a filtered sub-slice.
pub(crate) fn check_with_cache_no_quantities(lines: &[&str], cache: &mut CheckCache) -> Derivation {
    check_inner_with_deps(lines, Some(cache), Some(QuantityScope::default()), false).0
}

/// Like [`check_with_deps`], reusing results in `cache`. The derivation
/// and the dependency sets are identical either way.
pub fn check_with_cache_and_deps(
    lines: &[&str],
    cache: &mut CheckCache,
) -> (Derivation, Vec<Option<Vec<usize>>>) {
    check_inner_with_deps(lines, Some(cache), None, false)
}

/// Like [`check_with_cache_and_deps`], for blank freeform pages where
/// standalone closed arithmetic relations (`6+2=6`, `3+2=6`, `4+4=8`) and
/// single-variable polynomial identities/contradictions are checked
/// independently as true/false claims.
pub fn check_freeform_with_cache_and_deps(
    lines: &[&str],
    cache: &mut CheckCache,
) -> (Derivation, Vec<Option<Vec<usize>>>) {
    check_inner_with_deps(lines, Some(cache), None, true)
}

/// The quantity and trig scope for a box, with names owned by the other
/// scoped lanes kept out. The reader and the typed path both use this one
/// scope before algebra.
fn quantity_scope(lines: &[&str]) -> QuantityScope {
    let givens = GivenScope::new(lines);
    let discrete = DiscreteScope::new(lines);
    let probs = ProbabilityScope::new(lines);
    let mut reserved = givens.names();
    reserved.extend(discrete.names());
    reserved.extend(probs.names());
    QuantityScope::with_reserved(lines, &reserved)
}

fn check_inner_with_deps(
    lines: &[&str],
    cache: Option<&mut CheckCache>,
    quantities: Option<QuantityScope>,
    freeform: bool,
) -> (Derivation, Vec<Option<Vec<usize>>>) {
    let Some(unknown) = crate::math::one_unknown(lines) else {
        return check_named_with_deps(lines, cache, quantities, freeform);
    };
    let quantities = quantities.unwrap_or_else(|| quantity_scope(lines));
    let written: Vec<String> = lines
        .iter()
        .enumerate()
        .map(|(at, line)| {
            // A one-sided unit line is not an algebra equation. A quantity
            // or trig line is judged by its own lane. Keep both written so
            // the lane sees the student's name instead of a rewritten `x`.
            if is_one_sided_unit_line(line) || quantities.owns(at) {
                line.to_string()
            } else {
                crate::math::rewrite(line, unknown)
            }
        })
        .collect();
    let named: Vec<&str> = written.iter().map(String::as_str).collect();
    let (mut derivation, deps) = check_named_with_deps(&named, cache, Some(quantities), freeform);
    for state in &mut derivation.lines {
        rename_evidence(state, unknown.written());
    }
    (derivation, deps)
}

fn check_named_with_deps(
    lines: &[&str],
    mut cache: Option<&mut CheckCache>,
    quantities: Option<QuantityScope>,
    freeform: bool,
) -> (Derivation, Vec<Option<Vec<usize>>>) {
    let mut states = Vec::with_capacity(lines.len());
    let mut deps: Vec<Option<Vec<usize>>> = vec![None; lines.len()];
    let mut arith_flags = vec![false; lines.len()];
    let mut last_proven: Option<usize> = None;
    let mut root: Option<usize> = None;
    let mut broken = false;
    // An over-budget set claim keeps the chain (it is spliced, not a step),
    // but within budget its own verdict is never `Premise`, so it still
    // takes the first line's place: algebra after it gets no premise.
    let mut premise_taken = false;
    // A bounded trig equation is the premise for its own solution set. The
    // exercise is self-contained, so it keeps its own root and leaves the
    // algebra context untouched.
    let mut bounded: Option<usize> = None;
    let mut bounded_root: Option<usize> = None;
    // Premise lines of a consecutive-line system (CHK-51): linear equations
    // joined so far, judged as one context by the lines that follow them.
    let mut system_premises: Vec<usize> = Vec::new();
    // Consecutive linear equations in general single-letter variables (e.g.
    // `A + B = 0`, `A - B = 1` from partial fractions or physics).
    let mut any_system_premises: Vec<usize> = Vec::new();
    // Multi-step partial-fraction decomposition context (`1/(x^2-1) = A/(x-1)+B/(x+1)`).
    let mut partial_ctx: Option<(usize, crate::math::PartialContext)> = None;
    // One explicit data list may serve every statistics claim in this
    // box or question, before or after the declaration line.
    let stats_scope = StatsScope::new(lines);
    // Finite-set definitions scope every set claim in this box or question,
    // exactly as in a typed box, so both paths judge a claim the same way.
    let discrete_scope = DiscreteScope::new(lines);
    // Listed starts and stated sequence terms scope every nth-term claim in
    // this box or question, exactly as in a typed box.
    let sequence_scope = SequenceScope::new(lines);
    // A scalar quantity scope is context for its own box, exactly as in a
    // typed box. Its lines are judged from the definitions, not from the
    // algebra chain, so they neither supply nor break a premise. Set names
    // are not scalar quantities.
    let givens = GivenScope::new(lines);
    let probs = ProbabilityScope::new(lines);
    let quantities = match quantities {
        Some(quantities) => quantities,
        None => {
            let mut reserved = givens.names();
            reserved.extend(discrete_scope.names());
            reserved.extend(probs.names());
            QuantityScope::with_reserved(lines, &reserved)
        }
    };
    for (i, line) in lines.iter().enumerate() {
        // Past the per-line input budget a line is grey, never parsed, so no
        // single line can force unbounded checker work. Context lines are
        // the exception in one respect only: a `data` declaration, a valid
        // finite-set definition and a scoped set claim are context or
        // spliced claims, not algebra steps, so they stay transparent to
        // the chain exactly as within budget, and the next step keeps its
        // context. A malformed set definition still breaks the chain.
        // Surrounding spaces are not checker work, so they do not count.
        if line.trim().len() > MAX_LINE_BYTES {
            bounded = None;
            bounded_root = None;
            states.push(LineState::Unsupported(StepError::Overflow));
            let context = stats_scope.is_declaration(i)
                || (discrete_scope.is_definition(i)
                    && discrete_scope.definition_error(i).is_none());
            if context {
                // Within budget a context line is `Premise`: it neither
                // supplies nor takes the first algebra line's place.
            } else if is_discrete_set_claim(line) {
                premise_taken = true;
            } else {
                broken = true;
                last_proven = None;
                root = None;
            }
            continue;
        }
        if let Some(quantity) = quantities.line(i) {
            // Quantity lines are transparent: a bounded equation keeps its
            // pending solution context across them.
            let state = match quantity {
                QuantityLine::Context => LineState::Premise,
                QuantityLine::Right => LineState::Proven,
                QuantityLine::Wrong { counterexample } => LineState::Wrong {
                    counterexample: counterexample.clone(),
                },
                QuantityLine::Grey(error) => LineState::Unsupported(*error),
            };
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(quantities.judged_against(i).into_iter().collect());
            }
            states.push(state);
            continue;
        }
        // A unit shape with a number on only one side is not a conversion.
        // It stays grey instead of reaching algebra as a scalar step.
        if is_one_sided_unit_line(line) {
            bounded = None;
            bounded_root = None;
            states.push(LineState::Unsupported(StepError::UnsupportedQuantity));
            continue;
        }
        let flags = cached_flags(&mut cache, line);
        // A unit claim is a self-contained exercise. It is judged on its own
        // and neither supplies nor breaks algebra context. It also ends a
        // pending bounded trig equation: the solution must follow it directly.
        if flags & UNIT != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match unit_claim(line) {
                Ok(UnitCheck::Right) => LineState::Unit,
                Ok(UnitCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::unit(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A percent claim is self-contained: it names no variable, so it is
        // judged on its own and neither supplies nor breaks algebra context.
        if flags & PERCENT != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match percent_claim(line) {
                Ok(Step::Right) => LineState::Proven,
                Ok(Step::Wrong { counterexample }) => LineState::Wrong { counterexample },
                Ok(Step::Unsupported(error)) => LineState::Unsupported(error),
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A limit claim is an exercise in itself, not a step from the line
        // above. It is judged even when it is the first line, and it neither
        // supplies nor breaks context for an algebra derivation.
        if flags & LIMIT != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match limit_claim(line) {
                Ok(claim) if claim.holds() => LineState::Limit {
                    value: claim.actual,
                    continuity: claim.continuity,
                },
                Ok(claim) => LineState::Wrong {
                    counterexample: Counterexample::limit(
                        claim.actual,
                        claim.claimed,
                        claim.continuity,
                    ),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A derivative claim is also an exercise in itself. It is checked on
        // its own, and it neither supplies nor breaks algebra context.
        if flags & DERIVATIVE != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match derivative_claim(line) {
                Ok(DerivativeCheck::Right { domain }) => LineState::Derivative { domain },
                Ok(DerivativeCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::derivative(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // An improper integral is checked before the proper integral lane,
        // whose notation it shares. Each piece is measured by its own limit.
        if flags & IMPROPER != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match improper_claim(line) {
                Ok(ImproperCheck::Right(verdict)) => LineState::Improper { verdict },
                Ok(ImproperCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(IntegralEvidence::Improper(evidence)),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // An integration claim is self-contained too: an antiderivative is
        // proven by differentiating it, and a definite integral has its own
        // exact value. It neither supplies nor breaks algebra context.
        if flags & INTEGRAL != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match integral_claim(line) {
                Ok(IntegralCheck::Antiderivative { family, domain }) => {
                    LineState::Integral { family, domain }
                }
                Ok(IntegralCheck::Definite) => LineState::Definite,
                Ok(IntegralCheck::Area) => LineState::Area,
                Ok(IntegralCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // An integration-method step states its own whole result, so it is
        // judged on its own and neither supplies nor breaks algebra context.
        if flags & METHOD != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match method_claim(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A bracket-matrix claim states its whole result, so it is judged
        // on its own and neither supplies nor breaks algebra context. It
        // is checked before the vector lane, whose detector also matches
        // a nested bracket.
        if flags & MATRIX != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match matrix_claim(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A bracket-vector claim states its whole result, so it is judged on
        // its own and neither supplies nor breaks algebra context.
        if flags & VECTOR != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match vector_claim(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A two-variable claim states its whole result, so it is judged on
        // its own and neither supplies nor breaks algebra context.
        if flags & MULTIVAR != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match multivar_claim(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A coordinate-geometry value claim states its whole result, so it
        // is judged on its own and neither supplies nor breaks context.
        if flags & COORD != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match coord_claim(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A quotient-and-remainder claim is self-contained too. It states the
        // whole division result, so it neither supplies nor breaks algebra
        // context.
        if flags & DIVISION != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match division_claim(line) {
                Ok(DivisionCheck::Right) => LineState::Proven,
                Ok(DivisionCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::division(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A Taylor or power-series claim is self-contained too. Its proof is
        // coefficient-by-coefficient, and an approximation is never treated as
        // equality with the original function.
        if flags & TAYLOR != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match taylor_claim(line) {
                Ok(SeriesCheck::Right(result)) => LineState::Series { result },
                Ok(SeriesCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::series(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A sequence, finite-sum or series claim is self-contained too. Its
        // proof never treats a partial sum or a plausible answer as evidence.
        if flags & SERIES != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match series_claim(line) {
                Ok(SeriesCheck::Right(result)) => LineState::Series { result },
                Ok(SeriesCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::series(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A listed sequence start is context for this box or question, not a
        // graded claim. A conflicting second list is grey where written.
        // Either way it leaves the algebra chain untouched.
        if sequence_scope.is_list(i) {
            bounded = None;
            bounded_root = None;
            states.push(match sequence_scope.list_error(i) {
                Some(error) => LineState::Unsupported(error),
                None => LineState::Premise,
            });
            continue;
        }
        // An nth-term claim is judged against this box's stated sequence,
        // fresh and uncached because its verdict depends on that scope. A
        // stated term or parameter line no other line decides is context.
        // Bare `d = ...` / `r = ...` lines only enter this lane when the box
        // actually has sequence context, so `2r = 8 / r = 4` stays algebra.
        if flags & SEQUENCE_CLAIM != 0 && sequence_scope.claims_line(i) {
            bounded = None;
            bounded_root = None;
            match sequence_scope.check_at(i, line) {
                Ok(SequenceVerdict::Right { name }) => {
                    states.push(LineState::Series {
                        result: SeriesResult::NthTerm { name },
                    });
                }
                Ok(SequenceVerdict::Wrong { evidence, used }) => {
                    deps[i] = Some(used);
                    states.push(LineState::Wrong {
                        counterexample: Counterexample::series(evidence),
                    });
                }
                Ok(SequenceVerdict::Context) => states.push(LineState::Premise),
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
        if flags & STATS_CLAIM != 0 {
            bounded = None;
            bounded_root = None;
            match stats_scope.check(line) {
                Ok(StatsCheck::Right) => states.push(LineState::Stats),
                Ok(StatsCheck::Wrong { evidence }) => {
                    deps[i] = Some(stats_scope.claim_data_lines(line));
                    states.push(LineState::Wrong {
                        counterexample: Counterexample::stats(evidence),
                    });
                }
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A tangent, monotonic or extremum claim is also self-contained. It is
        // judged on its own and neither supplies nor breaks algebra context.
        if flags & APPLICATION != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match application_claim(line) {
                Ok(ApplicationCheck::Right) => LineState::Application,
                Ok(ApplicationCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::application(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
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
        if flags & DISCRETE_SET != 0 {
            bounded = None;
            bounded_root = None;
            match discrete_scope.check(line) {
                Ok(DiscreteCheck::Right) => states.push(LineState::Discrete),
                Ok(DiscreteCheck::Wrong { evidence }) => {
                    deps[i] = Some(discrete_scope.used_definition_lines(line));
                    states.push(LineState::Wrong {
                        counterexample: Counterexample::discrete(evidence),
                    });
                }
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A logic, congruence, counting or Big-O claim is self-contained
        // too. It is judged on its own finite witness space and neither
        // supplies nor breaks algebra context.
        if flags & DISCRETE_CLAIM != 0 {
            bounded = None;
            bounded_root = None;
            match discrete_claim(line) {
                Ok(DiscreteCheck::Right) => states.push(LineState::Discrete),
                Ok(DiscreteCheck::Wrong { evidence }) => {
                    deps[i] = Some(Vec::new());
                    states.push(LineState::Wrong {
                        counterexample: Counterexample::discrete(evidence),
                    });
                }
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        // A bounded trig equation is a self-contained exercise too. It is the
        // premise of its own solution set and neither supplies nor breaks
        // algebra context.
        if flags & BOUNDED != 0 {
            match cached_step(&mut cache, line, line) {
                Step::Right => {
                    states.push(LineState::Premise);
                    bounded = Some(i);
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
                match cached_step(&mut cache, lines[equation], line) {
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
                            deps[i] = Some(vec![equation, root]);
                            states.push(LineState::Carried { root, counterexample });
                        } else {
                            deps[i] = Some(vec![equation]);
                            states.push(LineState::Wrong { counterexample });
                            bounded_root = Some(i);
                        }
                    }
                    Step::Unsupported(error) => {
                        states.push(LineState::Unsupported(error));
                        // A partial solution set is grey but does not end
                        // the exercise: later solution lines are still
                        // judged against this equation. It is not an
                        // error, so a later false line is never blamed on
                        // it.
                        if error != StepError::IncompleteSolutions {
                            bounded = None;
                            bounded_root = None;
                        }
                    }
                }
                continue;
            }
        }
        // A trig value or identity is also a self-contained exercise. It is
        // judged on its own and neither supplies nor breaks algebra context.
        if flags & TRIG != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match trig_claim(line) {
                Ok(TrigCheck::Right(proof)) => LineState::Trig { proof },
                Ok(TrigCheck::DomainOnly(evidence)) => {
                    LineState::TrigDomainOnly { evidence }
                }
                Ok(TrigCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::trig(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // An exact complex-arithmetic claim states both exact sides, so it
        // is judged on its own and neither supplies nor breaks context.
        if flags & COMPLEX != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match complex_claim(line) {
                Step::Right => LineState::Proven,
                Step::Wrong { counterexample } => LineState::Wrong { counterexample },
                Step::Unsupported(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A Wake Tech MAT-172 self-contained claim is judged on its own and
        // neither supplies nor breaks algebra context.
        if flags & MAT172 != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match mat172_claim(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // A constant radical or exact constant claim, such as
        // `sqrt(2) = 1.414`, `ln(2) + ln(3) = ln(6)` or `pi*3^2 = 9pi`, is a
        // self-contained exercise too: it names no variable, so it is judged
        // on its own and neither supplies nor breaks algebra context.
        if flags & (RADICAL | CONSTANT) != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match check_step(line, line) {
                Step::Right => LineState::Proven,
                Step::Wrong { counterexample } => LineState::Wrong { counterexample },
                Step::Unsupported(error) => LineState::Unsupported(error),
            });
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
            }
            states.push(state);
            continue;
        }
        // The first supported algebra line is the premise, wherever it
        // sits: valid definitions and data declarations before it are
        // context lines and do not take its place. A self-contained claim
        // first still leaves following algebra without context, exactly as
        // a limit first does on the main checker. Transparent over-budget
        // context lines (grey Overflow above) count as context here too;
        // an over-budget set claim does not, as within budget.
        // Multi-step partial-fraction decomposition: once a parametric setup
        // line (`1/(x^2-1) = A/(x-1) + B/(x+1)`) starts the derivation, each
        // subsequent line is checked exactly as:
        //   1. An equivalent cleared-denominator / expanded identity in `x, A, B, ...`
        //   2. A coefficient-matching or cover-up equation in `A, B, ...`
        //   3. The final parameter-free rational identity matching the original LHS
        if let Some((ctx_at, ref pctx)) = partial_ctx.clone() {
            if let Some(mut next_ctx) = crate::math::parse_partial_context(line, Some(pctx.params())) {
                match pctx.same_identity(&next_ctx) {
                    Ok(true) => {
                        states.push(if root.is_some() { LineState::Recovered } else { LineState::Proven });
                        next_ctx.preserve_origin(pctx);
                        partial_ctx = Some((i, next_ctx));
                        root = None;
                        continue;
                    }
                    Ok(false) => {
                        let counterexample = Counterexample::identity(crate::math::Rational::ZERO);
                        if let Some(r) = root {
                            deps[i] = Some(vec![ctx_at, r]);
                            states.push(LineState::Carried { root: r, counterexample });
                        } else {
                            deps[i] = Some(vec![ctx_at]);
                            states.push(LineState::Wrong { counterexample });
                            root = Some(i);
                        }
                        continue;
                    }
                    Err(e) => {
                        states.push(LineState::Unsupported(e));
                        partial_ctx = None;
                        last_proven = None;
                        root = None;
                        broken = true;
                        continue;
                    }
                }
            }
            if let Some(step) = pctx.check_param_line(line) {
                match step {
                    Step::Right => {
                        states.push(if root.is_some() { LineState::Recovered } else { LineState::Proven });
                        root = None;
                    }
                    Step::Wrong { counterexample } => {
                        if let Some(r) = root {
                            deps[i] = Some(vec![ctx_at, r]);
                            states.push(LineState::Carried { root: r, counterexample });
                        } else {
                            deps[i] = Some(vec![ctx_at]);
                            states.push(LineState::Wrong { counterexample });
                            root = Some(i);
                        }
                    }
                    Step::Unsupported(e) => {
                        states.push(LineState::Unsupported(e));
                    }
                }
                continue;
            }
            if let Some(step) = pctx.check_final_line(line) {
                match step {
                    Step::Right => {
                        states.push(if root.is_some() { LineState::Recovered } else { LineState::Proven });
                        partial_ctx = None;
                        root = None;
                    }
                    Step::Wrong { counterexample } => {
                        if let Some(r) = root {
                            deps[i] = Some(vec![ctx_at, r]);
                            states.push(LineState::Carried { root: r, counterexample });
                        } else {
                            deps[i] = Some(vec![ctx_at]);
                            states.push(LineState::Wrong { counterexample });
                            root = Some(i);
                        }
                    }
                    Step::Unsupported(e) => {
                        states.push(LineState::Unsupported(e));
                    }
                }
                continue;
            }
            // Any unrelated line leaves the partial-fraction context cleanly.
            partial_ctx = None;
        }
        // On blank freeform pages, check standalone plain numeric relations
        // (`6+2=6`, `3+2=6`, `4+4=8`, `2+2=4`) and standalone polynomial
        // identities/contradictions (`3(x+2)=3x+6`, `3(x+2)=3x+3`) independently
        // without disturbing an active conditional algebra chain. Only inside
        // an active contradiction derivation (e.g. `x+1=x` -> `0=1` or
        // `3(x+2)=3x+3` -> `3x+6=3x+3` -> `6=3`) do equivalent false steps
        // continue through the derivation checker.
        let in_multi_var_system = system_premises.iter().any(|&p| {
            crate::system::parse_line(lines[p]).is_ok_and(|s| s.vars().len() >= 2)
        }) || any_system_premises.iter().any(|&p| {
            crate::system::parse_line_any(lines[p]).is_ok_and(|s| s.vars().len() >= 2)
        });
        let freeform_standalone_ok = freeform && !premise_taken && !in_multi_var_system;
        // Inside an active derivation, trivial reflexive equalities (`6=6`, `0=0`,
        // `x=x`) drop constraints and must be checked against `last_proven` instead
        // of getting a free standalone green.
        let is_reflexive = line
            .split_once('=')
            .is_some_and(|(l, r)| {
                !r.contains('=')
                    && l.chars()
                        .filter(|c| !c.is_whitespace())
                        .eq(r.chars().filter(|c| !c.is_whitespace()))
            });
        let active_contradiction = last_proven.and_then(|last| {
            let (s, d, v) = plain_polynomial_claim(lines[last])?;
            matches!(s, Step::Wrong { .. }).then_some((last, d, v))
        });
        let active_arith_contradiction = last_proven.filter(|&last| {
            plain_arithmetic_claim(lines[last])
                .is_some_and(|s| matches!(s, Step::Wrong { .. }))
        });
        if freeform_standalone_ok && !(last_proven.is_some() && is_reflexive) {
            if let Some(step) = plain_arithmetic_claim(line) {
                let continues_contradiction = active_contradiction
                    .map(|(last, _, _)| last)
                    .or(active_arith_contradiction)
                    .is_some_and(|last| {
                        matches!(step, Step::Wrong { .. })
                            && matches!(cached_step(&mut cache, lines[last], line), Step::Right)
                    });
                if !continues_contradiction {
                    let state = match step {
                        Step::Right => LineState::Proven,
                        Step::Wrong { counterexample } => {
                            deps[i] = Some(Vec::new());
                            LineState::Wrong { counterexample }
                        }
                        Step::Unsupported(error) => LineState::Unsupported(error),
                    };
                    states.push(state);
                    arith_flags[i] = true;
                    continue;
                }
            }
            if let Some((step, diff, var)) = plain_polynomial_claim(line) {
                let continues_contradiction = active_contradiction.is_some_and(|(last, prev_diff, prev_var)| {
                    let same = line
                        .chars()
                        .filter(|c| !c.is_whitespace())
                        .eq(lines[last].chars().filter(|c| !c.is_whitespace()));
                    !same
                        && var == prev_var
                        && matches!(step, Step::Wrong { .. })
                        && diff.numer().unsigned_abs() == prev_diff.numer().unsigned_abs()
                        && diff.denom() == prev_diff.denom()
                        && matches!(cached_step(&mut cache, lines[last], line), Step::Right)
                });
                let starts_contradiction_derivation = last_proven.is_none()
                    && !broken
                    && matches!(step, Step::Wrong { .. })
                    && lines.get(i + 1).is_some_and(|next| {
                        let same = next
                            .chars()
                            .filter(|c| !c.is_whitespace())
                            .eq(line.chars().filter(|c| !c.is_whitespace()));
                        if same {
                            return false;
                        }
                        let is_arith_false = plain_arithmetic_claim(next)
                            .is_some_and(|s| matches!(s, Step::Wrong { .. }));
                        let is_same_mismatch = plain_polynomial_claim(next).is_some_and(|(s, d, v)| {
                            matches!(s, Step::Wrong { .. })
                                && v == var
                                && d.numer().unsigned_abs() == diff.numer().unsigned_abs()
                                && d.denom() == diff.denom()
                        });
                        (is_arith_false || is_same_mismatch)
                            && matches!(cached_step(&mut cache, line, next), Step::Right)
                    });
                if !continues_contradiction && !starts_contradiction_derivation {
                    let state = match step {
                        Step::Right => LineState::Proven,
                        Step::Wrong { counterexample } => {
                            deps[i] = Some(Vec::new());
                            LineState::Wrong { counterexample }
                        }
                        Step::Unsupported(error) => LineState::Unsupported(error),
                    };
                    states.push(state);
                    arith_flags[i] = true;
                    continue;
                }
            }
        }
        if last_proven.is_none()
            && !broken
            && !premise_taken
            && states.iter().enumerate().all(|(j, state)| {
                quantities.owns(j)
                    || arith_flags[j]
                    || matches!(
                        state,
                        LineState::Premise | LineState::Unsupported(StepError::Overflow)
                    )
            })
        {
            if let Some(pctx) = crate::math::parse_partial_context(line, None) {
                states.push(LineState::Premise);
                last_proven = Some(i);
                partial_ctx = Some((i, pctx));
                continue;
            }
            match cached_step(&mut cache, line, line) {
                Step::Right => {
                    states.push(LineState::Premise);
                    last_proven = Some(i);
                    // A linear equation first line may be the first equation
                    // of a consecutive-line system; later lines decide.
                    if crate::system::context(&[line]).is_ok() {
                        system_premises = vec![i];
                    } else if crate::system::context_any(&[line]).is_ok() {
                        any_system_premises = vec![i];
                    }
                }
                Step::Unsupported(e) => {
                    if let Ok(sys) = crate::system::context_any(&[line]) {
                        if sys.vars().len() >= 2 {
                            states.push(LineState::Premise);
                            last_proven = Some(i);
                            any_system_premises = vec![i];
                            continue;
                        }
                    }
                    states.push(LineState::Unsupported(e));
                    broken = true;
                }
                // A self-contained numeric, proportion, or approximation
                // statement like `2 + 2 = 5` is already provably false on its
                // own; show that counterexample red instead of hiding it grey.
                Step::Wrong { counterexample } => {
                    states.push(LineState::Wrong { counterexample });
                    deps[i] = Some(Vec::new());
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
        // A run of consecutive linear-equation lines can be one system
        // written over several lines (CHK-51): while the lines joined so
        // far do not determine their variables, a further equation that
        // does not follow from them yet still holds together with them is
        // another premise of the system, not a wrong step — the two
        // readings cannot be told apart, so it stays grey. Once the joined
        // lines determine every variable,
        // each following line is judged against the whole system: green
        // when it follows (a partial solution, an elimination step or the
        // full solution), red at an exact point of the system otherwise.
        // Runs naming one variable never take this path, so ordinary
        // one-variable derivations keep their pairwise meaning exactly.
        // The verdict depends on every premise line, so it is computed
        // fresh and never cached by a pair of lines.
        if !system_premises.is_empty() {
            let premise_lines: Vec<&str> =
                system_premises.iter().map(|&at| lines[at]).collect();
            let handled = (|| -> Option<()> {
                let ctx = crate::system::context(&premise_lines).ok()?;
                let line_system = crate::system::parse_line(line).ok()?;
                let mut vars: Vec<char> = ctx.vars().to_vec();
                for name in line_system.vars() {
                    if !vars.contains(name) {
                        vars.push(*name);
                    }
                }
                if !(2..=3).contains(&vars.len()) {
                    return None;
                }
                let new_variable =
                    line_system.vars().iter().any(|name| !ctx.vars().contains(name));
                if new_variable {
                    if root.is_some() {
                        return None;
                    }
                    let mut joined = premise_lines.clone();
                    joined.push(line);
                    // Only a line the premises can still satisfy together
                    // joins the system; one that contradicts them is judged
                    // pairwise below, exactly as a wrong step is today.
                    if crate::system::context(&joined).ok()?.is_inconsistent() {
                        return None;
                    }
                    system_premises.push(i);
                    states.push(LineState::Premise);
                    return Some(());
                }
                let line_over = crate::system::over(line, ctx.vars()).ok()?;
                let witness = crate::system::entails(&ctx, &line_over).ok()?;
                if witness.is_some()
                    && root.is_none()
                    && !ctx.is_inconsistent()
                    && !ctx.is_determined()
                {
                    // Another equation of a still-open system, when the
                    // lines still hold together: a premise, grey exactly
                    // as the first line is. One that contradicts them is
                    // a wrong rewrite, judged below and red at an exact
                    // point, as it was before this lane existed.
                    let mut joined = premise_lines.clone();
                    joined.push(line);
                    if !crate::system::context(&joined).ok()?.is_inconsistent() {
                        system_premises.push(i);
                        states.push(LineState::Premise);
                        return Some(());
                    }
                }
                match witness {
                    None => {
                        states.push(if root.is_some() {
                            LineState::Recovered
                        } else {
                            LineState::Proven
                        });
                        root = None;
                    }
                    Some(witness) => {
                        let counterexample = Counterexample::point(witness);
                        if let Some(root_at) = root {
                            let mut used = system_premises.clone();
                            used.push(root_at);
                            deps[i] = Some(used);
                            states.push(LineState::Carried {
                                root: root_at,
                                counterexample,
                            });
                        } else {
                            deps[i] = Some(system_premises.clone());
                            states.push(LineState::Wrong { counterexample });
                            root = Some(i);
                        }
                    }
                }
                Some(())
            })();
            if handled.is_some() {
                continue;
            }
        }
        // Any line the pairwise checker handles ends the system run.
        system_premises.clear();
        // General-letter linear system (e.g. `A + B = 0`, `A - B = 1`, `A = 1/2`, `B = -1/2`).
        if !any_system_premises.is_empty() {
            let premise_lines: Vec<&str> =
                any_system_premises.iter().map(|&at| lines[at]).collect();
            let handled = (|| -> Option<()> {
                let ctx = crate::system::context_any(&premise_lines).ok()?;
                let line_system = crate::system::parse_line_any(line).ok()?;
                let mut vars: Vec<char> = ctx.vars().to_vec();
                for name in line_system.vars() {
                    if !vars.contains(name) {
                        vars.push(*name);
                    }
                }
                if !(2..=3).contains(&vars.len()) {
                    return None;
                }
                let new_variable =
                    line_system.vars().iter().any(|name| !ctx.vars().contains(name));
                if new_variable {
                    if root.is_some() {
                        return None;
                    }
                    let mut joined = premise_lines.clone();
                    joined.push(line);
                    if crate::system::context_any(&joined).ok()?.is_inconsistent() {
                        return None;
                    }
                    any_system_premises.push(i);
                    states.push(LineState::Premise);
                    return Some(());
                }
                let line_over = crate::system::over_any(line, ctx.vars()).ok()?;
                let witness = crate::system::entails(&ctx, &line_over).ok()?;
                if witness.is_some()
                    && root.is_none()
                    && !ctx.is_inconsistent()
                    && !ctx.is_determined()
                {
                    let mut joined = premise_lines.clone();
                    joined.push(line);
                    if !crate::system::context_any(&joined).ok()?.is_inconsistent() {
                        any_system_premises.push(i);
                        states.push(LineState::Premise);
                        return Some(());
                    }
                }
                match witness {
                    None => {
                        states.push(if root.is_some() {
                            LineState::Recovered
                        } else {
                            LineState::Proven
                        });
                        root = None;
                    }
                    Some(witness) => {
                        let counterexample = Counterexample::point(witness);
                        if let Some(root_at) = root {
                            let mut used = any_system_premises.clone();
                            used.push(root_at);
                            deps[i] = Some(used);
                            states.push(LineState::Carried {
                                root: root_at,
                                counterexample,
                            });
                        } else {
                            deps[i] = Some(any_system_premises.clone());
                            states.push(LineState::Wrong { counterexample });
                            root = Some(i);
                        }
                    }
                }
                Some(())
            })();
            if handled.is_some() {
                continue;
            }
        }
        any_system_premises.clear();
        match cached_step(&mut cache, lines[last], line) {
            Step::Right => {
                states.push(if root.is_some() { LineState::Recovered } else { LineState::Proven });
                last_proven = Some(i);
                root = None;
            }
            Step::Wrong { counterexample } => {
                if let Some(root) = root {
                    deps[i] = Some(vec![last, root]);
                    states.push(LineState::Carried { root, counterexample });
                } else {
                    deps[i] = Some(vec![last]);
                    states.push(LineState::Wrong { counterexample });
                    root = Some(i);
                }
            }
            Step::Unsupported(e) => {
                states.push(LineState::Unsupported(e));
                // A partial solution set is grey but does not break the
                // chain: later lines are still judged against the last
                // proven line. It is not an error, so a later false line
                // is never blamed on it.
                if e != StepError::IncompleteSolutions {
                    last_proven = None;
                    root = None;
                    broken = true;
                }
            }
        }
    }
    debug_assert_eq!(states.len(), deps.len(), "one dependency set per line");
    (Derivation { lines: states }, deps)
}

/// Puts the written unknown back into a counterexample that was proved
/// with the checker's `x`. Other states carry no algebra variable.
fn rename_evidence(state: &mut LineState, to: char) {
    match state {
        LineState::Wrong { counterexample }
        | LineState::Carried {
            counterexample, ..
        } => counterexample.rename_unknown(to),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::{DerivativeDomain, Rational};

    fn wrong(x: i128) -> LineState {
        LineState::Wrong { counterexample: Counterexample::x(Rational::from_int(x)) }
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
    fn a_constant_radical_claim_is_judged_on_its_own() {
        assert!(matches!(
            check(&["sqrt(2) = 1.414"]).lines[0],
            LineState::Wrong { .. }
        ));
        assert_eq!(check(&["sqrt(2) < 3/2"]).lines, vec![LineState::Proven]);
        // It neither supplies nor breaks algebra context around it.
        assert_eq!(
            check(&["x=1", "sqrt(2) < 3/2", "2x=2"]).lines,
            vec![LineState::Premise, LineState::Proven, LineState::Proven]
        );
    }

    #[test]
    fn a_correction_is_judged_against_the_last_proven_line() {
        // A correction is judged against the last proven line.
        assert_eq!(
            check(&["2x+6=14", "2x=14", "2x=8", "x=4"]).lines,
            vec![LineState::Premise, wrong(7), LineState::Recovered, LineState::Proven]
        );
    }

    #[test]
    fn multi_step_partial_fractions_track_and_catch_wrong_steps() {
        let deriv = check(&[
            "1/(x^2 - 1) = A/(x - 1) + B/(x + 1)",
            "1 = A(x + 1) + B(x - 1)",
            "1 = (A + B)x + (A - B)",
            "A + B = 0",
            "A - B = 1",
            "A = 1/2",
            "B = -1/2",
            "1/(x^2 - 1) = 1/(2(x - 1)) - 1/(2(x + 1))",
        ]);
        assert_eq!(
            deriv.lines,
            vec![
                LineState::Premise,
                LineState::Proven,
                LineState::Proven,
                LineState::Proven,
                LineState::Proven,
                LineState::Proven,
                LineState::Proven,
                LineState::Proven,
            ]
        );

        let with_mistake = check(&[
            "1/(x^2 - 1) = A/(x - 1) + B/(x + 1)",
            "1 = A(x + 1) - B(x - 1)",
            "1 = A(x + 1) + B(x - 1)",
            "A = -1/2",
            "A = 1/2",
            "1/(x^2 - 1) = 1/(2(x - 1)) + 1/(2(x + 1))",
        ]);
        assert_eq!(with_mistake.lines[0], LineState::Premise);
        assert!(matches!(with_mistake.lines[1], LineState::Wrong { .. }));
        assert_eq!(with_mistake.lines[2], LineState::Recovered);
        assert!(matches!(with_mistake.lines[3], LineState::Wrong { .. }));
        assert_eq!(with_mistake.lines[4], LineState::Recovered);
        assert!(matches!(with_mistake.lines[5], LineState::Wrong { .. }));

        // General-letter linear system without setup line.
        let sys = check(&["A + B = 0", "A - B = 1", "A = 1/2", "B = -1/2"]);
        assert_eq!(
            sys.lines,
            vec![LineState::Premise, LineState::Premise, LineState::Proven, LineState::Proven]
        );
    }

    #[test]
    fn multi_step_polynomial_long_division_checks_steps_and_unicode_neq() {
        let chain = check(&[
            "(x^3 - 1)/(x - 1)",
            "x^2 + (x^2 - 1)/(x - 1)",
            "x^2 + x + (x - 1)/(x - 1)",
        ]);
        assert_eq!(chain.lines, vec![LineState::Premise, LineState::Proven, LineState::Proven]);

        // Unicode `≠` in exclusion list works identically to ASCII `!=`.
        let claim = check(&["quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0 for x ≠ 1"]);
        assert_eq!(claim.lines, vec![LineState::Proven]);

        // Proved correction for a wrong polynomial division claim.
        let fixed = crate::math::division_proved_correction(
            "quotient of x^3 - 1 by x - 1 is x^2 + 3x + 1 remainder 0 for x != 1",
        );
        assert_eq!(
            fixed.as_deref(),
            Some("quotient of x^3 - 1 by x - 1 is x^2 + x + 1 remainder 0 for x != 1")
        );
    }

    #[test]
    fn continued_wrong_work_is_carried() {
        assert_eq!(
            check(&["2x+6=14", "2x=14", "2x=15", "x=4"]).lines,
            vec![
                LineState::Premise,
                wrong(7),
                LineState::Carried {
                    root: 1,
                    counterexample: Counterexample::x(Rational::new(15, 2).unwrap()),
                },
                LineState::Recovered,
            ]
        );
    }

    #[test]
    fn nth_term_claims_use_the_stated_sequence_lines_as_dependencies() {
        // A listed start is premise context; the claim is proven against it.
        let (states, _deps) = check_with_deps(&["2, 5, 8, 11", "a_n = 3n - 1"]);
        assert_eq!(states.lines[0], LineState::Premise);
        assert_eq!(
            states.lines[1],
            LineState::Series {
                result: SeriesResult::NthTerm { name: 'a' }
            }
        );
        // A wrong claim depends on the listed start it contradicts.
        let (states, deps) = check_with_deps(&["2, 5, 8, 11", "a_n = 3n"]);
        assert!(matches!(states.lines[1], LineState::Wrong { .. }));
        assert_eq!(deps[1], Some(vec![0]));
        // A stated first term and difference scope the claim wherever they
        // stand in the box, and a wrong claim names both lines.
        let (states, deps) = check_with_deps(&["a_n = 3n", "d = 3", "a_1 = 2"]);
        assert!(matches!(states.lines[0], LineState::Wrong { .. }));
        assert_eq!(deps[0], Some(vec![1, 2]));
        assert_eq!(states.lines[1], LineState::Premise);
        assert_eq!(states.lines[2], LineState::Premise);
    }

    #[test]
    fn dependencies_name_the_actual_reference_of_each_wrong_verdict() {
        // Algebra: the last proven line, never an intervening declaration.
        let (states, deps) = check_with_deps(&["2x+6=14", "data = [1, 2, 3]", "x=5"]);
        assert!(matches!(states.lines[2], LineState::Wrong { .. }));
        assert_eq!(deps[2], Some(vec![0]));
        // Carried work depends on the last proven line and on its root.
        let (_, deps) = check_with_deps(&["2x+6=14", "2x=8", "x=5", "x=6"]);
        assert_eq!(deps[2], Some(vec![1]));
        assert_eq!(deps[3], Some(vec![1, 2]));
        // A scoped stats claim uses its declaration, before or after it;
        // an inline claim uses nothing but its own line.
        let (_, deps) = check_with_deps(&["median = 4", "data = [2, 3, 3, 7, 10]"]);
        assert_eq!(deps[0], Some(vec![1]));
        let (_, deps) = check_with_deps(&["data = [2, 3, 3, 7, 10]", "median = 4"]);
        assert_eq!(deps[1], Some(vec![0]));
        let (states, deps) = check_with_deps(&["mean of [1, 2, 3] = 3"]);
        assert!(matches!(states.lines[0], LineState::Wrong { .. }));
        assert_eq!(deps[0], Some(Vec::<usize>::new()));
        // A scoped discrete claim uses the definitions it referenced, in
        // either order; a purely literal claim uses none.
        let (_, deps) = check_with_deps(&["{1}' = {1,3}", "U = {1,2,3}"]);
        assert_eq!(deps[0], Some(vec![1]));
        let (_, deps) = check_with_deps(&["U = {1,2,3}", "{1}' = {1,3}"]);
        assert_eq!(deps[1], Some(vec![0]));
        let (states, deps) = check_with_deps(&["{1,2} ∪ {3} = {1,2}"]);
        assert!(matches!(states.lines[0], LineState::Wrong { .. }));
        assert_eq!(deps[0], Some(Vec::<usize>::new()));
        // A bounded trig solution is judged against its equation line.
        let (states, deps) =
            check_with_deps(&["sin(x) = 1/2 for 0 <= x <= 2pi", "x = pi/2"]);
        assert!(matches!(states.lines[1], LineState::Wrong { .. }));
        assert_eq!(deps[1], Some(vec![0]));
        // A partial trig solution set is grey and records no dependency.
        let (states, deps) =
            check_with_deps(&["sin(x) = 1/2 for 0 <= x <= 2pi", "x = pi/6"]);
        assert_eq!(
            states.lines[1],
            LineState::Unsupported(StepError::IncompleteSolutions)
        );
        assert_eq!(deps[1], None);
        // A self-contained limit depends on no other line.
        let (_, deps) = check_with_deps(&["2x+6=14", "lim_{x->1} (x+1) = 3"]);
        assert_eq!(deps[1], Some(Vec::<usize>::new()));
        // Non-red lines record no dependency set.
        let (_, deps) = check_with_deps(&["2x+6=14", "2x=8", "x=4"]);
        assert_eq!(deps, vec![None, None, None]);
    }

    #[test]
    fn a_consecutive_line_system_judges_against_the_whole_system() {
        // The usual student shape: each equation on its own line, then the
        // solution. Both equations are premises; the solution follows.
        assert_eq!(
            check(&["x + y = 5", "x - y = 1", "x = 3"]).lines,
            vec![LineState::Premise, LineState::Premise, LineState::Proven]
        );
        assert_eq!(
            check(&["x + y = 5", "x - y = 1", "x = 3", "y = 2"]).lines,
            vec![
                LineState::Premise,
                LineState::Premise,
                LineState::Proven,
                LineState::Proven
            ]
        );
        assert_eq!(
            check(&["x + y = 5", "x - y = 1", "x = 3 and y = 2"]).lines,
            vec![LineState::Premise, LineState::Premise, LineState::Proven]
        );
        // An elimination step follows from the system as a whole, even
        // though it says less than the system does.
        assert_eq!(
            check(&["x + y = 5", "x - y = 1", "2x = 6"]).lines,
            vec![LineState::Premise, LineState::Premise, LineState::Proven]
        );
        // A wrong solution is red at the system's exact point.
        let lines = check(&["x + y = 5", "x - y = 1", "x = 4"]).lines;
        assert_eq!(lines[0], LineState::Premise);
        assert_eq!(lines[1], LineState::Premise);
        let LineState::Wrong { counterexample } = &lines[2] else {
            panic!("a wrong system solution must be red: {lines:?}");
        };
        assert_eq!(
            counterexample.values(),
            vec![
                ('x', Rational::from_int(3)),
                ('y', Rational::from_int(2)),
            ]
        );
        let lines = check(&["x + y = 5", "x - y = 1", "2x = 7"]).lines;
        assert!(matches!(lines[2], LineState::Wrong { .. }), "{lines:?}");
        // A wrong step does not end the system: a line that follows again
        // recovers, and a line that still fails is carried by the root.
        let lines = check(&["x + y = 5", "x - y = 1", "x = 4", "x = 3"]).lines;
        assert_eq!(lines[3], LineState::Recovered);
        let lines = check(&["x + y = 5", "x - y = 1", "x = 4", "y = 9"]).lines;
        assert!(matches!(lines[3], LineState::Carried { root: 2, .. }), "{lines:?}");
        // Three variables: three premise lines, then the solution.
        assert_eq!(
            check(&["x + y + z = 6", "x - y + z = 4", "y + z = 3", "x = 3 and y = 1 and z = 2"])
                .lines,
            vec![
                LineState::Premise,
                LineState::Premise,
                LineState::Premise,
                LineState::Proven
            ]
        );
    }

    #[test]
    fn a_system_wrong_line_depends_on_every_premise_line() {
        let (states, deps) = check_with_deps(&["x + y = 5", "x - y = 1", "x = 4"]);
        assert!(matches!(states.lines[2], LineState::Wrong { .. }));
        assert_eq!(deps[2], Some(vec![0, 1]));
        let (_, deps) = check_with_deps(&["x + y = 5", "x - y = 1", "x = 4", "y = 9"]);
        assert_eq!(deps[3], Some(vec![0, 1, 2]));
        // Green lines record no dependency set, premises included.
        let (_, deps) = check_with_deps(&["x + y = 5", "x - y = 1", "x = 3"]);
        assert_eq!(deps, vec![None, None, None]);
    }

    #[test]
    fn system_shapes_keep_their_exact_old_meanings_elsewhere() {
        // A dependent second line is an equivalent rewrite, proven exactly
        // as before, and one equation alone leaves the next value grey:
        // x is not determined yet.
        assert_eq!(
            check(&["x + y = 5", "2x + 2y = 10", "x = 3"]).lines,
            vec![LineState::Premise, LineState::Proven, LineState::Premise]
        );
        // A contradicting second line is not taken as a premise: like a
        // wrong rewrite it is red at an exact point of the first line, so
        // an inconsistent system written line by line keeps its pairwise
        // meaning, and claiming a point after it stays red.
        let lines = check(&["x + y = 3", "x + y = 4", "x = 2 and y = 2"]).lines;
        assert_eq!(lines[0], LineState::Premise);
        let LineState::Wrong { counterexample } = &lines[1] else {
            panic!("a contradicting equation must be red: {lines:?}");
        };
        assert_eq!(
            counterexample.values(),
            vec![
                ('x', Rational::from_int(3)),
                ('y', Rational::ZERO),
            ]
        );
        assert!(matches!(lines[2], LineState::Carried { root: 1, .. }), "{lines:?}");
        // An inconsistent one-line premise keeps the empty-set meaning for
        // what follows: a claimed point is red at that point, and an
        // inconsistent line follows from it.
        let lines = check(&["x + y = 3 and x + y = 4", "x = 2 and y = 2"]).lines;
        let LineState::Wrong { counterexample } = &lines[1] else {
            panic!("a point claimed for an inconsistent system must be red: {lines:?}");
        };
        assert_eq!(
            counterexample.values(),
            vec![
                ('x', Rational::from_int(2)),
                ('y', Rational::from_int(2)),
            ]
        );
        assert_eq!(
            check(&["x + y = 3 and x + y = 4", "x + y = 3 and x + y = 4"]).lines,
            vec![LineState::Premise, LineState::Proven]
        );
        // One-variable runs are untouched: a weakening step is still red
        // with its exact missing witness, never entailed green.
        let lines = check(&["x = 2", "x^2 = 4"]).lines;
        assert_eq!(lines[0], LineState::Premise);
        assert_eq!(lines[1], wrong(-2));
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
            vec![LineState::Premise, wrong(7), LineState::Recovered, wrong(9)]
        );
    }

    #[test]
    fn unsupported_lines_break_the_chain_without_green() {
        let states = check(&["2x+6=14", "2x=14", "2x+=8", "x=4"]).lines;
        assert_eq!(states[0], LineState::Premise);
        assert_eq!(states[1], wrong(7));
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
        // A rounded decimal is not the root, so the mark names that exact
        // false value instead of the missing root.
        let lines = check(&["x^2=2", "x=1.414"]).lines;
        assert_eq!(lines[0], LineState::Premise);
        let LineState::Wrong { counterexample } = &lines[1] else {
            panic!("a rounded root must be red: {lines:?}");
        };
        let Some(crate::math::AlgebraicEvidence::Point { at, missing: false }) =
            counterexample.algebraic()
        else {
            panic!("the false exact value must be named: {lines:?}");
        };
        assert_eq!(at.text(), "707/500");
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
        // Radical and bounded L'Hopital limits take the same derivation
        // path, with the same wrong-claim evidence and no chain context.
        assert_eq!(
            check(&["lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2"]).lines,
            vec![LineState::Limit {
                value: LimitValue::Finite(Rational::new(1, 2).unwrap()),
                continuity: Continuity::NotContinuousAt(Rational::from_int(1)),
            }]
        );
        assert_eq!(
            check(&["lim_{x->0} (e^x-1-x)/x^2 = 1/2"]).lines,
            vec![LineState::Limit {
                value: LimitValue::Finite(Rational::new(1, 2).unwrap()),
                continuity: Continuity::NotContinuousAt(Rational::ZERO),
            }]
        );
        assert!(matches!(
            check(&["lim_{x->0} (e^x-1-x)/x^2 = 1"]).lines.as_slice(),
            [LineState::Wrong { .. }]
        ));
        assert!(matches!(
            check(&["lim_{x->1} sqrt(x^2+1) = 1"]).lines.as_slice(),
            [LineState::Unsupported(_)]
        ));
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
        // A yellow domain-only identity is self-contained exactly like a
        // green one: it neither supplies nor breaks the algebra chain.
        let yellow = check(&["2x+6=14", "tan(x)cos(x) = sin(x)", "2x=8"]).lines;
        assert!(matches!(yellow[1], LineState::TrigDomainOnly { .. }));
        assert_eq!(yellow[0], LineState::Premise);
        assert_eq!(yellow[2], LineState::Proven);
        // On its own it supplies no context to the line after it.
        let first = check(&["tan(x)cos(x) = sin(x)", "2x=8"]).lines;
        assert!(matches!(first[0], LineState::TrigDomainOnly { .. }));
        assert_eq!(first[1], LineState::Unsupported(StepError::NoContext));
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
    fn a_partial_solution_set_is_grey_and_completion_recovers() {
        // One true root writes nothing false: grey, not red. Completing
        // the set on the next line follows from the proven premise.
        assert_eq!(
            check(&["x^2=9", "x=3", "(x-3)(x+3)=0"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::IncompleteSolutions),
                LineState::Proven,
            ]
        );
        // Continued partial work stays grey against the last proven line.
        // A partial line is not an error, so a later false value is red on
        // its own, never blamed on it; the complete set then recovers.
        assert_eq!(
            check(&["x^2-5x+6=0", "x=2", "x=3", "x=9", "x=2 or x=3"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::IncompleteSolutions),
                LineState::Unsupported(StepError::IncompleteSolutions),
                wrong(9),
                LineState::Recovered,
            ]
        );
        // The same holds inside a bounded trigonometric exercise.
        use crate::math::{AngleUnit, TrigEvidence};
        let lines = check(&[
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "x = pi/6",
            "x = pi/2",
            "x = pi/6 or x = 5pi/6",
        ])
        .lines;
        assert_eq!(lines[0], LineState::Premise);
        assert_eq!(
            lines[1],
            LineState::Unsupported(StepError::IncompleteSolutions)
        );
        let LineState::Wrong { counterexample } = &lines[2] else {
            panic!("a false angle after a partial set must be red on its own: {lines:?}");
        };
        let Some(TrigEvidence::Solutions { missing: None, extra: Some(at) }) =
            counterexample.trig_evidence()
        else {
            panic!("the false angle must be named: {lines:?}");
        };
        assert_eq!(at.turns(), Rational::new(1, 2).unwrap());
        assert_eq!(at.unit(), AngleUnit::Radians);
        assert_eq!(lines[3], LineState::Recovered);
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

    #[test]
    fn the_cache_rechecks_only_steps_touching_an_edit() {
        let mut owned: Vec<String> = vec!["x+1=5".to_string()];
        for i in 1..60 {
            owned.push(format!("x+{i}={}", i + 4));
        }
        let refs: Vec<&str> = owned.iter().map(String::as_str).collect();
        let mut cache = CheckCache::new();
        let first = check_with_cache(&refs, &mut cache);
        assert_eq!(first, check(&refs));
        let misses = cache.misses();
        assert!(misses > 0);
        // An unchanged page is served entirely from the cache.
        assert_eq!(check_with_cache(&refs, &mut cache), first);
        assert_eq!(cache.misses(), misses);
        assert!(cache.hits() > 0);
        // Editing one line rechecks only the steps touching it: the step
        // into the edit, the step past it, and the step after recovery.
        owned[30] = "x+30=999".to_string();
        let edited: Vec<&str> = owned.iter().map(String::as_str).collect();
        assert_eq!(check_with_cache(&edited, &mut cache), check(&edited));
        assert!(
            cache.misses() - misses <= 3,
            "one edit caused {} checker calls",
            cache.misses() - misses
        );
    }

    #[test]
    fn lines_past_the_input_budget_are_grey() {
        let long = format!("x{}=1", "+1".repeat(5000));
        assert!(long.len() > MAX_LINE_BYTES);
        assert_eq!(
            check(&[long.as_str()]).lines,
            vec![LineState::Unsupported(StepError::Overflow)]
        );
        assert_eq!(
            check(&["2x+6=14", long.as_str(), "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::Overflow),
                LineState::Unsupported(StepError::NoContext),
            ]
        );
    }

    #[test]
    fn long_lines_within_the_budget_keep_their_verdicts() {
        // Lines past the old 2048-byte budget keep their verdicts while
        // they stay shallow enough for the parser caps. The deep flat-sum
        // forms (the review's 2421-byte limit line and 3008-byte algebra
        // line) are refused grey by those caps, exactly as on a checker
        // without the byte budget.
        let limit = format!("lim_{{x->1}} (x{}+1200) = 1201", " ".repeat(2100));
        assert!(limit.len() > 2048 && limit.len() <= MAX_LINE_BYTES);
        assert_eq!(
            check(&[limit.as_str()]).lines,
            vec![LineState::Limit {
                value: LimitValue::Finite(Rational::from_int(1201)),
                continuity: Continuity::ContinuousAt(Rational::from_int(1)),
            }]
        );
        let algebra = format!("x{}+1500=x+1500", " ".repeat(2100));
        assert!(algebra.len() > 2048 && algebra.len() <= MAX_LINE_BYTES);
        let states = check(&["2x+6=14", algebra.as_str(), "x+1500=x+1500"]).lines;
        assert_eq!(states[0], LineState::Premise);
        assert!(matches!(states[1], LineState::Wrong { .. }), "{states:?}");
        assert!(
            matches!(states[2], LineState::Carried { root: 1, .. }),
            "the long line must not kill its chain: {states:?}"
        );
        // The deep forms past the parser's structural caps stay grey.
        let deep_limit = format!("lim_{{x->1}} (x{}) = 1201", "+1".repeat(1200));
        assert!(deep_limit.len() > 2048 && deep_limit.len() <= MAX_LINE_BYTES);
        assert_eq!(
            check(&[deep_limit.as_str()]).lines,
            vec![LineState::Unsupported(StepError::UnsupportedLimit)]
        );
        let deep_algebra = format!("x{}=x+1500", "+1".repeat(1500));
        assert_eq!(deep_algebra.len(), 3008);
        assert_eq!(
            check(&["2x+6=14", deep_algebra.as_str(), "x+1500=x+1500"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::Parse(crate::math::ParseError::TooDeep)),
                LineState::Unsupported(StepError::NoContext),
            ]
        );
    }

    #[test]
    fn an_over_budget_declaration_keeps_the_algebra_chain() {
        // A declaration past the byte budget is grey where written, but
        // like any declaration it is context, not a step: the algebra
        // chain survives it and this box's statistics still read it.
        let declaration = format!("data = [2,{}2]", " ".repeat(9000));
        assert!(declaration.len() > MAX_LINE_BYTES);
        assert_eq!(
            check(&["2x+6=14", declaration.as_str(), "mean = 2", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::Overflow),
                LineState::Stats,
                LineState::Proven,
            ]
        );
        // First in the box it is still context: the next algebra line is
        // the premise, wherever it sits.
        assert_eq!(
            check(&[declaration.as_str(), "2x+6=14", "2x=8"]).lines,
            vec![
                LineState::Unsupported(StepError::Overflow),
                LineState::Premise,
                LineState::Proven,
            ]
        );
    }

    #[test]
    fn over_budget_discrete_context_keeps_the_algebra_chain() {
        // A valid finite-set definition and a scoped set claim past the
        // byte budget are grey where written but stay transparent, in
        // both paths, exactly as within budget.
        let pad = " ".repeat(9000);
        let definition = format!("U = {{1,{pad}2,3}}");
        assert!(definition.len() > MAX_LINE_BYTES);
        assert_eq!(
            check(&["2x+6=14", definition.as_str(), "{1}' = {2,3}", "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Unsupported(StepError::Overflow),
                LineState::Discrete,
                LineState::Proven,
            ]
        );
        let claim = format!("{{1}}'{pad}= {{2,3}}");
        assert!(claim.len() > MAX_LINE_BYTES);
        assert_eq!(
            check(&["U = {1,2,3}", "2x+6=14", claim.as_str(), "2x=8"]).lines,
            vec![
                LineState::Premise,
                LineState::Premise,
                LineState::Unsupported(StepError::Overflow),
                LineState::Proven,
            ]
        );
    }

    #[test]
    fn an_over_budget_set_claim_still_takes_the_premise_place() {
        // A set claim before any algebra leaves that algebra without a
        // premise. Past the budget it is grey, and the algebra after it
        // must be judged exactly as after its within-budget twin.
        let pad = " ".repeat(9000);
        let long = format!("{{1}}'{pad}= {{2,3}}");
        assert!(long.len() > MAX_LINE_BYTES);
        for (over, within) in [
            (
                vec![long.as_str(), "2x+6=14", "2x=8"],
                vec!["{1}' = {2,3}", "2x+6=14", "2x=8"],
            ),
            (
                vec!["U = {1,2,3}", long.as_str(), "2x+6=14", "2x=8"],
                vec!["U = {1,2,3}", "{1}' = {2,3}", "2x+6=14", "2x=8"],
            ),
        ] {
            let over = check(&over).lines;
            let within = check(&within).lines;
            let at = over
                .iter()
                .position(|state| *state == LineState::Unsupported(StepError::Overflow))
                .expect("the long claim is grey");
            assert_eq!(over[..at], within[..at]);
            assert_eq!(over[at + 1..], within[at + 1..], "{over:?} vs {within:?}");
        }
    }

    #[test]
    fn surrounding_spaces_do_not_count_toward_the_budget() {
        // Only checker work counts: a short line padded with spaces is
        // judged exactly as the bare line, in derivations and in steps.
        let padded = format!("2x+6=14{}", " ".repeat(9000));
        assert!(padded.len() > MAX_LINE_BYTES);
        assert_eq!(
            check(&[padded.as_str(), "2x=8"]).lines,
            check(&["2x+6=14", "2x=8"]).lines
        );
        assert_eq!(check_step(&padded, "2x=8"), Step::Right);
    }

    #[test]
    fn cached_and_fresh_derivations_agree_on_stats() {
        let lines = ["data = [2, 3, 3, 7, 10]", "mean = 5", "median = 3"];
        let mut cache = CheckCache::new();
        assert_eq!(check_with_cache(&lines, &mut cache), check(&lines));
        assert_eq!(check_with_cache(&lines, &mut cache), check(&lines));
    }
}
