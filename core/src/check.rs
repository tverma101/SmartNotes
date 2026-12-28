//! Tracks a written derivation line by line: which line first went wrong,
//! which later lines are carried by that mistake, and where work recovers.
//!
//! The first supported algebra line is context, never automatically correct
//! work. A self-contained limit or derivative claim is checked on its own
//! instead. Nothing here draws or writes a hint.

use crate::math::{
    application_claim, check_step, derivative_claim, discrete_claim, glued_factorial_claim, improper_claim,
    integral_claim, is_application_claim, is_bounded_trig_equation, is_bounded_trig_solution,
    is_derivative, is_discrete_claim, is_discrete_set_claim, is_division_claim, division_claim,
    is_constant_claim, is_improper_claim, is_integral_claim, is_method_claim, is_multivar_claim,
    is_worded_integral_claim, worded_integral_claim,
    is_radical_claim, plain_arithmetic_claim, plain_polynomial_claim,
    is_vector_claim, is_matrix_claim, coord_claim, is_coord_value_claim, complex_claim,
    conic_property, is_circle_equation, is_conic_equation, is_conic_property,
    is_complex_claim, is_mat172_claim, mat172_claim, method_claim, multivar_claim, vector_claim, matrix_claim, DivisionCheck,
    MethodCheck,
    is_limit, is_one_sided_unit_line, is_percent_claim, is_series_claim, is_stats_claim,
    same_trig_equation, is_taylor_claim, is_trig_claim, is_unit_claim, percent_claim,
    is_sequence_claim, limit_claim, series_claim, DiscreteScope, GivenScope, ProbabilityScope,
    QuantityLine, QuantityScope, SequenceScope, SequenceVerdict, StatsScope,
    FunctionScope, FunctionVerdict, NameUses, SignChartScope, TriangleScope,
    taylor_claim, trig_claim, unit_claim, ApplicationCheck, Continuity, Counterexample,
    DerivativeCheck, DerivativeDomain, DiscreteCheck, ImproperCheck, ImproperVerdict,
    IntegralCheck, IntegralEvidence, LimitValue, SeriesCheck, SeriesResult, StatsCheck, Step,
    StepError, TrigCheck, TrigEvidence, TrigProof, UnitCheck, MAX_LINE_BYTES,
    carried_value, chain_claim, chain_continues_after, chain_elements, continuation_claim, du_step, fills_in, repeats_sum,
    is_arithmetic_value, is_bare_chain_question, is_chain_claim, is_chain_continuation, is_side_note, same_letters, value_of,
    ChainContext,
    ChainValue, ChainVerdict,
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
    /// A self-contained trig identity or derivative proven equal wherever
    /// both written sides are defined, whose written domains differ at the exact angle
    /// (or pair) in the evidence: yellow, never a guess and never red.
    /// Like the other identity claims it neither supplies nor breaks
    /// derivation context.
    TrigDomainOnly { evidence: Box<crate::math::TrigEvidence> },
    /// An implicit differentiation step proven equal wherever both sides
    /// are defined, whose domains differ at the exact point in the
    /// evidence: yellow, never a guess and never red.
    ImplicitDomainOnly {
        evidence: Box<crate::math::ImplicitEvidence>,
    },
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
    step_order: crate::lru::Lru<u64>,
    claims: HashMap<u64, (String, LineState)>,
    claim_order: crate::lru::Lru<u64>,
    flags: HashMap<String, u32>,
    flag_order: crate::lru::Lru<String>,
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
        (DISCRETE_CLAIM, is_discrete_claim(line) || glued_factorial_claim(line).is_some()),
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
    if let Some(flags) = cache.flags.get(line).copied() {
        cache.flag_order.touch(line);
        return flags;
    }
    let flags = line_flags(line);
    while cache.flags.len() >= MAX_CACHED_FLAGS {
        let Some(old) = cache.flag_order.pop_oldest() else { break };
        cache.flags.remove(&old);
    }
    cache.flags.insert(line.to_string(), flags);
    cache.flag_order.touch(line);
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
        cache.step_order.touch(&key);
        return step;
    }
    cache.misses += 1;
    let step = check_step(previous, current);
    if !cache.steps.contains_key(&key) {
        while cache.steps.len() >= MAX_CACHED_STEPS {
            let Some(old) = cache.step_order.pop_oldest() else { break };
            cache.steps.remove(&old);
        }
    }
    cache.steps.insert(key, (previous.to_string(), current.to_string(), step.clone()));
    cache.step_order.touch(&key);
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
        cache.claim_order.touch(&key);
        return state;
    }
    cache.misses += 1;
    let state = make(line);
    if !cache.claims.contains_key(&key) {
        while cache.claims.len() >= MAX_CACHED_CLAIMS {
            let Some(old) = cache.claim_order.pop_oldest() else { break };
            cache.claims.remove(&old);
        }
    }
    cache.claims.insert(key, (line.to_string(), state.clone()));
    cache.claim_order.touch(&key);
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

/// Whether a box gives a triangle: a given line that names three of its
/// sides and angles. Such a box belongs to the triangle lane, which the
/// checker runs ahead of quantities, so the typed path skips quantities.
pub(crate) fn gives_triangle(lines: &[&str]) -> bool {
    let triangles = TriangleScope::new(lines);
    (0..lines.len()).any(|at| {
        triangles.is_given_line(at) && {
            let text = lines[at].trim();
            let text = text.strip_prefix("given").unwrap_or(text);
            let named: std::collections::HashSet<&str> = text
                .split([',', ';'])
                .filter_map(|part| part.split_once('=').map(|(name, _)| name.trim()))
                .filter(|name| matches!(*name, "a" | "b" | "c" | "A" | "B" | "C"))
                .collect();
            named.len() >= 3
        }
    })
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
    // The `f` of `f(1) = 2` is a function's name, not the unknown.
    let values = crate::math::unknown_values(lines);
    let rest: Vec<&str> = lines.iter().zip(&values).filter(|(_, value)| !**value).map(|(line, _)| *line).collect();
    let Some(unknown) = crate::math::one_unknown(&rest) else {
        return check_named_with_deps(lines, cache, quantities, freeform);
    };
    let quantities = quantities.unwrap_or_else(|| quantity_scope(lines));
    // `theta = pi/6` under a trig equation is that equation's answer and is
    // rewritten with it; on a page with no trig equation it is a polar line.
    let trig_page = lines
        .iter()
        .any(|line| ["sin", "cos", "tan", "sec", "csc", "cot"].iter().any(|name| line.contains(name)));
    let written: Vec<String> = lines
        .iter()
        .enumerate()
        .map(|(at, line)| {
            // A one-sided unit line is not an algebra equation, and nor is a
            // value of a function. A quantity
            // or trig line is judged by its own lane, and so is a polar line
            // in `theta`. Keep them written so the lane sees the student's
            // name instead of a rewritten `x`.
            if values[at] || is_one_sided_unit_line(line) || quantities.owns(at) || (!trig_page && crate::math::is_polar_relation_line(line)) {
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

/// Reads lines that ask where a function has a value and lines with `≈`
/// as the exact lines they stand for, then checks those.
fn check_named_with_deps(
    lines: &[&str],
    cache: Option<&mut CheckCache>,
    quantities: Option<QuantityScope>,
    freeform: bool,
) -> (Derivation, Vec<Option<Vec<usize>>>) {
    let asked = crate::asked::read(lines);
    let lines: &[&str] = &crate::asked::over(lines, &asked);
    // Asking starts work of its own, whatever was solved above it.
    let opens: Vec<bool> = asked.iter().map(|line| line.as_deref().is_some_and(|line| !line.contains('\''))).collect();
    let rounded = crate::rounding::read(lines);
    if rounded.iter().all(Option::is_none) {
        return check_exact_with_deps(lines, &opens, cache, quantities, freeform);
    }
    let written: Vec<&str> = lines.iter().zip(&rounded).map(|(line, r)| r.as_deref().unwrap_or(line)).collect();
    let (mut found, deps) = check_exact_with_deps(&written, &opens, cache, quantities, freeform);
    for ((state, _), line) in found.lines.iter_mut().zip(&rounded).zip(lines).filter(|((_, r), _)| r.is_some()) {
        crate::rounding::settle(state, line);
    }
    (found, deps)
}

/// Whether a line written after a finished claim starts work of its own: an
/// equation in a variable that is not already solved. `x = 1` and `3/2 = 1.5`
/// start nothing, as the lines after them do not follow from them.
fn opens_work(line: &str) -> bool {
    let letters = |side: &str| {
        let mut side = side.to_lowercase();
        for word in ["sqrt", "log", "ln", "pi"] {
            side = side.replace(word, " ");
        }
        side.chars().filter(|c| c.is_alphabetic() && !matches!(c, 'e' | 'π' | '√')).count()
    };
    let solved = |part: &str| {
        let Some((left, right)) = part.split_once('=') else { return true };
        let alone = |side: &str| side.trim().trim_start_matches(['±', '-']).chars().count() == 1;
        match (letters(left), letters(right)) {
            (0, 0) => true,
            (1, 0) => alone(left),
            (0, 1) => alone(right),
            _ => false,
        }
    };
    line.contains('=') && !line.split(" or ").flat_map(|part| part.split([',', ';'])).all(solved)
}

/// Whether a line such as `14 = 14` repeats the value of the true sum above
/// it, or what an equation comes to at the answer just proven.
fn ends_a_check(above: &[&str], last_proven: Option<usize>, line: &str) -> bool {
    let Some((value, again)) = line.split_once('=') else { return false };
    if value.trim() != again.trim() || !crate::math::parse(value).is_ok_and(|e| !e.names_x()) {
        return false;
    }
    let holds = |claim: &str| {
        matches!(plain_arithmetic_claim(claim), Some(Step::Right))
            || (is_constant_claim(claim) || is_radical_claim(claim)) && check_step(claim, claim) == Step::Right
    };
    let comes_to = |sum: &str| sum.split_once('=').is_some_and(|(side, _)| holds(sum) && holds(&format!("{side} = {value}")));
    let at_answer = || {
        let last = last_proven?;
        let answers = above[last].split(" or ").filter_map(|answer| answer.trim().strip_prefix("x")?.trim().strip_prefix('='));
        let mut found = answers.flat_map(|answer| above[..last].iter().map(move |line| crate::math::substitute_var(line, 'x', &format!("({answer})"))));
        Some(found.any(|sum| comes_to(&sum)))
    };
    above.last().is_some_and(|sum| comes_to(sum)) || at_answer().unwrap_or(false)
}

fn check_exact_with_deps(
    lines: &[&str],
    opens: &[bool],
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
    // Sequence values given above are grey like context, but the lines after
    // them are read as after any other claim.
    let mut claimed = false;
    // The last equation that squaring or the like gave extra roots.
    let mut squared: Option<usize> = None;
    // A bounded trig equation is the premise for its own solution set. The
    // exercise is self-contained, so it keeps its own root and leaves the
    // algebra context untouched.
    let mut bounded: Option<usize> = None;
    let mut bounded_root: Option<usize> = None;
    // Implicit differentiation and related rates. Each exercise keeps its own
    // last proven rate, its own known equations and its own wrong root, so
    // the algebra beside it and the next exercise are never mixed in. Steps
    // are judged fresh against that scope, never through the pair cache.
    let implicit_scope = crate::math::ImplicitScope::new(lines);
    // Subscripted iterates and sums, judged against the exact values the
    // page itself establishes.
    let subscript_scope = crate::math::SubscriptScope::new(lines);
    let mut implicit = ImplicitRun::default();
    // The functions once a name on the page is used again for another one.
    let mut next_scope: Option<FunctionScope> = None;
    let mut name_uses = NameUses::default();
    let function_lines = implicit_scope.function_view(lines);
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
    // Triangle numbers scope every triangle claim in this box or
    // question, exactly as in a typed box.
    let triangle_scope = TriangleScope::new(lines);
    // Sign charts and rational-function claims read this box's stated
    // inequality and given function, exactly as in a typed box.
    let sign_scope = SignChartScope::new(lines);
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
    // A calculus page (a derivative, limit, integral or implicit rate in the
    // box) names its own quantities, such as `A = x(24 - 2x)` and later
    // `A = 72`. Those are judged by the calculus lanes, so the scalar
    // quantity scope stays out of the box.
    let leibniz = |line: &str| {
        let line = line.trim_start();
        line.contains('=')
            && line.strip_prefix('d').and_then(|rest| rest.split_once("/d")).is_some_and(|(top, bottom)| {
                top.chars().count() == 1
                    && top.chars().all(char::is_alphabetic)
                    && bottom.chars().next().is_some_and(char::is_alphabetic)
            })
    };
    let calculus_page = lines.iter().enumerate().any(|(j, line)| {
        is_derivative(line)
            || leibniz(line)
            || is_limit(line)
            || is_integral_claim(line)
            || implicit_scope.owns(j)
            || crate::math::is_polar_relation_line(line)
            || is_conic_equation(line)
    });
    // A partial-fraction page is main's own derivation: the implicit, chain
    // and named-function lanes leave its lines alone.
    let partial_page = lines.iter().any(|line| {
        line.contains('/') && crate::math::parse_partial_context(line, None).is_some_and(|ctx| ctx.params().len() >= 2)
    });
    let quantities = if calculus_page { QuantityScope::default() } else { quantities };
    // One value carried by equals signs: the question line's value, the
    // last proven value, this run's own wrong root, and the last line
    // belonging to the run. Substitution definitions scope the run.
    let chain_ctx = ChainContext::new(lines);
    let mut chain_question: Option<usize> = None;
    // The last line of an open limit page that holds, and the index of
    // the page's first wrong step when there is one.
    let mut limit_page_prev: Option<usize> = None;
    let mut limit_root: Option<usize> = None;
    // The line a mean value page is solving, `f'(c) = (f(b) - f(a))/(b - a)`.
    let mut mean_value: Option<usize> = None;
    let mut chain_value: Option<ChainValue> = None;
    let mut chain_last: Option<ChainValue> = None;
    let mut chain_root: Option<usize> = None;
    let mut chain_tail = 0usize;
    // Bare function statements scope every claim that names them in this
    // box, exactly as a `given` does in a typed box.
    let function_scope = FunctionScope::new(&implicit_scope.function_view(lines));
    let values = crate::math::unknown_values(lines);
    for (i, line) in lines.iter().enumerate() {
        if opens[i] {
            (last_proven, root, broken, claimed, squared, mean_value) = (None, None, false, false, None, None);
            system_premises.clear();
        }
        if let Some(scope) = name_uses.go_on(next_scope.as_ref().unwrap_or(&function_scope), &function_lines, i, line) {
            next_scope = Some(scope.worked_out());
        }
        let function_scope = next_scope.as_ref().unwrap_or(&function_scope);
        // `= 12` below `A = 2*6` says that sum, whatever run they are under.
        let sum_above = i.checked_sub(1).and_then(|above| repeats_sum(lines[above], line));
        if let Some(right) = sum_above {
            let under_other = chain_question.take().is_some() | limit_page_prev.take().is_some();
            if !right && under_other {
                states.push(LineState::Unsupported(StepError::NoContext));
                continue;
            }
        }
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
            // A context line or a set claim neither supplies nor breaks the
            // algebra around it.
            if !context && !is_discrete_set_claim(line) {
                broken = true;
                last_proven = None;
                root = None;
                chain_question = None;
            }
            continue;
        }
        // `14 = 14` can end the check of an answer: it repeats the value just
        // worked out, and drops nothing.
        if ends_a_check(&lines[..i], last_proven, line) {
            states.push(LineState::Proven);
            arith_flags[i] = true;
            continue;
        }
        // Substitution context lines: `u = ...` is context, never marked,
        // and `du = ... dx` is judged against its definition. Neither
        // supplies nor breaks algebra context, exactly as a declaration.
        // An equation with a logarithm is this page's algebra when it has only
        // the one unknown, and so is the answer it solves to.
        let solving = crate::math::solves_alone(line) || last_proven.is_some_and(|last| !broken && crate::math::solves(lines[last], line));
        // Below notes on the side (`v' = cos(x)`, `sin(x)^2 = ...`), `= ...`
        // still answers the question they are for. Until that has an answer,
        // a line that does not visibly give one says nothing of the note's
        // value either.
        let noted = is_chain_continuation(line)
            && chain_question.is_some_and(|question| {
                let asks = value_of(lines[question]).is_some() || is_chain_claim(lines[question]);
                asks && (chain_tail + 1..i).all(|at| {
                    let judged = !matches!(states[at], LineState::Premise | LineState::Unsupported(_));
                    judged || chain_ctx.is_context_line(lines[at]) || is_side_note(lines[question], lines[at])
                })
            });
        let answers = |at: usize| {
            let value = lines[at].trim_start().strip_prefix('=').and_then(value_of);
            matches!(value, Some(ChainValue::Expr(_)))
        };
        let unanswered = noted && !matches!(chain_last, Some(ChainValue::Expr(_))) && !answers(chain_tail);
        if !solving && !partial_page && !unanswered && implicit_scope.owns(i) {
            if implicit_scope.starts(i) {
                implicit = ImplicitRun::default();
            }
            for (k, state) in states.iter().enumerate().filter(|(k, _)| implicit_scope.may_use(*k, i)) {
                if !implicit.known.contains(&k) && matches!(state, LineState::Premise | LineState::Proven | LineState::Recovered) {
                    implicit.known.push(k);
                }
            }
            let held = |k: &usize| matches!(states[*k], LineState::Premise | LineState::Proven | LineState::Recovered);
            if let Some((state, used)) = implicit.judge(&implicit_scope, i, &(0..i).filter(held).collect::<Vec<_>>()) {
                bounded = None;
                bounded_root = None;
                chain_question = chain_question.filter(|&at| is_side_note(lines[at], line));
                last_proven = None;
                root = None;
                system_premises.clear();
                deps[i] = used;
                states.push(state);
                continue;
            }
        }
        if !solving && !partial_page && chain_ctx.is_context_line(line) && !function_scope.claims_at(i, line) {
            bounded = None;
            bounded_root = None;
            if let Some(var) = ChainContext::differential_letter(line) {
                // `dv = e^(2x) dx` is given before `v` is worked out from it.
                let given = chain_ctx.definition_line(var).is_some_and(|defined| defined > i);
                match du_step(line, &chain_ctx) {
                    ChainVerdict::Wrong(_) if given => states.push(LineState::Premise),
                    ChainVerdict::Right => states.push(LineState::Proven),
                    ChainVerdict::DomainOnly(evidence) => {
                        states.push(LineState::TrigDomainOnly { evidence })
                    }
                    ChainVerdict::Wrong(counterexample) => {
                        deps[i] = Some(
                            chain_ctx
                                .definition_line(var)
                                .into_iter()
                                .collect(),
                        );
                        states.push(LineState::Wrong { counterexample });
                    }
                    ChainVerdict::Grey(error) => {
                        states.push(LineState::Unsupported(error))
                    }
                }
            } else if let Some((given, ChainVerdict::Wrong(counterexample))) = chain_ctx.v_step(lines, i) {
                deps[i] = Some(vec![given]);
                states.push(LineState::Wrong { counterexample });
            } else {
                states.push(LineState::Premise);
            }
            continue;
        }
        // Subscripted iterates and sums: judged fresh against the values
        // the page establishes, recovering after a wrong line.
        if subscript_scope.claims_at(i) {
            bounded = None;
            bounded_root = None;
            match subscript_scope.check_at(i) {
                Ok(crate::math::SubscriptVerdict::Context) => {
                    states.push(LineState::Premise);
                    claimed = true;
                }
                Ok(crate::math::SubscriptVerdict::Right { .. }) => {
                    states.push(if root.is_some() {
                        LineState::Recovered
                    } else {
                        LineState::Proven
                    });
                }
                Ok(crate::math::SubscriptVerdict::Rounded) => {
                    states.push(LineState::Unsupported(StepError::Rounded));
                }
                Ok(crate::math::SubscriptVerdict::Wrong {
                    counterexample, ..
                }) => {
                    if let Some(carried) = root {
                        states.push(LineState::Carried {
                            root: carried,
                            counterexample,
                        });
                    } else {
                        states.push(LineState::Wrong { counterexample });
                        root = Some(i);
                    }
                }
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            chain_tail = if chain_ctx.is_context_line(line) {
                chain_tail
            } else {
                i
            };
            continue;
        }
        // A limit page's continuation (`= ...` after a limit line):
        // judged against the last limit line, so an explained step and
        // the final value each earn their own mark. Pages inside a
        // function scope keep their own lane below.
        if let Some(rest) = line.trim_start().strip_prefix('=') {
            // This lane runs before the function-page lane: when it can
            // decide a step it agrees with that lane, and when it
            // cannot it returns nothing and the page lane decides.
            // The page's own wrong and open lines are stepped over: the next
            // line is compared with the last one that holds.
            let page_prev = limit_page_prev.filter(|&prev_at| {
                (prev_at + 1..i).all(|idx| {
                    chain_ctx.is_context_line(lines[idx])
                        || lines[idx].trim_start().starts_with('=')
                            && matches!(
                                states[idx],
                                LineState::Wrong { .. } | LineState::Carried { .. } | LineState::Unsupported(StepError::UnsupportedLimit)
                            )
                })
            });
            if let Some(prev_at) = page_prev {
                if let Some(step) = crate::math::limit_page_step(lines[prev_at], rest) {
                    bounded = None;
                    bounded_root = None;
                    // The page's question may have a chain open too, whose
                    // checks found a wrong line this one follows.
                    let page_root = limit_root.or(chain_root.filter(|_| chain_question.is_some()));
                    if step.holds {
                        states.push(if page_root.is_some() {
                            LineState::Recovered
                        } else {
                            LineState::Proven
                        });
                        limit_page_prev = Some(i);
                    } else if step.counterexample.is_none() {
                        states.push(LineState::Unsupported(StepError::UnsupportedLimit));
                    } else {
                        deps[i] = Some(std::iter::once(prev_at).chain(page_root.filter(|&at| at != prev_at)).collect());
                        let counterexample = step
                            .counterexample
                            .unwrap_or_else(|| {
                                Counterexample::identity(crate::math::Rational::ZERO)
                            });
                        if let Some(carried) = page_root {
                            states.push(LineState::Carried {
                                root: carried,
                                counterexample,
                            });
                        } else {
                            states.push(LineState::Wrong { counterexample });
                            limit_root = Some(i);
                            if chain_question.is_some() {
                                chain_root = Some(i);
                            }
                        }
                    }
                    chain_tail = i;
                    continue;
                }
            }
        }
        // A chain continuation (`= ...`) is judged against the chain's
        // question value, so one wrong line does not turn later correct
        // lines red. Only spliced context may stand between the question
        // (or the last chain line) and its continuation.
        if is_chain_continuation(line) && !function_scope.claims_limit_continuation(i) {
            bounded = None;
            bounded_root = None;
            let mut spliced = (chain_tail + 1..i).all(|between| {
                chain_ctx.is_context_line(lines[between])
                    || stats_scope.is_declaration(between)
                    || triangle_scope.is_given_line(between)
                    || (discrete_scope.is_definition(between)
                        && discrete_scope.definition_error(between).is_none())
                    || chain_ctx.undoes_substitution(lines[between])
            });
            let rest = line.trim().strip_prefix('=').unwrap_or("");
            if !spliced && noted {
                let (question, last) = (chain_value.as_ref().unwrap(), chain_last.as_ref().unwrap());
                spliced = matches!(continuation_claim(question, last, rest, &chain_ctx).0, ChainVerdict::Right | ChainVerdict::DomainOnly(_));
                if !spliced && unanswered {
                    states.push(LineState::Unsupported(StepError::NoContext));
                    continue;
                }
            }
            // With no run going, the right side of the line above starts one:
            // its own verdict stands, and this line says that side again.
            if !(chain_question.is_some() && spliced) {
                chain_question = None;
                let above = (0..i).rev().find(|&at| sum_above.is_some() || !chain_ctx.is_context_line(lines[at]));
                let holds = |at: usize| {
                    !matches!(states[at], LineState::Wrong { .. } | LineState::Carried { .. } | LineState::Unsupported(_))
                };
                if let Some((at, value)) = above.filter(|&at| holds(at) && !fills_in(lines, at)).and_then(|at| Some((at, carried_value(lines[at])?))) {
                    if same_letters(&value, rest) {
                        chain_question = Some(at);
                        chain_value = Some(value.clone());
                        chain_last = Some(value);
                        chain_root = None;
                    }
                }
            }
            if chain_question.is_none() {
                chain_question = None;
                states.push(LineState::Unsupported(StepError::NoContext));
                continue;
            }
            let (verdict, used, last_elem) = continuation_claim(
                chain_value.as_ref().unwrap(),
                chain_last.as_ref().unwrap(),
                rest,
                &chain_ctx,
            );
            let mut context = used;
            context.push(chain_question.unwrap());
            context.sort_unstable();
            context.dedup();
            match verdict {
                ChainVerdict::Right => {
                    states.push(if chain_root.is_some() {
                        LineState::Recovered
                    } else {
                        LineState::Proven
                    });
                    if let Some(value) = last_elem {
                        chain_last = Some(value);
                    }
                    chain_tail = i;
                }
                ChainVerdict::DomainOnly(evidence) => {
                    states.push(LineState::TrigDomainOnly { evidence });
                    chain_tail = i;
                }
                ChainVerdict::Wrong(counterexample) => {
                    match chain_root {
                        None => {
                            deps[i] = Some(context);
                            states.push(LineState::Wrong { counterexample });
                            chain_root = Some(i);
                        }
                        Some(root_idx) => {
                            let mut carried = context;
                            carried.push(root_idx);
                            carried.sort_unstable();
                            carried.dedup();
                            deps[i] = Some(carried);
                            states.push(LineState::Carried {
                                root: root_idx,
                                counterexample,
                            });
                        }
                    }
                    chain_tail = i;
                }
                ChainVerdict::Grey(error) => {
                    states.push(LineState::Unsupported(error));
                    chain_question = None;
                }
            }
            continue;
        }
        // A chain line (several values, or an operator on both sides)
        // is judged on its own links, fresh: its verdict can depend on
        // substitution lines elsewhere in the derivation, so it is
        // never cached without them.
        if is_chain_claim(line) && !function_scope.claims_chain_line(i, line) {
            bounded = None;
            bounded_root = None;
            let elements = chain_elements(line);
            let (verdict, used) = chain_claim(line, &chain_ctx);
            let proven = matches!(verdict, ChainVerdict::Right | ChainVerdict::DomainOnly(_));
            match verdict {
                ChainVerdict::Right => states.push(LineState::Proven),
                ChainVerdict::DomainOnly(evidence) => {
                    states.push(LineState::TrigDomainOnly { evidence })
                }
                ChainVerdict::Wrong(counterexample) => {
                    deps[i] = Some(used);
                    states.push(LineState::Wrong { counterexample });
                }
                ChainVerdict::Grey(error) => {
                    states.push(LineState::Unsupported(error))
                }
            }
            if let Some(elements) = elements {
                if let (Some(first), Some(last)) = (elements.first(), elements.last()) {
                    chain_question = Some(i);
                    chain_value = Some(first.clone());
                    chain_last = Some(if proven { last.clone() } else { first.clone() });
                    chain_root = if matches!(states[i], LineState::Wrong { .. }) {
                        Some(i)
                    } else {
                        None
                    };
                    chain_tail = i;
                }
            }
            continue;
        }
        // A bare calculus question is context for its own chain: like a
        // premise it is never marked right, and later `= ...` lines are
        // judged against it. A bare arithmetic value seeds a chain only
        // when the next working line actually continues it.
        if is_bare_chain_question(line)
            || (is_arithmetic_value(line) && chain_continues_after(lines, i, &chain_ctx))
        {
            bounded = None;
            bounded_root = None;
            let value = value_of(line).unwrap_or(ChainValue::Expr(line.trim().to_string()));
            states.push(LineState::Premise);
            if is_limit(line) {
                limit_page_prev = Some(i);
                limit_root = None;
            }
            chain_question = Some(i);
            chain_last = Some(value.clone());
            chain_value = Some(value);
            chain_root = (0..i).find(|idx| {
                matches!(states[*idx], LineState::Wrong { .. })
                    && chain_ctx.is_context_line(lines[*idx])
            });
            chain_tail = i;
            continue;
        }
        // Triangle numbers are context for this box, like a `data`
        // declaration; a malformed or conflicting one is grey where
        // written. Neither supplies nor breaks algebra context.
        if triangle_scope.is_given_line(i) {
            bounded = None;
            bounded_root = None;
            states.push(match triangle_scope.given_error(i) {
                Some(error) => LineState::Unsupported(error),
                None => LineState::Premise,
            });
            continue;
        }
        // A triangle claim is judged against this box's stated numbers
        // on its own, exactly as in a typed box.
        if triangle_scope.claims_line(line) {
            bounded = None;
            bounded_root = None;
            match triangle_scope.check(line) {
                Ok(MethodCheck::Right) => states.push(LineState::Proven),
                Ok(MethodCheck::Wrong { evidence }) => {
                    deps[i] = Some(triangle_scope.claim_given_lines(line));
                    states.push(LineState::Wrong {
                        counterexample: Counterexample::integral(evidence),
                    });
                }
                Err(error) => states.push(LineState::Unsupported(error)),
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
        if flags & UNIT != 0 && !is_limit(line) {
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
        // A named-function statement is context for this box, never
        // marked right; a claim naming a defined function is judged
        // against that definition and is never cached without it. Lines
        // no definition claims keep their existing lanes below.
        if !partial_page && function_scope.claims_at(i, line) {
            mean_value = function_scope.is_mean_value(line).then_some(i);
            bounded = None;
            bounded_root = None;
            let chain_prev =
                last_proven.filter(|&known| function_scope.is_chain_eq(known));
            let supplies = function_scope.supplies_context(i, line);
            match function_scope.check_at(i, line, chain_prev) {
                Ok(FunctionVerdict::Right { .. }) => {
                    states.push(LineState::Proven);
                    if supplies {
                        last_proven = Some(i);
                        root = None;
                        system_premises.clear();
                    }
                }
                Ok(FunctionVerdict::Recovered { .. }) => {
                    states.push(LineState::Recovered);
                    if supplies {
                        last_proven = Some(i);
                        root = None;
                        system_premises.clear();
                    }
                }
                Ok(FunctionVerdict::Derivative { domain, .. }) => {
                    states.push(LineState::Derivative { domain });
                }
                Ok(FunctionVerdict::DomainOnly { evidence, .. }) => {
                    states.push(LineState::TrigDomainOnly { evidence });
                }
                Ok(FunctionVerdict::Limit { claim, .. }) => {
                    states.push(LineState::Limit {
                        value: claim.actual,
                        continuity: claim.continuity,
                    });
                }
                Ok(FunctionVerdict::Wrong { counterexample, .. }) if counterexample.true_elsewhere().is_some() => {
                    states.extend(counterexample.true_elsewhere().map(|evidence| LineState::TrigDomainOnly { evidence }));
                    if supplies {
                        last_proven = Some(i);
                        root = None;
                        system_premises.clear();
                    }
                }
                Ok(FunctionVerdict::Wrong {
                    counterexample,
                    used,
                }) => {
                    deps[i] = Some(used);
                    states.push(LineState::Wrong { counterexample });
                    if supplies {
                        root = Some(i);
                    }
                }
                Ok(FunctionVerdict::Carried {
                    root: carried_root,
                    counterexample,
                    used,
                }) => {
                    deps[i] = Some(used);
                    states.push(LineState::Carried {
                        root: carried_root,
                        counterexample,
                    });
                    if supplies && root.is_none() {
                        root = Some(i);
                    }
                }
                Ok(FunctionVerdict::Context) => {
                    states.push(LineState::Premise);
                    if supplies {
                        last_proven = Some(i);
                        root = None;
                        system_premises.clear();
                    }
                }
                Err(error) => {
                    states.push(LineState::Unsupported(error));
                    if supplies && !matches!(error, StepError::IncompleteSolutions | StepError::ExtraSolutions) {
                        last_proven = None;
                        root = None;
                        broken = true;
                        system_premises.clear();
                    }
                }
            }
            continue;
        }
        if function_scope.is_definition(i) {
            bounded = None;
            bounded_root = None;
            states.push(match function_scope.definition_error(i) {
                Some(error) => LineState::Unsupported(error),
                None => LineState::Premise,
            });
            continue;
        }
        // The rest of a mean value page: its answers are the ones inside the
        // interval, however many steps down they come.
        if mean_value.is_some_and(|ratio| ratio + 1 < i && function_scope.mean_value_answer(lines[ratio], line)) {
            (bounded, bounded_root) = (None, None);
            states.push(LineState::Proven);
            last_proven = Some(i);
            root = None;
            continue;
        }
        // A mean-value solve line (`c = 1`) right after its ratio line is
        // judged against that ratio, exactly, like the ratio itself.
        if i > 0 {
            if let Some(verdict) = function_scope.mvt_c_verdict(lines[i - 1], line) {
                bounded = None;
                bounded_root = None;
                let state = match verdict {
                    Ok(FunctionVerdict::Right { .. }) => LineState::Proven,
                    Ok(FunctionVerdict::Wrong {
                        counterexample,
                        used,
                    }) => {
                        deps[i] = Some(used);
                        LineState::Wrong { counterexample }
                    }
                    Ok(_) => LineState::Unsupported(StepError::UnsupportedGiven),
                    Err(error) => LineState::Unsupported(error),
                };
                if matches!(state, LineState::Wrong { .. }) {
                    root = Some(i);
                }
                states.push(state);
                continue;
            }
            if let Some(step) = (mean_value == Some(i - 1)).then(|| function_scope.mean_value_step(lines[i - 1], line)).flatten() {
                (bounded, bounded_root) = (None, None);
                states.push(match step {
                    Step::Right => {
                        (last_proven, root, broken) = (Some(i), None, false);
                        LineState::Proven
                    }
                    Step::Wrong { counterexample } => {
                        deps[i] = Some(vec![i - 1]);
                        root = Some(i);
                        LineState::Wrong { counterexample }
                    }
                    Step::Unsupported(error) => LineState::Unsupported(error),
                });
                continue;
            }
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
            // A new question: no earlier page's mistake or chain reaches it.
            limit_root = None;
            chain_question = None;
            if matches!(state, LineState::Wrong { .. }) {
                deps[i] = Some(Vec::new());
                limit_root = Some(i);
            }
            states.push(state);
            limit_page_prev = Some(i);
            continue;
        }
        // A derivative claim is also an exercise in itself. It is checked on
        // its own, and it neither supplies nor breaks algebra context.
        if flags & DERIVATIVE != 0 {
            bounded = None;
            bounded_root = None;
            let state = cached_line(&mut cache, line, |line| match derivative_claim(line) {
                Ok(DerivativeCheck::Right { domain }) => LineState::Derivative { domain },
                Ok(DerivativeCheck::DomainOnly(evidence)) => LineState::TrigDomainOnly { evidence },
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
        if flags & INTEGRAL != 0 || is_worded_integral_claim(line) {
            bounded = None;
            bounded_root = None;
            let mut state = cached_line(&mut cache, line, |line| match integral_claim(line) {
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
            // An `area =` / `average value =` chain line names its
            // integral in words; the integral it spells out is judged
            // instead, and only an undecided line reaches it.
            if matches!(state, LineState::Unsupported(_)) && is_worded_integral_claim(line) {
                state = match worded_integral_claim(line) {
                    Ok(IntegralCheck::Antiderivative { family, domain }) => {
                        LineState::Integral { family, domain }
                    }
                    Ok(IntegralCheck::Definite) => LineState::Definite,
                    Ok(IntegralCheck::Area) => LineState::Area,
                    Ok(IntegralCheck::Wrong { evidence }) => LineState::Wrong {
                        counterexample: Counterexample::integral(evidence),
                    },
                    Err(error) => LineState::Unsupported(error),
                };
            }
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
        if flags & COORD != 0 && !crate::math::is_polar_relation_line(line) {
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
        if flags & SEQUENCE_CLAIM != 0 && sequence_scope.claims_line(i) && !crate::math::is_polar_relation_line(line) {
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
        // A sign chart, its solution line, or a rational-function
        // claim is judged against this box's stated inequality or
        // given function. It neither supplies nor breaks context.
        if sign_scope.claims_at(i, line) {
            bounded = None;
            bounded_root = None;
            match sign_scope.check(line) {
                Ok(MethodCheck::Right) => states.push(LineState::Proven),
                Ok(MethodCheck::Wrong { evidence }) => {
                    deps[i] = Some(sign_scope.used_lines(line));
                    states.push(LineState::Wrong {
                        counterexample: Counterexample::integral(evidence),
                    });
                }
                Err(error) => states.push(LineState::Unsupported(error)),
            }
            continue;
        }
        if sign_scope.is_function_given(i) {
            states.push(LineState::Premise);
            continue;
        }
        // A conic's centre, focus and the like are facts about the nearest
        // conic equation above. Each stands alone, so a list of them is
        // judged one by one; one about a wrong equation stays grey.
        if is_conic_property(line) {
            let above = (0..i).rev().find(|&k| is_conic_equation(lines[k]) || is_circle_equation(lines[k]));
            let judged = match above {
                Some(k) if !matches!(states[k], LineState::Wrong { .. } | LineState::Carried { .. }) => {
                    conic_property(lines[k], line)
                }
                _ => Err(StepError::NoContext),
            };
            states.push(match judged {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => {
                    deps[i] = Some(above.into_iter().collect());
                    LineState::Wrong { counterexample: Counterexample::integral(evidence) }
                }
                Err(error) => LineState::Unsupported(error),
            });
            continue;
        }
        // A tangent, monotonic or extremum claim is also self-contained. It is
        // judged on its own and neither supplies nor breaks algebra context.
        if flags & APPLICATION != 0 {
            bounded = None;
            bounded_root = None;
            let mut state = cached_line(&mut cache, line, |line| match application_claim(line) {
                Ok(ApplicationCheck::Right) => LineState::Application,
                Ok(ApplicationCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::application(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            // A page-style claim naming a defined function (`f is
            // increasing on ...`) reads with the body's own words; only an
            // undecided line is retried, and the retry must decide it.
            if matches!(state, LineState::Unsupported(_)) {
                if let Some(text) = function_scope.application_line_text(line) {
                    if let Ok(check) = application_claim(&text) {
                        state = match check {
                            ApplicationCheck::Right => LineState::Application,
                            ApplicationCheck::Wrong { evidence } => LineState::Wrong {
                                counterexample: Counterexample::application(evidence),
                            },
                        };
                    }
                }
            }
            // A worded or shorthand claim the long forms do not read
            // (`critical points at x = ...`, `f' > 0 on ...`) is
            // normalised by the worded judge against this page's
            // definitions; only an undecided line reaches it.
            if matches!(state, LineState::Unsupported(_)) {
                if let Some(judged) = function_scope.worded_application(line) {
                    state = match judged {
                        Ok(ApplicationCheck::Right) => LineState::Application,
                        Ok(ApplicationCheck::Wrong { evidence }) => LineState::Wrong {
                            counterexample: Counterexample::application(evidence),
                        },
                        Err(error) => LineState::Unsupported(error),
                    };
                }
            }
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
                    broken = true;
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
            match glued_factorial_claim(line).unwrap_or_else(|| discrete_claim(line)) {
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
        if flags & TRIG != 0
            && !crate::math::is_polar_relation_line(line)
            && !is_mat172_claim(line)
        {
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
            // `cos(x) = sin(x)` alone reads as an identity, and a false one.
            // Under `f'(x) = cos(x) - sin(x)` it is the equation to solve.
            let state = match state {
                LineState::Wrong { ref counterexample }
                    if i > 0
                        && matches!(counterexample.trig_evidence(), Some(TrigEvidence::Identity { .. }))
                        && !matches!(states[i - 1], LineState::Wrong { .. } | LineState::Carried { .. })
                        && same_trig_equation(lines[i - 1], line) =>
                {
                    LineState::Unsupported(StepError::TrigEquation)
                }
                state => state,
            };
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
        // Rounding to a whole number that the value does not round to: it may
        // be to tens, or a rough guess. It says nothing about the work around
        // it.
        if crate::rounding::to_whole(line) && matches!(cached_step(&mut cache, line, line), Step::Unsupported(_)) {
            bounded = None;
            bounded_root = None;
            states.push(LineState::Unsupported(StepError::UnclearPrecision));
            arith_flags[i] = true;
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
        // A value of a function that nothing on the page defines is given, as
        // in a typed box. It leaves the algebra around it alone.
        if partial_ctx.is_none() && values[i] {
            bounded = None;
            bounded_root = None;
            states.push(LineState::Unsupported(StepError::UnknownGiven));
            arith_flags[i] = true;
            continue;
        }
        // The first supported algebra line is the premise, wherever it
        // sits: valid definitions and data declarations before it are
        // context lines and do not take its place. After a self-contained
        // claim, such as a derivative or a limit, an equation starts its own
        // work (`d/dx (x^2 - 4x) = 2x - 4`, then `2x - 4 = 0`). A bare value
        // or a line of arithmetic there starts nothing: `x = 1` and then
        // `x = -1` are a list, and neither says the other is wrong.
        // Transparent over-budget context lines (grey Overflow above) count
        // as context.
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
        // On a blank page `3 = 5` ends its work, as nothing solves it. The next
        // equation is a new exercise.
        let ended = last_proven.filter(|&last| matches!(plain_arithmetic_claim(lines[last]), Some(Step::Wrong { .. })));
        if freeform && opens_work(line) && ended.is_some_and(|last| cached_step(&mut cache, lines[last], line) != Step::Right) {
            last_proven = None;
            root = None;
        }
        // A false line can also be the right next step of an equation that
        // nothing solves, such as `x+3=x+5` under `(x+3)/(x+5) = 1`.
        let nothing_solves = |cache: &mut Option<&mut CheckCache>| {
            last_proven.is_some_and(|last| {
                plain_polynomial_claim(lines[last]).is_none()
                    && plain_arithmetic_claim(lines[last]).is_none()
                    && matches!(cached_step(cache, lines[last], line), Step::Right)
            })
        };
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
        let freeform_standalone_ok = freeform && !in_multi_var_system;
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
                    }) || matches!(step, Step::Wrong { .. }) && nothing_solves(&mut cache);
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
                }) || matches!(step, Step::Wrong { .. }) && nothing_solves(&mut cache);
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
            && (opens_work(line)
                || !claimed
                    && states.iter().enumerate().all(|(j, state)| {
                        quantities.owns(j)
                            || arith_flags[j]
                            || matches!(
                                state,
                                LineState::Premise | LineState::Unsupported(StepError::Overflow)
                            )
                    }))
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
                    // A plain value first line may be the question of a
                    // chain whose `= ...` continuations follow.
                    match value_of(line) {
                        Some(value) => {
                            chain_question = Some(i);
                            chain_last = Some(value.clone());
                            chain_value = Some(value);
                            chain_root = None;
                            chain_tail = i;
                        }
                        None => chain_question = chain_question.filter(|&at| is_side_note(lines[at], line)),
                    }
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
        // A line about a function on the page starts its own work too: where
        // it is nought, once the work above has its answer. Under an equation
        // still being solved it is a step of that, as any other line.
        let left_open = |at: usize| {
            matches!(states[at], LineState::Wrong { .. } | LineState::Carried { .. } | LineState::Unsupported(_))
                && lines[at].contains('=')
                && !is_chain_continuation(lines[at])
                && !function_scope.claims_at(at, lines[at])
        };
        let answered = (last_proven.unwrap_or(0)..i)
            .rev()
            .take_while(|&at| !function_scope.is_definition(at))
            .find(|&at| function_scope.is_answer(at) || left_open(at))
            .map_or(last_proven.is_none(), |at| function_scope.is_answer(at));
        // The first equation under a function given since then is one too.
        let stated = (last_proven.unwrap_or(0)..i).rev().find(|&at| function_scope.is_definition(at));
        let answered = answered || stated.is_some_and(|given| (given + 1..i).all(|at| function_scope.claims_at(at, lines[at])));
        if !partial_page && answered && function_scope.asks_for_zero(i) && !last_proven.is_some_and(|last| matches!(cached_step(&mut cache, lines[last], line), Step::Right)) {
            states.push(LineState::Premise);
            (last_proven, root, broken) = (Some(i), None, false);
            system_premises.clear();
            continue;
        }
        if last_proven.is_some_and(|last| function_scope.turns_away(last, i) && matches!(cached_step(&mut cache, lines[last], line), Step::Right)) {
            states.push(LineState::Unsupported(StepError::NoContext));
            (last_proven, root, broken) = (None, None, true);
            continue;
        }
        // `(x+3)^2 = x^2 + 6x + 9` below the integral it rewrites is a note on
        // that, and no step from an equation solved before it.
        let mut rewrites = |question: usize| {
            let asked = is_derivative(lines[question]) || is_integral_claim(lines[question]);
            let before = last_proven.filter(|&last| last < question);
            let follows = before.is_none_or(|last| matches!(cached_step(&mut cache, lines[last], line), Step::Right));
            asked && !follows && !function_scope.is_answer(i) && is_side_note(lines[question], line)
        };
        if chain_question.is_some_and(&mut rewrites) && matches!(cached_step(&mut cache, line, line), Step::Right) {
            states.push(LineState::Premise);
            continue;
        }
        // A curve that cannot be compared with the work above starts its own:
        // the next graph in a list, or the second equation of a system.
        let fresh = |line: &str| {
            is_conic_equation(line) || is_circle_equation(line) || crate::math::is_polar_relation_line(line)
        };
        if (broken || last_proven.is_none()) && fresh(line) && matches!(cached_step(&mut cache, line, line), Step::Right) {
            states.push(LineState::Premise);
            last_proven = Some(i);
            root = None;
            broken = false;
            system_premises.clear();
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
        // `u = 3x + 3` with a slope between it and `u = 3x + 1` gives `u` anew.
        let given = |line: &str| {
            let (left, right) = line.split_once('=')?;
            let mut letter = left.trim().chars();
            let name = letter.next().filter(|c| c.is_alphabetic() && letter.next().is_none())?;
            right.contains(char::is_alphabetic).then_some(name)
        };
        if given(line).is_some_and(|name| given(lines[last]) == Some(name))
            && (last + 1..i).any(|at| implicit_scope.is_differentiated_at(at))
            && !matches!(cached_step(&mut cache, lines[last], line), Step::Right)
        {
            states.push(LineState::Unsupported(StepError::NoContext));
            (last_proven, root, broken) = (None, None, true);
            continue;
        }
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
        // Two lines of arithmetic with different values are two sums, such as
        // `12 × 3 = 36` and then `36 + 4 = 40`. The second is wrong only if it
        // is false on its own.
        let new_sum = |line: &str| [lines[last], line].into_iter().all(|line| {
            crate::numeric::is_relation(line) && crate::numeric::check(line, line) == Ok(Step::Right)
        });
        let step = match cached_step(&mut cache, lines[last], line) {
            Step::Wrong { .. } if new_sum(line) => Step::Right,
            step => step,
        };
        match step {
            Step::Right => {
                states.push(if root.is_some() { LineState::Recovered } else { LineState::Proven });
                last_proven = Some(i);
                root = None;
                // A proven bare value may carry a chain onward: it becomes
                // the last proven value, or the question when no chain
                // stands yet.
                if let Some(value) = value_of(line) {
                    if chain_question.is_none() {
                        chain_question = Some(i);
                        chain_value = Some(value.clone());
                        chain_root = None;
                    }
                    chain_last = Some(value);
                    chain_tail = i;
                }
            }
            // A cancelled factor changes nothing but one point, so the steps
            // below carry on from it.
            Step::Wrong { counterexample } if counterexample.true_elsewhere().is_some() => {
                states.extend(counterexample.true_elsewhere().map(|evidence| LineState::TrigDomainOnly { evidence }));
                last_proven = Some(i);
                root = None;
            }
            // The answers of a squared equation, before they are tried.
            Step::Wrong { .. } if squared.is_some_and(|from| matches!(cached_step(&mut cache, lines[from], line), Step::Right)) => {
                states.push(LineState::Unsupported(StepError::ExtraSolutions));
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
            // So does the algebra written under a curve, such as `0 = x^2 - 4`
            // under `y = x^2 - 4`.
            Step::Unsupported(_)
                if (fresh(line) || fresh(lines[last])) && matches!(cached_step(&mut cache, line, line), Step::Right) =>
            {
                states.push(LineState::Premise);
                last_proven = Some(i);
                root = None;
                if crate::system::context(&[line]).is_ok() {
                    system_premises = vec![i];
                }
            }
            Step::Unsupported(e) => {
                states.push(LineState::Unsupported(e));
                // A partial solution set is grey but does not break the
                // chain: later lines are still judged against the last
                // proven line. It is not an error, so a later false line
                // is never blamed on it.
                if e == StepError::ExtraSolutions {
                    squared = Some(i);
                } else if e != StepError::IncompleteSolutions {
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

/// Where one implicit exercise has got to.
#[derive(Default)]
struct ImplicitRun {
    /// The relation, then the last differentiated line that holds.
    last: Option<usize>,
    /// Equations and numbers of this exercise that stand.
    known: Vec<usize>,
    /// The first wrong rate, and the first wrong line of working beside it.
    roots: [Option<usize>; 2],
    /// The relation itself is wrong, so nothing under it can be trusted.
    lost: bool,
}

impl ImplicitRun {
    /// The line's state and the lines it rests on, or `None` when it is an
    /// exercise of another lane's.
    fn judge(&mut self, scope: &crate::math::ImplicitScope, i: usize, held: &[usize]) -> Option<(LineState, Option<Vec<usize>>)> {
        use crate::math::{ImplicitLine, ImplicitVerdictKind};
        let rate = scope.is_differentiated_at(i);
        let relation = scope.is_relation(i);
        let verdict = match scope.judge(i, self.last, &self.known, held) {
            ImplicitLine::NotMine => return None,
            ImplicitLine::Unsupported(error) => return Some((LineState::Unsupported(error), None)),
            ImplicitLine::Premise => {
                self.known.push(i);
                if relation {
                    self.last = Some(i);
                }
                return Some((LineState::Premise, None));
            }
            ImplicitLine::Verdict(verdict) => verdict,
        };
        if self.lost && rate {
            return Some((LineState::Unsupported(StepError::NoContext), None));
        }
        if matches!(verdict.kind, ImplicitVerdictKind::Given) {
            self.last = Some(i);
            return Some((LineState::Premise, None));
        }
        let root = &mut self.roots[usize::from(!rate)];
        let counterexample = match verdict.kind {
            kind @ (ImplicitVerdictKind::Right | ImplicitVerdictKind::DomainOnly(_)) => {
                let recovered = root.take().is_some();
                if rate || relation {
                    self.last = Some(i);
                }
                self.known.push(i);
                return Some((
                    match kind {
                        ImplicitVerdictKind::DomainOnly(evidence) => LineState::ImplicitDomainOnly { evidence },
                        _ if recovered => LineState::Recovered,
                        _ => LineState::Proven,
                    },
                    None,
                ));
            }
            ImplicitVerdictKind::Wrong(evidence) => crate::math::Counterexample::implicit(*evidence),
            ImplicitVerdictKind::Algebra(counterexample) => *counterexample,
            ImplicitVerdictKind::Given => return None,
        };
        self.lost |= relation;
        let mut used = verdict.used;
        let state = match *root {
            Some(root) => {
                used.push(root);
                LineState::Carried { root, counterexample }
            }
            None => {
                *root = Some(i);
                LineState::Wrong { counterexample }
            }
        };
        used.sort_unstable();
        used.dedup();
        Some((state, Some(used)))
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
    fn a_fraction_before_a_unit_is_read_whole() {
        for line in ["30 min = 1/2 h", "1/4 mi = 1320 ft", "10 m / 4 s = 5/2 m/s", "1/2 h * 60 km/h = 30 km", "2*3/4 m = 150 cm"] {
            assert_eq!(check(&[line]).lines, [LineState::Unit], "{line}");
        }
        for line in ["1/2 m * 1/4 m = 1/8 m^2", "60 km/h * 1/2 h = 30 km", "2 m * 3/2 m = 3 m^2"] {
            assert_eq!(check(&[line]).lines, [LineState::Unit], "{line}");
        }
        assert_eq!(check(&["100 km / 2 h = 50 km/h"]).lines, [LineState::Unit]);
        for line in ["30 min = 1/3 h", "100 km/2 h = 50 km h", "1/2 m * 1/4 m = 1/6 m^2"] {
            assert!(matches!(check(&[line]).lines[0], LineState::Wrong { .. }), "{line}");
        }
        // Half an hour, or a rate divided by two hours.
        assert_eq!(check(&["60 km / 1/2 h = 120 km/h"]).lines, [LineState::Unsupported(StepError::UnitForm)]);
    }

    #[test]
    fn a_number_over_a_quantity_is_right_only_when_spaced_as_one() {
        for line in ["0.693 / 5 h = 0.1386 h^-1", "10 / 2 s = 5 s^-1", "4 m * 3 / 2 h = 6 m/h"] {
            assert_eq!(check(&[line]).lines, [LineState::Unit], "{line}");
        }
        for line in ["1/4 s = 0.25 s^-1", "4 m * 3/2 h = 6 m/h", "4 m * 3 / 2 h = 6 m h"] {
            assert_eq!(check(&[line]).lines, [LineState::Unsupported(StepError::UnitForm)], "{line}");
        }
        assert!(matches!(check(&["10 / 2 s = 6 s^-1"]).lines[0], LineState::Wrong { .. }));
    }

    #[test]
    fn a_unit_letter_beside_a_bare_number_can_be_an_unknown() {
        for line in ["3 m + 6 = 5 m", "12 m = 4 m + 24", "2 g + 4 = 6 g"] {
            assert_eq!(check(&[line]).lines, [LineState::Unsupported(StepError::UnsupportedQuantity)], "{line}");
        }
        for line in ["3 cm + 6 = 9 cm", "1 m + 1 s = 2 m", "3 m + 6 m = 8 m"] {
            assert!(matches!(check(&[line]).lines[0], LineState::Wrong { .. }), "{line}");
        }
    }

    #[test]
    fn values_of_a_function_the_page_does_not_define_are_never_wrong() {
        let unknown = LineState::Unsupported(StepError::UnknownGiven);
        for page in [
            &["n(S) = 36", "n(E) = 6"][..],
            &["n(A) = 5", "n(A and B) = 2"],
            &["f(c) = 0", "f(0) = -1", "f(1) = 2"],
            &["f(1) = 2", "f(2) = 5"],
            &["T(0) = 70"],
            &["x(0) = 2"],
            &["y(1) = 3", "y(2) = 5"],
            &["y(0) = -3", "y(2) = -7"],
        ] {
            let mut cache = CheckCache::new();
            for lines in [check(page).lines, check_freeform_with_cache_and_deps(page, &mut cache).0.lines] {
                assert!(lines.iter().all(|state| *state == unknown), "{page:?}: {lines:?}");
            }
            let typed = crate::words::checks(&page.join("\n"));
            assert!(typed.iter().flatten().all(|state| *state == unknown), "{page:?}: {typed:?}");
        }
        // The algebra around them carries on.
        assert_eq!(
            check(&["2x+6=14", "f(1) = 2", "x=4", "x=5"]).lines,
            [LineState::Premise, unknown.clone(), LineState::Proven, wrong(5)]
        );
        // A rule on the page still judges its values, a constant one too.
        for page in [&["h(t) = 5t", "h(2) = 11"][..], &["f(x) = 5", "f(2) = 6"]] {
            assert!(matches!(check(page).lines[1], LineState::Wrong { .. }), "{page:?}");
        }
        // Nor is `y` one number that gives both.
        for page in [["y = 2x+3", "y(1) = 5", "y(2) = 7"], ["y = -2x-3", "y(0) = -3", "y(2) = -7"]] {
            assert_eq!(check(&page).lines, [LineState::Premise, unknown.clone(), unknown.clone()], "{page:?}");
        }
        assert!(matches!(check(&["y = x^2", "y' = 2x", "y(1) = 1", "y(2) = 5"]).lines[3], LineState::Wrong { .. }));
        // A letter that stands alone multiplies.
        assert_eq!(check(&["n(n+1) = 12", "n = 3 or n = -4"]).lines, [LineState::Premise, LineState::Proven]);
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
        // The equation after a self-contained claim starts its own work.
        let states = check(&["C(5,2) = 10", "2x+6=14", "2x=8"]).lines;
        assert_eq!(states, vec![LineState::Discrete, LineState::Premise, LineState::Proven]);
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
        // `sqrt(x^2+1)` is continuous at 1 with exact value `sqrt(2)`,
        // so the claim `= 1` is wrong, not merely unproven.
        assert!(matches!(
            check(&["lim_{x->1} sqrt(x^2+1) = 1"]).lines.as_slice(),
            [LineState::Wrong { .. }]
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
        // On its own it is never what the next line is judged against.
        let first = check(&["tan(x)cos(x) = sin(x)", "2x=8"]).lines;
        assert!(matches!(first[0], LineState::TrigDomainOnly { .. }));
        assert_eq!(first[1], LineState::Premise);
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

    /// Typed, `!=` is also how not equal is spelled.
    #[test]
    fn a_typed_factorial_with_no_space_is_right_or_grey() {
        let grey = LineState::Unsupported(StepError::DiscreteForm);
        assert_eq!(check(&["4!=24", "0!=1", "5!=5*4!"]).lines, vec![LineState::Discrete; 3]);
        assert_eq!(check(&["4!=16", "3!=9", "2x+6=14", "2x=8"]).lines, vec![grey.clone(), grey.clone(), LineState::Premise, LineState::Proven]);
        assert_eq!(check_freeform_with_cache_and_deps(&["4!=16"], &mut CheckCache::new()).0.lines, vec![grey]);
        assert_eq!(check(&["x!=2", "x<2 or x>2"]).lines, vec![LineState::Premise, LineState::Proven]);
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
    fn algebra_after_an_over_budget_set_claim_matches_its_short_twin() {
        // Past the budget a set claim is grey, and the algebra after it is
        // judged exactly as after its within-budget twin.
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

    /// One letter per line: premise, green, red or unsure.
    fn letters(lines: &[&str]) -> String {
        check(lines)
            .lines
            .iter()
            .map(|state| match state {
                LineState::Premise => 'p',
                LineState::Wrong { .. } | LineState::Carried { .. } => 'r',
                LineState::Unsupported(_) => '?',
                _ => 'g',
            })
            .collect()
    }

    #[test]
    fn precalculus_work_is_never_marked_on_a_guess() {
        let cases: &[(&[&str], &str)] = &[
            // Each fact about a conic is judged on its own.
            (&["x^2/25 + y^2/9 = 1", "centre: (0,0)", "vertices: (5,0), (-5,0)", "foci: (4,0), (-4,0)", "eccentricity: 4/5"], "pgggg"),
            (&["x^2/25 + y^2/9 = 1", "focus: (4,0)", "focus: (-4,0)", "focus: (3,0)"], "pggr"),
            (&["x^2/25 + y^2/9 = 1", "vertices: (5,0), (5,0)"], "pr"),
            (&["x^2/25 + y^2/9 = 1", "vertices: (5,0), (-5,0), (0,3), (0,-3)"], "p?"),
            (&["x^2/25 + y^2/9 = 1", "vertices: (5,0), (-5,0), (3,12/5), (0,-3)"], "pr"),
            (&["x^2/25 + y^2/9 = 1", "eccentricity: 5 4"], "p?"),
            (&["y^2/9 - x^2/16 = 1", "asymptotes: y = 3/4 x, y = -3/4 x"], "pg"),
            (&["y^2/9 - x^2/16 = 1", "asymptote: x = 4/3 y"], "pg"),
            (&["y^2/9 - x^2/16 = 1", "asymptote: y = 4/3 x"], "pr"),
            (&["x^2 + y^2 = 25", "centre: (1,0)"], "p?"),
            (&["y = x^2 + 2x", "y = x(x+2)", "y = (x+1)^2 - 1", "vertex: (-1, -1)", "focus: (-1, -3/4)", "directrix: y = -5/4"], "pggggg"),
            // Two curves in a row may be a system or the next graph.
            (&["x^2+4y^2=16", "x^2-y^2=4"], "pp"),
            (&["y = x^2", "y = 2x^2 - 4"], "pp"),
            (&["y = x^2 - 4x + 7", "y = (x-2)^2 + 4"], "pr"),
            (&["y = x^2 - 4", "0 = x^2 - 4", "x = 2 or x = -2"], "ppg"),
            (&["y = x^2 - 4", "0 = x^2 - 4", "x = 2 or x = -3"], "ppr"),
            // Polar lines that could be about something else stay open.
            (&["(x-1)^2+y^2=16", "r = 4"], "pp"),
            (&["theta = pi/6", "theta = 5pi/6"], "pp"),
            (&["theta = pi/4", "y = x"], "pg"),
            (&["theta = pi/4", "y = 2x"], "pr"),
            // Numbers that make no triangle decide nothing.
            (&["given a = 3, b = 4, c = 6, C = 90 deg", "area = 6"], "p?"),
            (&["given a = 3, b = 4, C = 90 deg", "c = 5", "sin(A) = 3/5", "A = 390 deg"], "pgg?"),
            (&["given a = 5, b = 5, C = 60 deg", "A = 60 deg", "A = 420 deg"], "pgr"),
            // Open ends are how most sign charts are written.
            (&["x^2 - 4 >= 0", "signs: (-inf,-2) +, (-2,2) -, (2,inf) +", "x <= -2 or x >= 2"], "pgg"),
            (&["x^2 - 4 > 0", "signs: (inf,-2) +, (-2,2) -, (2,inf) +"], "p?"),
            (&["given f(x) = (x^2-4)/(x-2)", "hole: (2, 4)", "vertical asymptote: x = 2"], "pgr"),
            (&["given f(x) = 1/(1/x)", "hole: (0, 0)", "domain: x != 0"], "pgg"),
            (&["given f(x) = 0", "horizontal asymptote: y = 0"], "p?"),
        ];
        for (lines, want) in cases {
            assert_eq!(letters(lines), *want, "{lines:?}");
            // A typed box marks the same lines the same way.
            for (i, state) in crate::words::checks(&lines.join("\n")).iter().enumerate() {
                let typed = match state {
                    None | Some(LineState::Premise) => 'p',
                    Some(LineState::Wrong { .. } | LineState::Carried { .. }) => 'r',
                    Some(LineState::Unsupported(_)) => '?',
                    Some(_) => 'g',
                };
                assert_eq!(Some(typed), want.chars().nth(i), "typed {lines:?}, line {i}");
            }
        }
    }

    #[test]
    fn plain_words_are_not_precalculus_claims() {
        for text in ["focus: finish the essay", "vertex: the top point", "signs: stop, yield"] {
            assert!(crate::words::checks(&format!("{text}\n{text}")).iter().all(Option::is_none), "{text}");
        }
    }
}
