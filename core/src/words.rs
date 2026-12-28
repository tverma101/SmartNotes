//! Lays out a text box: lists, sides, sums, and typed math checks.
use crate::check::{check_with_cache_no_quantities, CheckCache, LineState};
use crate::draw::{Face, Rect, Text};
use crate::math::{
    is_application_claim, is_bounded_trig_equation, is_coord_formula, is_coord_value_claim,
    is_derivative, is_discrete_claim,
    is_discrete_set_claim, is_division_claim, is_equation, is_given_claim, is_identity,
    is_integral_claim, is_method_claim, is_multivar_claim, is_sequence_claim,
    is_worded_integral_claim,
    is_two_var_identity, is_vector_claim, is_matrix_claim,
    is_constant_claim, is_complex_claim, is_mat172_claim, is_percent_claim, is_polar_relation_line,
    is_radical_claim, is_relation,
    is_series_claim,
    is_stats_claim,
    is_trig_claim, is_one_sided_unit_line, is_unit_claim,
    Counterexample, DiscreteCheck, DiscreteScope, FunctionScope, GivenScope, MethodCheck, ProbabilityCheck,
    ProbabilityScope, QuantityLine, QuantityScope, Rational, SequenceScope, SequenceVerdict,
    SeriesResult, SignChartScope, StatsScope, Step, StepError, TriangleScope, MAX_LINE_BYTES,
};
use std::cell::RefCell;
use crate::model::{List, Look, Side};

/// Line height, in letter sizes.
pub const LEAD: f32 = 1.35;

#[derive(PartialEq)]
struct RunsKey {
    text: String,
    size: u32,
    room: u32,
    ticks: u64,
    sums: bool,
    look: Look,
}

fn runs_hash(text: &str, size: u32, room: u32, ticks: u64, sums: bool, look: &Look) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    let mut mix = |v: u64| {
        h ^= v;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    };
    for &b in text.as_bytes() {
        mix(b as u64);
    }
    mix(size as u64);
    mix(room as u64);
    mix(ticks);
    mix(sums as u64);
    mix(
        look.bold as u64
            | (look.under as u64) << 1
            | (look.strike as u64) << 2
            | (look.fill as u64) << 3
            | ((match look.side {
                Side::Left => 0,
                Side::Middle => 1,
                Side::Right => 2,
            }) as u64)
                << 4
            | ((match look.list {
                List::None => 0,
                List::Dots => 1,
                List::Numbers => 2,
                List::Checks => 3,
            }) as u64)
                << 6,
    );
    h
}

/// Most layouts kept, and the most bytes they may hold between them. The
/// byte bound matters more than the count: one entry key is a whole text,
/// so 64 huge texts must not pin 64 huge strings.
const MAX_LAID: usize = 64;
const MAX_LAID_BYTES: usize = 8 * 1024 * 1024;

/// Bytes a layout retains: its key text, the run structs, and every string
/// the runs own. Capacities count, so spare room in those allocations is
/// charged too.
fn laid_bytes(key: &RunsKey, runs: &std::rc::Rc<Vec<Run>>) -> usize {
    key.text.capacity()
        + runs.capacity() * std::mem::size_of::<Run>()
        + runs.iter().map(|r| r.text.capacity() + r.sum.as_ref().map_or(0, String::capacity) + r.set.as_ref().map_or(0, set_bytes)).sum::<usize>()
}

fn set_bytes(set: &Set) -> usize {
    use crate::mathtext::{Glyph, Layout, Rule};
    std::mem::size_of::<Layout>() + set.lay.glyphs.capacity() * std::mem::size_of::<Glyph>() + set.lay.rules.capacity() * std::mem::size_of::<Rule>()
}

type LaidOut = std::collections::HashMap<u64, (RunsKey, std::rc::Rc<Vec<Run>>, usize)>;

thread_local! {
    /// Laid-out boxes by their exact inputs, and their least-recently-used
    /// order. A frame reuses them until the text, size, room or look changes,
    /// instead of rewrapping every frame.
    static LAID_OUT: std::cell::RefCell<(LaidOut, crate::lru::Lru<u64>)> =
        std::cell::RefCell::new((LaidOut::new(), crate::lru::Lru::new()));
}

#[cfg(test)]
fn laid_out_bytes() -> usize {
    LAID_OUT.with(|cache| cache.borrow().0.values().map(|e| e.2).sum())
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mark {
    None,
    Dot,
    Number(usize),
    /// A box to tick.
    Check(bool),
}

/// One line of text as it will be drawn.
pub struct Run {
    pub text: String,
    /// How far in it starts, and how wide it is.
    pub x: f32,
    pub w: f32,
    /// Its row: how far down the box it starts, how tall it is, and where the
    /// writing stands in it. A row of maths is as tall as its fractions.
    pub y: f32,
    pub h: f32,
    pub base: f32,
    pub mark: Mark,
    /// The answer, if it's a sum ending in "=".
    pub sum: Option<String>,
    /// The checked state of this typed paragraph, recomputed from the text.
    pub state: Option<LineState>,
    /// The paragraph this run belongs to, and its state on every wrapped run.
    pub para: usize,
    pub para_state: Option<LineState>,
    /// The same line set as maths, for while it is not being typed.
    pub(crate) set: Option<Set>,
}

/// A line of typed maths, typeset.
#[derive(Clone)]
pub(crate) struct Set {
    pub lay: std::rc::Rc<crate::mathtext::Layout>,
    /// Letter size, in page units.
    #[cfg_attr(not(test), allow(dead_code))]
    pub em: f32,
}

/// Whether a line is maths and nothing else: it says or asks something, with
/// no word in it but the names maths is written with. A date or a lone letter
/// is neither.
fn only_maths(line: &str) -> bool {
    const NAMES: [&str; 35] = [
        "sin", "cos", "tan", "sec", "csc", "cot", "arcsin", "arccos", "arctan", "asin", "acos", "atan", "ln", "log", "exp", "sqrt", "abs", "lim", "int",
        "sum", "inf", "infinity", "pi", "theta", "alpha", "beta", "phi", "or", "xy", "yx", "ab", "ac", "bc", "DNE", "deg",
    ];
    // A date or a page number is written with a dash too, so a difference
    // needs its x and a sum needs a letter.
    let (letter, digit) = (line.contains(char::is_alphabetic), line.contains(|c: char| c.is_ascii_digit()));
    let mut says = line.contains(['=', '<', '>', '≤', '≥', '≠', '≈', '^', '√', '∫'])
        || digit && (line.contains('+') && letter || line.contains('-') && line.contains('x'));
    for word in line.split(|c: char| !c.is_alphabetic()).filter(|w| !w.is_empty()) {
        let mut c = word.chars();
        let named = NAMES.contains(&word);
        match (c.next(), c.next(), c.next()) {
            (Some(_), None, _) => {}
            (Some('d'), Some(_), None) => says |= line.contains("/d"),
            _ if named => says |= word.len() > 2 && word != "deg",
            _ => return false,
        }
    }
    says
}

/// The line typeset, or None to leave it as typed.
fn set_as_maths(t: &Text, line: &str, size: f32, look: &Look, room: f32) -> Option<(crate::mathtext::Layout, f32)> {
    // Maths letters are smaller than the words' at one size; this evens them.
    const EVEN: f32 = 1.15;
    if look.bold || !only_maths(line) {
        return None;
    }
    let lay = crate::mathtext::layout(line, t)?;
    (lay.width * EVEN * size <= room).then_some((lay, EVEN * size))
}

/// How tall a row is and where its writing stands, with room for `set`.
fn row(set: Option<&(crate::mathtext::Layout, f32)>, size: f32) -> (f32, f32) {
    let Some((lay, em)) = set else { return (size * LEAD, size) };
    // Plain maths keeps to the lines' own spacing; only what is taller than
    // a line asks for more, and then for air above and below too.
    let (up, down) = (lay.ascent * em, lay.descent * em);
    let air = size * 0.16;
    let base = if up > size * 1.02 { up + air } else { size };
    let foot = if down > size * 0.36 { down + air } else { size * (LEAD - 1.0) };
    (base + foot, base)
}

pub fn face(look: &Look) -> Face {
    if look.bold { Face::SemiBold } else { Face::Regular }
}

/// How far list items are set in.
pub fn indent(look: &Look, size: f32) -> f32 {
    if look.list == List::None { 0.0 } else { size * 1.45 }
}

/// A line that can carry an equation hint: one complete `=`, not an
/// inequality. A sum ending in `=` is left alone.
fn equation(para: &str) -> bool {
    let line = para.trim();
    !line.is_empty() && is_equation(line)
}

/// A typed derivation line: a complete equation or inequality, with no empty
/// side, or one expression that can be rewritten as an identity. Sums ending
/// in `=` are still left alone. Length is deliberately ignored here: an
/// over-budget line still counts as a relation, so it stays inside its run
/// and its neighbours keep their marks. The checker marks the long line
/// itself `Overflow`, exactly as in a derivation.
fn relation(para: &str) -> bool {
    let line = para.trim();
    // A division claim is self-contained and writes no relation operator in
    // its plain form, so it counts as a graded line on its own.
    !line.is_empty()
        && (is_relation(line)
            || is_coord_formula(line)
            || is_identity(line)
            || is_two_var_identity(line)
            || is_division_claim(line)
            || crate::math::parse_partial_context(line, None).is_some())
}

/// Whether a paragraph is past the per-line input budget.
fn over_budget(para: &str) -> bool {
    para.trim().len() > MAX_LINE_BYTES
}

thread_local! {
    /// Checker results reused across renders of typed boxes on this thread.
    static CHECK_STEPS: RefCell<CheckCache> = RefCell::new(CheckCache::new());
    /// The last checked box text and its states. Rendering asks for the same
    /// text several times per frame; an unchanged box is never rechecked.
    static CHECK_MEMO: RefCell<Option<(String, Vec<Option<LineState>>)>> = const { RefCell::new(None) };
}

/// One paragraph of a typed box, trimmed.
pub fn paragraph(text: &str, para: usize) -> Option<&str> {
    text.split('\n').nth(para).map(str::trim)
}

/// A stable key for a paragraph the writer chose to ignore. It covers the
/// paragraph's own text and place, so editing that line retires the ignore
/// and moving other lines cannot slide it onto different work.
pub fn ignore_key(text: &str, para: usize) -> Option<u64> {
    let line = paragraph(text, para)?;
    if line.is_empty() {
        return None;
    }
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    let mut put = |part: &str| {
        for b in part.as_bytes() {
            h ^= *b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        // One separator, so "ab" + "c" differs from "a" + "bc".
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    };
    put(line);
    put(&para.to_string());
    Some(h)
}

/// The proven context for a wrong typed paragraph, if there is one. Prose
/// breaks the chain, so only the consecutive equation run counts, with
/// transparent context lines skipped over.
pub fn context(text: &str, para: usize) -> Option<(&str, &str)> {
    let paras: Vec<&str> = text.split('\n').collect();
    let current = paragraph(text, para)?;
    if !equation(current) {
        return None;
    }
    let states = checks(text);
    if !matches!(states.get(para), Some(Some(LineState::Wrong { .. } | LineState::Carried { .. }))) {
        return None;
    }
    // A quantity claim is judged against the box's definitions, not against
    // the line above it, so it never supplies a derivation hint.
    let givens = GivenScope::new(&paras);
    let discrete = DiscreteScope::new(&paras);
    let probs = ProbabilityScope::new(&paras);
    let mut reserved = givens.names();
    reserved.extend(discrete.names());
    reserved.extend(probs.names());
    let quantities = if crate::check::gives_triangle(&paras) {
        QuantityScope::default()
    } else {
        QuantityScope::with_reserved(&paras, &reserved)
    };
    if quantities.owns(para) {
        return None;
    }
    // Transparent lines carry no algebra context but do not break it: the
    // same set definitions and claims, discrete claims, givens and data
    // declarations that `checks` splices around the derivation. The scan
    // skips them instead of stopping, so a wrong line after one still
    // finds its proven predecessor.
    let sequences = SequenceScope::new(&paras);
    let stats = StatsScope::new(&paras);
    let triangles = TriangleScope::new(&paras);
    let signs = SignChartScope::new(&paras);
    let implicit = crate::math::ImplicitScope::new(&paras);
    let functions = FunctionScope::new(&implicit.function_view(&paras));
    let transparent = |at: usize| -> bool {
        quantities.owns(at)
            || (discrete.is_definition(at) && discrete.definition_error(at).is_none())
            || (!discrete.is_definition(at) && is_discrete_claim(paras[at].trim()))
            || givens.is_definition(at)
            || (is_given_claim(paras[at].trim())
                && !is_series_claim(paras[at].trim())
                && !is_discrete_claim(paras[at].trim())
                && !is_polar_relation_line(paras[at].trim())
                && !is_integral_claim(paras[at].trim()))
            || sequences.is_list(at)
            || (is_sequence_claim(paras[at].trim())
                && !is_series_claim(paras[at].trim())
                && !is_discrete_claim(paras[at].trim()))
            || stats.is_declaration(at)
            || triangles.is_given_line(at)
            || triangles.claims_line(paras[at].trim())
            || signs.claims_line(paras[at].trim())
            || (!implicit.owns(at)
                && (functions.is_definition(at) || functions.claims_at(at, paras[at].trim())))
    };
    let start = (0..para)
        .rev()
        .find(|&i| !equation(paras[i]) && !transparent(i))
        .map_or(0, |i| i + 1);
    let previous = (start..para).rev().find(|&i| {
        !transparent(i)
            && equation(paras[i])
            && matches!(states.get(i), Some(Some(LineState::Premise | LineState::Proven | LineState::Recovered)))
    })?;
    Some((paras[previous].trim(), current))
}

/// The checked state of each paragraph. Consecutive relation paragraphs form
/// a derivation; a prose or sum line breaks the chain. An unchanged text
/// returns the memoized states; an edited text rechecks only the steps that
/// touch the edit.
pub fn checks(text: &str) -> Vec<Option<LineState>> {
    if text.len() <= 65536 {
        let hit = CHECK_MEMO.with(|memo| match &*memo.borrow() {
            Some((held, states)) if held == text => Some(states.clone()),
            _ => None,
        });
        if let Some(states) = hit {
            return states;
        }
    }
    let out = checks_fresh(text);
    if text.len() <= 65536 {
        CHECK_MEMO.with(|memo| *memo.borrow_mut() = Some((text.to_string(), out.clone())));
    }
    out
}

fn checks_fresh(text: &str) -> Vec<Option<LineState>> {
    let lines: Vec<&str> = text.split('\n').collect();
    if !text.contains('≈') {
        return checks_exact(text);
    }
    let rounded = crate::rounding::read(&crate::asked::over(&lines, &crate::asked::read(&lines)));
    let written: Vec<&str> = lines.iter().zip(&rounded).map(|(line, r)| r.as_deref().unwrap_or(line)).collect();
    let mut out = checks_exact(&written.join("\n"));
    for ((state, _), line) in out.iter_mut().zip(&rounded).zip(&lines).filter(|((_, r), _)| r.is_some()) {
        state.iter_mut().for_each(|state| crate::rounding::settle(state, line));
    }
    out
}

fn checks_exact(text: &str) -> Vec<Option<LineState>> {
    let written: Vec<&str> = text.split('\n').collect();
    // `f(x) = 0` is sorted as the equation it stands for, and checked as
    // written.
    let asked = crate::asked::read(&written);
    let paras = crate::asked::over(&written, &asked);
    let givens = GivenScope::new(&paras);
    let discrete = DiscreteScope::new(&paras);
    let probs = ProbabilityScope::new(&paras);
    let sequences = SequenceScope::new(&paras);
    let stats = StatsScope::new(&paras);
    let mut reserved = givens.names();
    reserved.extend(discrete.names());
    reserved.extend(probs.names());
    let quantities = if crate::check::gives_triangle(&paras) {
        QuantityScope::default()
    } else {
        QuantityScope::with_reserved(&paras, &reserved)
    };
    let triangles = TriangleScope::new(&paras);
    let signs = SignChartScope::new(&paras);
    // A stated number inside an implicit-differentiation box (`r = 3`
    // between a relation and its rate) is context for that derivation,
    // even when another lane reads the same shape as its own parameter
    // (`r` the common ratio): it rides inside the run below.
    let implicit_scope = crate::math::ImplicitScope::new(&paras);
    let functions = FunctionScope::new(&implicit_scope.function_view(&paras));
    let implicit_assignment = |at: usize| {
        implicit_scope.owns(at) && implicit_scope.is_assignment_at(at)
    };
    // Named functions leave a page worked as an implicit derivation alone,
    // as they do in the checker.
    let claims = |at: usize, line: &str| !implicit_scope.owns(at) && functions.claims_at(at, line);
    let defines = |at: usize| !implicit_scope.owns(at) && (functions.is_definition(at) || functions.asks_value(at));
    // A lone `on [a, b]` line only states a definition's domain; it
    // rides inside a run like a declaration and stays unmarked.
    let domain_line = |at: usize| !implicit_scope.owns(at) && functions.is_domain_line(at);
    let mut out = vec![None; paras.len()];
    // A quantity definition is context and a quantity claim is judged
    // against it. Both stay out of the algebra chain below, exactly like a
    // given, so neither breaks a surrounding derivation.
    for (at, slot) in out.iter_mut().enumerate() {
        *slot = match quantities.line(at) {
            Some(QuantityLine::Context) => None,
            Some(QuantityLine::Right) => Some(LineState::Proven),
            Some(QuantityLine::Wrong { counterexample }) => Some(LineState::Wrong {
                counterexample: counterexample.clone(),
            }),
            Some(QuantityLine::Grey(error)) => Some(LineState::Unsupported(*error)),
            None => continue,
        };
    }
    // A finite-set definition is context for its own box, not a graded
    // claim; a malformed or conflicting declaration is grey in place. A
    // set claim is judged with this box's definitions and universe. Both
    // are spliced back around the algebra derivation below, so neither
    // breaks the chain.
    for at in 0..paras.len() {
        if discrete.is_definition(at) {
            out[at] = if over_budget(paras[at]) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                discrete.definition_error(at).map(LineState::Unsupported)
            };
        } else if is_discrete_set_claim(paras[at]) {
            out[at] = Some(if over_budget(paras[at]) {
                LineState::Unsupported(StepError::Overflow)
            } else {
                match discrete.check(paras[at].trim()) {
                    Ok(DiscreteCheck::Right) => LineState::Discrete,
                    Ok(DiscreteCheck::Wrong { evidence }) => LineState::Wrong {
                        counterexample: Counterexample::discrete(evidence),
                    },
                    Err(error) => LineState::Unsupported(error),
                }
            });
        }
    }
    // Lines left out of the derivation group: a valid set definition and a
    // scoped set claim. A malformed definition still breaks the chain.
    let transparent = |at: usize| -> bool {
        quantities.owns(at)
            || is_one_sided_unit_line(paras[at])
            || (discrete.is_definition(at) && discrete.definition_error(at).is_none())
            || (!discrete.is_definition(at) && is_discrete_set_claim(paras[at]))
    };
    // `= 36 + 4` goes on with `c = 6^2 + 2^2` above it, and not with the work
    // before that. Under a bare `n = 3` it still does.
    let follows_sum = |at: usize| {
        crate::math::is_chain_continuation(paras[at])
            && at.checked_sub(1).filter(|&above| quantities.owns(above)).is_some_and(|above| {
                paras[above].split_once('=').is_some_and(|(_, sum)| sum.trim().parse::<f64>().is_err())
            })
    };
    let mut at = 0;
    while at < paras.len() {
        // Quantity lines are self-contained: definitions are context and
        // claims were judged above, so no other lane sees them.
        if quantities.owns(at) {
            at += 1;
            continue;
        }
        // A probability model is context for its own box, not a graded
        // claim. A malformed, out-of-range or conflicting model is grey
        // where it is written.
        if probs.is_model(at) {
            out[at] = if over_budget(paras[at]) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                probs.model_error(at).map(LineState::Unsupported)
            };
            at += 1;
            continue;
        }
        // A probability claim this box has a model for is checked before
        // any other lane sees the line, so it is never judged twice. A bare
        // `E(x)` or `P(x)` call with no model belongs to the givens lane.
        let line = paras[at].trim();
        if probs.claims_line(line) && (probs.has_model_for_line(line) || !givens.claims_line(line)) {
            out[at] = Some(if over_budget(line) {
                LineState::Unsupported(StepError::Overflow)
            } else {
                match probs.check(line) {
                    Ok(ProbabilityCheck::Right) => LineState::Probability,
                    Ok(ProbabilityCheck::Wrong { evidence }) => LineState::Wrong {
                        counterexample: crate::math::Counterexample::probability(evidence),
                    },
                    Err(error) => LineState::Unsupported(error),
                }
            });
            at += 1;
            continue;
        }
        // Triangle numbers are context for their own box too, and are
        // read before the function-givens lane sees the `given` prefix.
        if triangles.is_given_line(at) {
            out[at] = if over_budget(paras[at]) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                triangles.given_error(at).map(LineState::Unsupported)
            };
            at += 1;
            continue;
        }
        // A given is context for its own box, not a graded claim. A malformed,
        // conflicting or circular declaration is grey where it is written.
        if givens.is_definition(at) {
            out[at] = if over_budget(paras[at]) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                givens.definition_error(at).map(LineState::Unsupported)
            };
            at += 1;
            continue;
        }
        if transparent(at) || discrete.is_definition(at) {
            at += 1;
            continue;
        }
        // A data declaration is context for its own box, not a graded
        // claim, exactly like a given. A malformed or conflicting list is
        // grey where it is written.
        if stats.is_declaration(at) {
            out[at] = if over_budget(paras[at]) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                stats.declaration_error(at).map(LineState::Unsupported)
            };
            at += 1;
            continue;
        }
        // A line that calls a given function is self-contained: it neither
        // supplies nor breaks the algebra chain around it. A series claim
        // keeps its own lane even when its term writes implicit products
        // such as `n(n+1)`, which are not function calls, and a discrete
        // claim keeps its lane first, so a counting call such as `C(5,2)`
        // is never read as a given-function call.
        // A triangle claim is judged against this box's stated numbers
        // before any other lane sees the line.
        if triangles.claims_line(line) {
            out[at] = Some(if over_budget(line) {
                LineState::Unsupported(StepError::Overflow)
            } else {
                match triangles.check(line) {
                    Ok(MethodCheck::Right) => LineState::Proven,
                    Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                        counterexample: Counterexample::integral(evidence),
                    },
                    Err(error) => LineState::Unsupported(error),
                }
            });
            at += 1;
            continue;
        }
        // A sign chart, its solution line, or a rational-function
        // claim is judged against this box's stated inequality or
        // given function before any other lane sees the line.
        if !over_budget(line) && signs.claims_at(at, line) {
            out[at] = Some(match signs.check(line) {
                Ok(MethodCheck::Right) => LineState::Proven,
                Ok(MethodCheck::Wrong { evidence }) => LineState::Wrong {
                    counterexample: Counterexample::integral(evidence),
                },
                Err(error) => LineState::Unsupported(error),
            });
            at += 1;
            continue;
        }
        if is_given_claim(line)
            && !quantities.owns(at)
            && !claims(at, line)
            && !defines(at)
            && !is_series_claim(line)
            && (!is_discrete_claim(line) || givens.claims_line(line))
            && !is_polar_relation_line(line)
            && !is_integral_claim(line)
        {
            out[at] = Some(if over_budget(line) {
                LineState::Unsupported(StepError::Overflow)
            } else {
                match givens.check(line) {
                    Ok(Step::Right) => LineState::Given,
                    Ok(Step::Wrong { counterexample }) => match counterexample.true_elsewhere() {
                        Some(evidence) => LineState::TrigDomainOnly { evidence },
                        None => LineState::Wrong { counterexample },
                    },
                    Ok(Step::Unsupported(error)) | Err(error) => LineState::Unsupported(error),
                }
            });
            at += 1;
            continue;
        }
        // A listed sequence start is context for its own box, not a graded
        // claim. A second, different list is grey where it is written.
        if sequences.is_list(at) {
            out[at] = if over_budget(paras[at]) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                sequences.list_error(at).map(LineState::Unsupported)
            };
            at += 1;
            continue;
        }
        // An nth-term claim is self-contained against this box's stated
        // sequence, exactly like a givens claim: it neither supplies nor
        // breaks the algebra chain around it. A stated term or parameter
        // line no other line decides stays unmarked context.
        if is_sequence_claim(line)
            && sequences.claims_line(at)
            && !is_series_claim(line)
            && !is_discrete_claim(line)
            && !is_polar_relation_line(line)
            && !implicit_assignment(at)
        {
            out[at] = if over_budget(line) {
                Some(LineState::Unsupported(StepError::Overflow))
            } else {
                match sequences.check_at(at, line) {
                    Ok(SequenceVerdict::Right { name }) => {
                        Some(LineState::Series {
                            result: SeriesResult::NthTerm { name },
                        })
                    }
                    Ok(SequenceVerdict::Wrong { evidence, .. }) => {
                        Some(LineState::Wrong {
                            counterexample: crate::math::Counterexample::series(evidence),
                        })
                    }
                    Ok(SequenceVerdict::Context) => None,
                    Err(error) => Some(LineState::Unsupported(error)),
                }
            };
            at += 1;
            continue;
        }
        let edge = |i: usize| {
            relation(paras[i])
                || defines(i)
                || claims(i, paras[i].trim())
        };
        if !edge(at) {
            at += 1;
            continue;
        }
        // A data declaration rides along inside a run so the derivation
        // checker sees the whole box context; prose still breaks the run.
        // Non-set discrete claims are relations here, exactly like limit and
        // derivative lines, so the derivation checker judges them on their
        // own without breaking the algebra chain around them.
        let end = (at..paras.len())
            .find(|&i| {
                let p = paras[i].trim();
                !transparent(i)
                    && ((i > at && follows_sum(i))
                        || (!edge(i) && !stats.is_declaration(i) && !domain_line(i))
                        || givens.is_definition(i)
                        || triangles.is_given_line(i)
                        || triangles.claims_line(paras[i].trim())
                        || signs.claims_line(paras[i].trim())
                        || discrete.is_definition(i)
                        || probs.is_model(i)
                        || sequences.is_list(i)
                        || (probs.claims_line(p)
                            && (probs.has_model_for_line(p) || !givens.claims_line(p)))
                        || (is_given_claim(p)
                            && !claims(i, p)
                            && !defines(i)
                            && !is_series_claim(p)
                            && (!is_discrete_claim(p) || givens.claims_line(p))
                            && !is_polar_relation_line(p)
                            && !is_integral_claim(p))
                        || (is_sequence_claim(p)
                            && sequences.claims_line(i)
                            && !is_series_claim(p)
                            && !is_discrete_claim(p)
                            && !is_polar_relation_line(p)
                            && !implicit_assignment(i)))
            })
            .unwrap_or(paras.len());
        let group: Vec<usize> = (at..end).filter(|&i| !transparent(i)).collect();
        if group.is_empty() {
            at = end.max(at + 1);
            continue;
        }
        // One equation is a premise, not a step; leave it and lone graph
        // equations unmarked. A lone limit, derivative, application,
        // integral, division, trigonometric claim, bounded trigonometric
        // equation, descriptive-statistics claim or discrete claim is
        // complete, so it is checked on its own. A lone over-budget relation
        // is grey too.
        if group.len() > 1
            || crate::math::is_limit(paras[group[0]])
            || is_derivative(paras[group[0]])
            || is_application_claim(paras[group[0]])
            || is_integral_claim(paras[group[0]])
            || is_worded_integral_claim(paras[group[0]])
            || is_method_claim(paras[group[0]])
            || is_multivar_claim(paras[group[0]])
            || is_vector_claim(paras[group[0]])
            || is_matrix_claim(paras[group[0]])
            || is_coord_value_claim(paras[group[0]])
            || is_division_claim(paras[group[0]])
            || is_series_claim(paras[group[0]])
            || is_stats_claim(paras[group[0]])
            || is_unit_claim(paras[group[0]])
            || is_percent_claim(paras[group[0]])
            || is_trig_claim(paras[group[0]])
            || is_bounded_trig_equation(paras[group[0]])
            || is_radical_claim(paras[group[0]])
            || is_constant_claim(paras[group[0]])
            || is_complex_claim(paras[group[0]])
            || is_mat172_claim(paras[group[0]])
            || is_discrete_claim(paras[group[0]])
            || crate::math::is_chain_claim(paras[group[0]])
            || claims(group[0], paras[group[0]].trim())
            || over_budget(paras[group[0]])
        {
            let mut lines: Vec<&str> = group.iter().map(|&i| written[i].trim()).collect();
            // A scoped statistics claim reads its list from the whole box,
            // so carry every declaration of the box in the same call. They
            // ride at the end, where the scope scan still sees them, and
            // their states are dropped again below.
            let segment_len = lines.len();
            if group.iter().any(|&i| is_stats_claim(paras[i].trim())) {
                lines.extend(
                    paras
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| stats.is_declaration(*i))
                        .map(|(_, s)| s.trim()),
                );
            }
            // A bare-function claim reads its definition from the whole
            // box, exactly like a statistics list above, as does a
            // worded application claim whose subject may be left out.
            if group.iter().any(|&i| {
                claims(i, paras[i].trim())
                    || defines(i)
                    || domain_line(i)
                    || is_application_claim(paras[i].trim())
            }) {
                lines.extend(
                    paras
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| {
                            (defines(*i) || domain_line(*i)) && !over_budget(paras[*i])
                        })
                        .map(|(_, s)| s.trim()),
                );
            }
            let checked = CHECK_STEPS.with(|cache| check_with_cache_no_quantities(&lines, &mut cache.borrow_mut()));
            for (slot, state) in checked.lines.into_iter().enumerate() {
                if slot >= segment_len {
                    continue;
                }
                let i = group[slot];
                // A declaration inside the run keeps the bare-context
                // state it gets on its own line, not a derivation mark.
                // An over-budget line keeps its `Overflow` grey either way.
                out[i] = if over_budget(paras[i]) {
                    Some(LineState::Unsupported(StepError::Overflow))
                } else if defines(i) && matches!(state, LineState::Premise) {
                    None
                } else if stats.is_declaration(i) {
                    stats.declaration_error(i).map(LineState::Unsupported)
                } else if domain_line(i) {
                    None
                } else {
                    Some(state)
                };
            }
        }
        at = end;
    }
    out
}

/// The laid-out lines of a box, shared while its inputs are unchanged.
pub fn runs(t: &Text, text: &str, size: f32, look: &Look, ticks: u64, room: f32, sums: bool) -> std::rc::Rc<Vec<Run>> {
    let (sb, rb) = (size.to_bits(), room.to_bits());
    let hash = runs_hash(text, sb, rb, ticks, sums, look);
    LAID_OUT.with(|state| {
        let mut state = state.borrow_mut();
        let (cache, order) = &mut *state;
        if let Some((key, laid, _)) = cache.get(&hash) {
            if key.text == text && key.size == sb && key.room == rb && key.ticks == ticks && key.sums == sums && key.look == *look {
                order.touch(&hash);
                return laid.clone();
            }
        }
        let laid = std::rc::Rc::new(runs_inner(t, text, size, look, ticks, room, sums));
        let key = RunsKey { text: text.to_string(), size: sb, room: rb, ticks, sums, look: *look };
        let bytes = laid_bytes(&key, &laid);
        // A layout bigger than the whole budget is used uncached, so one
        // huge text is never pinned verbatim. Otherwise make room by
        // dropping least-recently-used entries one at a time.
        if bytes <= MAX_LAID_BYTES {
            let mut total: usize = cache.values().map(|e| e.2).sum();
            if let Some((_, _, old)) = cache.remove(&hash) {
                total -= old;
                order.remove(&hash);
            }
            while !cache.is_empty() && (cache.len() >= MAX_LAID || total + bytes > MAX_LAID_BYTES) {
                let Some(victim) = order.pop_oldest() else {
                    cache.clear();
                    break;
                };
                if let Some(old) = cache.remove(&victim) {
                    total -= old.2;
                }
            }
            cache.insert(hash, (key, laid.clone(), bytes));
            order.touch(&hash);
        }
        laid
    })
}

/// How tall the rows `runs` would make are together, without checking the
/// text. Sizing a box while typing asks this per keystroke; checking every
/// line again just to add them up lags the keyboard.
pub fn height(t: &Text, text: &str, size: f32, look: &Look, room: f32) -> f32 {
    let face = face(look);
    let room = (room - indent(look, size)).max(size);
    let tall = |para| match t.wrap(face, size, para, room).len() {
        1 => row(set_as_maths(t, para, size, look, room).as_ref(), size).0,
        lines => lines as f32 * size * LEAD,
    };
    text.split('\n').map(tall).sum()
}

fn runs_inner(t: &Text, text: &str, size: f32, look: &Look, ticks: u64, room: f32, sums: bool) -> Vec<Run> {
    let (face, from) = (face(look), indent(look, size));
    let room = (room - from).max(size);
    let states = checks(text);
    let mut out = Vec::new();
    let mut y = 0.0;
    for (k, para) in text.split('\n').enumerate() {
        let lines = t.wrap(face, size, para, room);
        let last = lines.len() - 1;
        for (i, line) in lines.into_iter().enumerate() {
            let w = t.width(face, size, line.trim_end());
            let start = |w: f32| {
                from + match look.side {
                    Side::Left => 0.0,
                    Side::Middle => (room - w) / 2.0,
                    Side::Right => room - w,
                }
            };
            let x = start(w);
            let mark = match look.list {
                _ if i > 0 => Mark::None,
                List::None => Mark::None,
                List::Dots => Mark::Dot,
                List::Numbers => Mark::Number(k + 1),
                List::Checks => Mark::Check(k < 64 && ticks >> k & 1 == 1),
            };
            let sum = if sums && i == last { answer(para) } else { None };
            let para_state = states.get(k).cloned().flatten();
            let state = if i == last { para_state.clone() } else { None };
            let maths = if last == 0 { set_as_maths(t, para, size, look, room) } else { None };
            let (h, base) = row(maths.as_ref(), size);
            let set = maths.map(|(lay, em)| Set { lay: std::rc::Rc::new(lay), em });
            out.push(Run { text: line, x, w, y, h, base, mark, sum, state, para: k, para_state, set });
            y += h;
        }
    }
    out
}

/// Where a caret at a character offset is drawn, in page units.
pub fn caret_spot(t: &Text, text: &str, size: f32, look: &Look, b: &Rect, caret: usize) -> (f32, f32) {
    let runs = runs(t, text, size, look, 0, b.w, false);
    if runs.is_empty() {
        return (b.x, b.y + size * 0.15);
    }
    let (mut rest, mut para, mut local) = (caret.min(text.chars().count()), 0, 0);
    for (i, p) in text.split('\n').enumerate() {
        let n = p.chars().count();
        if rest <= n {
            (para, local) = (i, rest);
            break;
        }
        rest -= n + 1;
        (para, local) = (i + 1, rest);
    }
    let face = face(look);
    let mut last = None;
    let mut remaining = local;
    // Rows are drawn evenly spaced, however tall their maths would be set.
    let top = |n: usize| b.y + n as f32 * size * LEAD + size * 0.15;
    for (n, r) in runs.iter().enumerate() {
        if r.para != para {
            continue;
        }
        last = Some(n);
        let len = r.text.chars().count();
        if remaining <= len {
            let prefix: String = r.text.chars().take(remaining).collect();
            return (b.x + r.x + t.width(face, size, &prefix), top(n));
        }
        remaining -= len;
    }
    if let Some(n) = last {
        let r = &runs[n];
        return (b.x + r.x + t.width(face, size, &r.text), top(n));
    }
    (b.x, b.y + size * 0.15)
}

/// Which checklist line has its box at (x, y).
pub fn check_at(t: &Text, text: &str, size: f32, look: &Look, b: &Rect, x: f32, y: f32) -> Option<usize> {
    if look.list != List::Checks || x < b.x - 12.0 || x > b.x + indent(look, size) {
        return None;
    }
    let runs = runs(t, text, size, look, 0, b.w, false);
    let at = (y >= b.y).then_some(((y - b.y) / (size * LEAD)) as usize)?;
    if !matches!(runs.get(at)?.mark, Mark::Check(_)) {
        return None;
    }
    Some(runs[..at].iter().filter(|r| r.mark != Mark::None).count()).filter(|k| *k < 64)
}

// ---- sums ----

/// Decimals when they come out even, otherwise the fraction.
fn show(v: Rational) -> String {
    let (n, d) = (v.numer(), v.denom());
    let mut scale = 1i128;
    for places in 0..=6usize {
        if scale % d == 0 {
            let Some(v) = n.checked_mul(scale / d) else { break };
            let s = format!("{:0>w$}", v.unsigned_abs(), w = places + 1);
            let (a, b) = s.split_at(s.len() - places);
            let dot = if places > 0 { "." } else { "" };
            return format!("{}{a}{dot}{b}", if v < 0 { "−" } else { "" });
        }
        scale *= 10;
    }
    format!("{}{}/{d}", if n < 0 { "−" } else { "" }, n.unsigned_abs())
}

struct Sum {
    s: Vec<char>,
    at: usize,
    deep: u8,
}

impl Sum {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }
    fn eat(&mut self, any: &str) -> Option<char> {
        let c = self.peek().filter(|c| any.contains(*c))?;
        self.at += 1;
        Some(c)
    }
    fn add(&mut self) -> Option<Rational> {
        self.deep += 1;
        if self.deep > 40 {
            return None;
        }
        let mut v = self.multiply()?;
        while let Some(c) = self.eat("+-−–") {
            let o = self.multiply()?;
            v = v.plus(if c == '+' { o } else { o.negated()? })?;
        }
        self.deep -= 1;
        Some(v)
    }
    fn multiply(&mut self) -> Option<Rational> {
        let mut v = self.sign()?;
        while let Some(c) = self.eat("*×·/÷") {
            let o = self.sign()?;
            v = if "/÷".contains(c) { v.over(o)? } else { v.times(o)? };
        }
        Some(v)
    }
    fn sign(&mut self) -> Option<Rational> {
        // Minus runs and `^` towers recurse here, so they share the
        // parenthesis budget counted in `add`: past it the sum is refused
        // instead of overflowing the stack. Flat `*` and `+` chains loop
        // in `multiply` and `add`, so they never grow this counter.
        self.deep += 1;
        if self.deep > 40 {
            return None;
        }
        let out = self.sign_inner();
        self.deep -= 1;
        out
    }
    fn sign_inner(&mut self) -> Option<Rational> {
        if self.eat("-−–").is_some() {
            let v = self.sign()?;
            return v.negated();
        }
        let v = self.one()?;
        if self.eat("^").is_some() {
            let by = self.sign()?;
            if by.denom() != 1 || by.numer().unsigned_abs() > 64 {
                return None;
            }
            // The checker gives 0^0 no value, so neither does the answer.
            if v.is_zero() && by.is_zero() {
                return None;
            }
            return v.pow(i32::try_from(by.numer()).ok()?);
        }
        if let Some(c) = self.eat("²³") {
            return v.pow(if c == '²' { 2 } else { 3 });
        }
        Some(v)
    }
    fn one(&mut self) -> Option<Rational> {
        if self.eat("(").is_some() {
            let v = self.add()?;
            self.eat(")")?;
            return Some(v);
        }
        let (mut n, mut d, mut seen, mut dot) = (0i128, 1i128, false, false);
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    n = n.checked_mul(10)?.checked_add(c as i128 - '0' as i128)?;
                    if dot {
                        d = d.checked_mul(10)?;
                    }
                    seen = true;
                }
                '.' if !dot => dot = true,
                _ => break,
            }
            self.at += 1;
        }
        let v = if seen { Rational::new(n, d)? } else { return None };
        if !dot {
            if let Some((n, d, end)) = fraction_after_gap(&self.s, self.at) {
                self.at = end;
                return v.plus(Rational::new(i128::from(n), i128::from(d))?);
            }
        }
        Some(v)
    }
}

/// `text` without its spaces, except one kept between two numbers, which
/// would otherwise run together (`2 1/2` is not `21/2`). Digits spaced in
/// threes (`10 000`) are one number, unless a slash follows them or they
/// come after a power (`cos^2 180x`).
pub(crate) fn unspaced(text: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    let mut words = text.split_whitespace().peekable();
    while let Some(word) = words.next() {
        let digits = word.chars().take_while(char::is_ascii_digit).count();
        if digits > 0 && out.last().is_some_and(char::is_ascii_digit) {
            let after = word[digits..].chars().next().or_else(|| words.peek()?.chars().next());
            let power = out.iter().rev().find(|c| !c.is_ascii_digit()) == Some(&'^');
            if digits != 3 || after == Some('/') || power {
                out.push(' ');
            }
        }
        out.extend(word.chars());
    }
    out
}

/// The fraction part of a mixed number, as (over, under, where it ends),
/// when `s[at]` is the gap after its whole part. Only a clean one counts,
/// the same as in read handwriting: `1 200/3` may be 1,200 over 3. Nor is
/// there telling where a power or a denominator ends (`x^2 1/2`, `1/2 1/3`).
pub(crate) fn fraction_after_gap(s: &[char], at: usize) -> Option<(u32, u32, usize)> {
    let mut before = s[..at].iter().rev().skip_while(|c| c.is_ascii_digit()).peekable();
    before.next_if(|c| matches!(c, '-' | '−' | '–'));
    if matches!(before.next(), Some('^' | '/')) {
        return None;
    }
    let number = |from: usize| {
        let digits: String = s.get(from..)?.iter().take_while(|c| c.is_ascii_digit()).collect();
        let v: u32 = digits.parse().ok()?;
        (!digits.starts_with('0')).then_some((v, from + digits.len()))
    };
    let (n, slash) = number(at + 1).filter(|_| s[at] == ' ')?;
    let (d, end) = number(slash + 1).filter(|_| s[slash] == '/')?;
    (n < 100 && n < d && s.get(end) != Some(&'.')).then_some((n, d, end))
}

/// What "12 × 4 =" comes to. None if it isn't all numbers.
pub fn answer(s: &str) -> Option<String> {
    // "1. 5+5 =" is item 1, not a sum starting with 1.5. Anywhere else, a
    // point with a blank after it could end one number or be inside one.
    let s = s.trim();
    let number = crate::live::number_prefix(s).unwrap_or(0);
    // Nobody numbers an item 0, and "5. - 3 =" may be an item or 5 - 3.
    let lone = |c: char| c.is_ascii_digit() || c == '.' || c.is_whitespace();
    let signed = s[number..].trim_end_matches('=').trim_start_matches(['-', '−', '+']);
    if number > 0 && (s.starts_with('0') || signed.chars().all(lone)) {
        return None;
    }
    let s = &s[number..];
    if s.rsplit('=').nth(1)?.trim_end().contains(". ") {
        return None;
    }
    let s = s.strip_suffix('=')?;
    let s = s.rsplit('=').next()?;
    let s = unspaced(s);
    if s.iter().all(|c| c.is_ascii_digit() || *c == '.') {
        return None;
    }
    let mut p = Sum { s, at: 0, deep: 0 };
    let v = p.add()?;
    (p.at == p.s.len()).then(|| show(v))
}

#[cfg(test)]
mod tests {
    use super::{answer, caret_spot, checks, context, equation, ignore_key, height, laid_out_bytes, only_maths, runs, LEAD, MAX_LAID_BYTES};
    use crate::draw::{rect, Text};
    use crate::model::Look;
    use crate::check::LineState;
    use crate::math::{is_equation, Rational, SeriesResult, SeriesVerdict, StepError};

    #[test]
    fn consecutive_equations_get_per_line_states() {
        let states = checks("2x+6=14\n2x=8\nx=5");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert!(matches!(states[2], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn a_partial_solution_set_is_grey_in_a_typed_box() {
        // One true root writes nothing false: grey as incomplete, never
        // red and never green. Completing the set on the next line
        // follows from the proven premise.
        let states = checks("x^2-5x+6=0\nx=2\nx=2 or x=3");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(
            states[1],
            Some(LineState::Unsupported(crate::math::StepError::IncompleteSolutions))
        );
        assert_eq!(states[2], Some(LineState::Proven));
        // A false solution in the set is red in the typed box too.
        let states = checks("x^2-5x+6=0\nx=2 or x=9");
        assert!(matches!(states[1], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn typed_inequalities_join_the_checked_chain() {
        let states = checks("2x+3<7\n2x<4\nx<2\nx<3");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert_eq!(states[2], Some(LineState::Proven));
        assert!(matches!(states[3], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn typed_numeric_rewrites_join_the_chain() {
        let states = checks("1/2 + 1/4 = 3/4\n3/4 = 0.75");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        let states = checks("50% = 1/2\n1/2 = 0.5");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        let states = checks("2:3 = 4:6\n4:6 = 6:9");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
    }

    #[test]
    fn lone_coordinate_claims_are_checked_on_their_own() {
        let states = checks("distance((1, 2), (4, 6)) = 5");
        assert_eq!(states[0], Some(LineState::Proven));
        let states = checks("distance((1, 2), (4, 6)) = 6");
        assert!(matches!(states[0], Some(LineState::Wrong { .. })));
        let states = checks("((1+5)/2, (2+6)/2) = (3, 4)");
        assert_eq!(states[0], Some(LineState::Proven));
        // A circle equation on its own is a premise, never a lone claim.
        let states = checks("(x-1)^2 + (y-2)^2 = 9");
        assert_eq!(states[0], None);
    }

    #[test]
    fn lone_unit_claims_are_checked_on_their_own() {
        let states = checks("100 cm = 1 m");
        assert_eq!(states[0], Some(LineState::Unit));
        let states = checks("100 cm = 2 m");
        assert!(matches!(states[0], Some(LineState::Wrong { .. })));
        let states = checks("2 m * 3 m = 6 m^2");
        assert_eq!(states[0], Some(LineState::Unit));
    }

    #[test]
    fn lone_limit_claims_are_checked_without_editing_an_equation_chain() {
        let states = checks("lim_{x->1} (x^2-1)/(x-1) = 2");
        assert!(matches!(states[0], Some(LineState::Limit { .. })));
        let states = checks("2x+6=14\nlim_{x->1} (x+1) = 2\n2x=8");
        assert_eq!(states[0], Some(LineState::Premise));
        assert!(matches!(states[1], Some(LineState::Limit { .. })));
        assert_eq!(states[2], Some(LineState::Proven));
        // `sin(2x)/x` is decided by the bounded L'Hopital lane, in the
        // typed path as on the derivation path.
        let states = checks("lim_{x->0} sin(2x)/x = 2");
        assert!(matches!(states[0], Some(LineState::Limit { .. })));
        let states = checks("lim_{x->1} (sqrt(x)-1)/(x-1) = 1/2");
        assert!(matches!(states[0], Some(LineState::Limit { .. })));
        let states = checks("lim_{x->1} (sqrt(x)-1)/(x-1) = 1/3");
        assert!(matches!(states[0], Some(LineState::Wrong { .. })));
        let states = checks("lim_{x->0} (e^x-1-x)/x^2 = 1/2");
        assert!(matches!(states[0], Some(LineState::Limit { .. })));
        let states = checks("lim_{x->0} (e^x-1-x)/x^2 = 1");
        assert!(matches!(states[0], Some(LineState::Wrong { .. })));
        // A radical limit the radical lane cannot read is still
        // decided by exact continuity in the typed path too: the
        // value at 1 is `sqrt(2)`, so `= 1` is wrong.
        let states = checks("lim_{x->1} sqrt(x^2+1) = 1");
        assert!(matches!(states[0], Some(LineState::Wrong { .. })));
        assert_eq!(context("2x+6=14\nlim_{x->1} (x+1) = 3", 1), None);
        assert!(!is_equation("lim_{x->1} (x+1) = 2"));
    }

    #[test]
    fn series_terms_with_implicit_products_keep_the_series_lane() {
        // `n(n+1)` is an implicit product in a series term, not a call to a
        // given function named `n`.
        let states = checks("sum_{n=1}^inf 1/(n(n+1)) = 1");
        assert_eq!(
            states[0],
            Some(LineState::Series {
                result: SeriesResult::Series {
                    verdict: SeriesVerdict::ConvergesAbsolutely,
                    sum: Some(Rational::ONE),
                },
            })
        );
    }

    #[test]
    fn typed_identity_rewrites_join_the_checked_chain() {
        let states = checks("(x+1)(x-1)\nx^2-1\nx^2+1");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert!(matches!(states[2], Some(LineState::Wrong { .. })));
        // True but at x = 1, and the lines below still follow on from it.
        let states = checks("(x^2-1)/(x-1)\nx+1\n1+x\nx+2");
        assert_eq!(states[0], Some(LineState::Premise));
        assert!(matches!(states[1], Some(LineState::TrigDomainOnly { .. })));
        assert_eq!(states[2], Some(LineState::Proven));
        assert!(matches!(states[3], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn identity_and_relation_lines_are_not_judged_by_two_lanes() {
        let states = checks("(x+1)(x-1)\nx^2-1=0");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Unsupported(crate::math::StepError::MixedForms)));
    }

    #[test]
    fn rounded_numeric_work_does_not_supply_exact_context() {
        assert_eq!(checks("ln(2) ≈ 0.693"), [Some(LineState::Proven)]);
        let states = checks("1/3 ≈ 0.333\n333/1000 = 0.333");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Unsupported(crate::math::StepError::ApproximateContext)));
    }

    #[test]
    fn typed_nth_term_claims_are_exact_against_the_stated_sequence() {
        // A listed start scopes the claim; the list itself is unmarked.
        let states = checks("2, 5, 8, 11\na_n = 3n - 1\na_n = 3n");
        assert_eq!(states[0], None);
        assert!(matches!(
            states[1],
            Some(LineState::Series {
                result: SeriesResult::NthTerm { .. }
            })
        ));
        assert!(matches!(states[2], Some(LineState::Wrong { .. })));
        // A stated first term and difference scope the claim in any order,
        // and the stating lines stay unmarked context.
        let states = checks("a_1 = 2\nd = 3\na_n = 3n - 1");
        assert_eq!(states[0], None);
        assert_eq!(states[1], None);
        assert!(matches!(
            states[2],
            Some(LineState::Series {
                result: SeriesResult::NthTerm { .. }
            })
        ));
        // A wrong point claim against the list is red at its index.
        let states = checks("2, 5, 8, 11\na_2 = 6");
        assert!(matches!(states[1], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn typed_givens_are_exact_and_scoped_to_their_box() {
        let states = checks(
            "given f(x) = x^2 + 1\n\
             given g(x) = x + 1\n\
             f(2) = 5\n\
             f(3) = 10\n\
             f(2) = 6\n\
             f(g(x)) = x^2 + 2x + 2\n\
             f(g(x)) = x^2 + 1\n\
             f(h(2)) = 5",
        );
        assert_eq!(states[0], None);
        assert_eq!(states[1], None);
        assert_eq!(states[2], Some(LineState::Given));
        assert_eq!(states[3], Some(LineState::Given));
        let Some(LineState::Wrong { counterexample }) = &states[4] else {
            panic!("a wrong function value must be red: {states:?}");
        };
        assert_eq!(
            counterexample.number_pair(),
            Some((Rational::from_int(5), Rational::from_int(6)))
        );
        assert_eq!(states[5], Some(LineState::Given));
        assert!(matches!(states[6], Some(LineState::Wrong { .. })));
        assert_eq!(
            states[7],
            Some(LineState::Unsupported(crate::math::StepError::UnknownGiven))
        );
    }

    #[test]
    fn given_equations_are_grey_rather_than_false_identities() {
        let states = checks("given f(x) = x^2\nf(x) = 5\nf(2) = x\nf(x) = x\nf(x) = x^2");
        for at in 1..=4 {
            assert_eq!(
                states[at],
                Some(LineState::Unsupported(crate::math::StepError::UnsupportedGiven)),
                "an equation or single-call claim must stay grey: {states:?}"
            );
        }
    }

    #[test]
    fn typed_symbolic_function_arithmetic_and_inverses_are_exact() {
        let states = checks(
            "given f(x) = x^2\ngiven g(x) = 2x\ngiven m(x) = 2x + 1, x >= 0\nf(x) + g(x) = x^2 + 2x\nf(x) + g(x) = x^2 + 3x\nm^-1(x) = (x - 1)/2\nm^-1(x) = (x + 1)/2\nf(x) = x^2",
        );
        assert_eq!(states[0], None);
        assert_eq!(states[1], None);
        assert_eq!(states[2], None);
        assert_eq!(states[3], Some(LineState::Given));
        assert!(matches!(states[4], Some(LineState::Wrong { .. })));
        assert_eq!(states[5], Some(LineState::Given));
        assert!(matches!(states[6], Some(LineState::Wrong { .. })));
        // A bare single call is still an equation, not an identity claim.
        assert_eq!(
            states[7],
            Some(LineState::Unsupported(crate::math::StepError::UnsupportedGiven))
        );
    }

    #[test]
    fn a_given_does_not_cross_text_boxes_or_define_a_proposed_answer() {
        let first = checks("given f(x) = x^2\nf(2) = 4");
        assert_eq!(first[0], None);
        assert_eq!(first[1], Some(LineState::Given));

        // The second box has no definition, so its line must stay grey.
        let second = checks("f(2) = 4");
        assert_eq!(
            second[0],
            Some(LineState::Unsupported(crate::math::StepError::UnknownGiven))
        );

        // Definitions may appear after their use in the same box.
        let later = checks("f(2) = 4\ngiven f(x) = x^2");
        assert_eq!(later[0], Some(LineState::Given));

        // Editing a definition recomputes its own dependants; the other box
        // still has no definition and stays grey.
        let changed = checks("given f(x) = x^3\nf(2) = 4");
        assert!(matches!(changed[1], Some(LineState::Wrong { .. })));
        assert_eq!(
            checks("f(2) = 4")[0],
            Some(LineState::Unsupported(crate::math::StepError::UnknownGiven))
        );
    }

    #[test]
    fn conflicting_and_circular_givens_stay_grey() {
        let conflict = checks("given f(x) = x^2\ngiven f(x) = x^3\nf(2) = 4");
        assert_eq!(
            conflict[0],
            Some(LineState::Unsupported(crate::math::StepError::ConflictingGiven))
        );
        assert_eq!(
            conflict[1],
            Some(LineState::Unsupported(crate::math::StepError::ConflictingGiven))
        );
        assert_eq!(
            conflict[2],
            Some(LineState::Unsupported(crate::math::StepError::ConflictingGiven))
        );

        let circular = checks("given f(x) = g(x)\ngiven g(x) = f(x)\nf(2) = 2");
        assert_eq!(
            circular[0],
            Some(LineState::Unsupported(crate::math::StepError::CircularGiven))
        );
        assert_eq!(
            circular[1],
            Some(LineState::Unsupported(crate::math::StepError::CircularGiven))
        );
        assert_eq!(
            circular[2],
            Some(LineState::Unsupported(crate::math::StepError::CircularGiven))
        );

        let malformed = checks("given f = x^2\nf(2) = 4");
        assert_eq!(
            malformed[0],
            Some(LineState::Unsupported(crate::math::StepError::GivenForm))
        );
        assert_eq!(
            malformed[1],
            Some(LineState::Unsupported(crate::math::StepError::UnknownGiven))
        );
    }

    #[test]
    fn prose_and_sums_break_the_typed_chain() {
        let states = checks("2x+6=14\n2x=8\nthe working below\nx=4");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        assert_eq!(states[2], None);
        assert_eq!(states[3], None);
        assert_eq!(checks("12 × 4 =\n2+2="), [None, None]);
        assert_eq!(checks("y = x^2"), [None]);
    }

    #[test]
    fn hints_only_follow_equations() {
        assert!(equation("x=1"));
        assert!(equation("x=1 or x=2"));
        assert!(!equation("x<=1"));
        assert!(!equation("x<1"));
        assert!(!equation("12 × 4 ="));
        assert!(!equation("5! = 120"));
        assert!(!equation("C(5,2) = 10"));
    }

    #[test]
    fn discrete_claims_do_not_break_a_typed_algebra_chain() {
        // A non-set discrete claim flows through the derivation group, so
        // the algebra step after it keeps its proven state.
        let states = checks("2x+6=14\nC(5,2) = 10\n2x=8\nx=4");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Discrete));
        assert_eq!(states[2], Some(LineState::Proven));
        assert_eq!(states[3], Some(LineState::Proven));
        // A set definition is transparent context, not a chain break.
        let states = checks("2x+6=14\nU = {1,2,3}\n2x=8");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], None);
        assert_eq!(states[2], Some(LineState::Proven));
        // A scoped set claim is spliced back without breaking the chain.
        let states = checks("2x+6=14\n{1,2} ∪ {3} = {1,2,3}\n2x=8");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Discrete));
        assert_eq!(states[2], Some(LineState::Proven));
    }

    #[test]
    fn non_discrete_lines_keep_their_main_behaviour() {
        for line in [
            "f'(x) = 2x",
            "2^{x+1} = 8",
            "x^{2} = 4",
            "x^c = 5",
            "A = (1,2)",
            "F'(x) = 2x",
            "P'(x) = 3x^2",
            "(x+1)' = 2x",
            "3! != 7",
        ] {
            assert_eq!(checks(line), vec![None], "{line}");
        }
        // The derivative keeps its mark: `{d}` is not a set literal.
        let states = checks("\\frac{d}{dx}(x^2) = 2x");
        assert!(matches!(states[0], Some(LineState::Derivative { .. })));
        // A second LaTeX brace group is not a set literal either: the
        // `{2}` of `\frac{1}{2}` follows the group `{1}`.
        for line in [
            "\\frac{1}{2}=0.5",
            "\\frac{x}{2}=1",
            "\\frac{1}{x}=2",
            "2 + \\frac{1}{2} = 1.5",
            "\\binom{5}{2}=10",
        ] {
            assert_eq!(checks(line), vec![None], "{line}");
        }
        // An inline statistics list keeps the statistics lane's grey.
        assert_eq!(
            checks("mean of [{}] = 1"),
            vec![Some(LineState::Unsupported(crate::math::StepError::StatsForm))]
        );
    }

    #[test]
    fn hint_context_skips_transparent_discrete_lines() {
        // A wrong algebra line after a discrete claim or a set definition
        // still finds its proven predecessor for a word hint.
        let text = "2x+6=14\nC(5,2) = 10\n2x=9";
        assert_eq!(context(text, 2), Some(("2x+6=14", "2x=9")));
        let text = "2x+6=14\nU = {1,2,3}\n2x=9";
        assert_eq!(context(text, 2), Some(("2x+6=14", "2x=9")));
        // Prose still breaks the scan.
        let text = "2x+6=14\nsome prose\n2x=9";
        assert_eq!(context(text, 2), None);
    }

    #[test]
    fn unsupported_typed_math_is_grey_and_breaks_the_chain() {
        let states = checks("x^0.5=2\nx=2");
        assert!(matches!(states[0], Some(LineState::Unsupported(_))));
        assert_eq!(states[1], Some(LineState::Unsupported(crate::math::StepError::NoContext)));
    }

    #[test]
    fn a_long_typed_line_keeps_its_chain() {
        // A shallow line past the old 2048-byte budget keeps its verdicts
        // and its chain. The deep flat-sum form is refused grey by the
        // parser caps, exactly as in a derivation.
        let algebra = format!("x{}+1500=x+1500", " ".repeat(2100));
        assert!(algebra.len() > 2048 && algebra.len() <= crate::math::MAX_LINE_BYTES);
        let states = checks(&format!("2x+6=14\n{algebra}\nx+1500=x+1500"));
        assert_eq!(states[0], Some(LineState::Premise), "{states:?}");
        assert!(matches!(states[1], Some(LineState::Wrong { .. })), "{states:?}");
        assert!(
            matches!(states[2], Some(LineState::Carried { root: 1, .. })),
            "{states:?}"
        );
        let deep = format!("x{}=x+1500", "+1".repeat(1500));
        assert_eq!(deep.len(), 3008);
        let states = checks(&format!("2x+6=14\n{deep}\nx+1500=x+1500"));
        assert_eq!(
            states,
            vec![
                Some(LineState::Premise),
                Some(LineState::Unsupported(crate::math::StepError::Parse(
                    crate::math::ParseError::TooDeep
                ))),
                Some(LineState::Unsupported(crate::math::StepError::NoContext)),
            ],
            "{states:?}"
        );
    }

    #[test]
    fn an_over_budget_typed_declaration_keeps_the_chain() {
        // A declaration past the byte budget is grey where written, but
        // like any declaration it is context, not a step: the typed box
        // keeps its chain and its statistics claim across it.
        let declaration = format!("data = [2,{}2]", " ".repeat(9000));
        assert!(declaration.len() > crate::math::MAX_LINE_BYTES);
        let states = checks(&format!("2x+6=14\n{declaration}\nmean = 2\n2x=8"));
        assert_eq!(
            states,
            vec![
                Some(LineState::Premise),
                Some(LineState::Unsupported(crate::math::StepError::Overflow)),
                Some(LineState::Stats),
                Some(LineState::Proven),
            ],
            "{states:?}"
        );
    }

    #[test]
    fn over_budget_discrete_lines_are_overflow_grey() {
        // Discrete lines past the byte budget are grey Overflow, never
        // unmarked and never proven from scope. A valid definition and a
        // scoped set claim stay transparent to the chain; a pure discrete
        // claim breaks it, as any over-budget line does.
        let pad = " ".repeat(9000);
        let definition = format!("U = {{1,{pad}2,3}}");
        assert!(definition.len() > crate::math::MAX_LINE_BYTES);
        let states = checks(&format!("2x+6=14\n{definition}\n{{1}}' = {{2,3}}\n2x=8"));
        assert_eq!(
            states,
            vec![
                Some(LineState::Premise),
                Some(LineState::Unsupported(crate::math::StepError::Overflow)),
                Some(LineState::Discrete),
                Some(LineState::Proven),
            ],
            "{states:?}"
        );
        let counting = format!("C(5,2){pad}= 10");
        assert!(counting.len() > crate::math::MAX_LINE_BYTES);
        let states = checks(&format!("2x+6=14\n{counting}\n2x=8"));
        assert_eq!(
            states,
            vec![
                Some(LineState::Premise),
                Some(LineState::Unsupported(crate::math::StepError::Overflow)),
                Some(LineState::Unsupported(crate::math::StepError::NoContext)),
            ],
            "{states:?}"
        );
        assert_eq!(
            checks(&counting)[0],
            Some(LineState::Unsupported(crate::math::StepError::Overflow))
        );
    }

    #[test]
    fn an_over_budget_typed_line_is_overflow_grey_and_keeps_its_neighbours() {
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(|| {
                let long = format!("x{}=x+15000000", "+10000".repeat(1500));
                assert!(long.len() > crate::math::MAX_LINE_BYTES);
                let states = checks(&format!("2x+6=14\n{long}\n2x=8"));
                assert_eq!(states[0], Some(LineState::Premise), "{states:?}");
                assert_eq!(
                    states[1],
                    Some(LineState::Unsupported(crate::math::StepError::Overflow)),
                    "an over-budget line must be grey, never unmarked: {states:?}"
                );
                // The successor loses context, as after any unsupported line.
                assert_eq!(
                    states[2],
                    Some(LineState::Unsupported(crate::math::StepError::NoContext)),
                    "{states:?}"
                );
                // A lone over-budget relation is grey too, not unmarked.
                assert_eq!(
                    checks(&long)[0],
                    Some(LineState::Unsupported(crate::math::StepError::Overflow))
                );
                // An over-budget given claim is grey, never unmarked.
                let given = format!("f(2)=4{}", "+0".repeat(5000));
                let states = checks(&format!("given f(x) = x^2\n{given}"));
                assert_eq!(
                    states[1],
                    Some(LineState::Unsupported(crate::math::StepError::Overflow)),
                    "{states:?}"
                );
            })
            .expect("spawn deep-check thread")
            .join()
            .expect("deep-check thread panicked");
    }

    #[test]
    fn ignore_keys_follow_the_line_and_its_place() {
        let text = "2x+6=14\n2x=8\nx=5";
        let key = ignore_key(text, 2).unwrap();
        assert_eq!(ignore_key(text, 2), Some(key));
        assert_ne!(ignore_key(text, 1), Some(key));
        assert_ne!(ignore_key("2x+6=14\n2x=8\nx=4", 2), Some(key));
    }

    #[test]
    fn typed_probability_models_are_scoped_to_their_box() {
        let states = checks(
            "X ~ Binomial(10, 1/2)\n\
             E[X] = np\n\
             Var(X) = 5/2\n\
             P(X = 2) = 45/1024\n\
             P(X = 2) = 1/2\n\
             P(X >= 1) = 1 - P(X = 0)",
        );
        assert_eq!(states[0], None);
        assert_eq!(states[1], Some(LineState::Probability));
        assert_eq!(states[2], Some(LineState::Probability));
        assert_eq!(states[3], Some(LineState::Probability));
        let Some(LineState::Wrong { counterexample }) = &states[4] else {
            panic!("a wrong probability must be red: {states:?}");
        };
        assert_eq!(
            counterexample.probability_evidence(),
            Some(&crate::math::ProbabilityEvidence::Values {
                actual: Rational::new(45, 1024).unwrap(),
                claimed: Rational::new(1, 2).unwrap(),
            })
        );
        assert_eq!(states[5], Some(LineState::Probability));

        // The model does not cross into another box.
        let other = checks("E[X] = 5");
        assert_eq!(
            other[0],
            Some(LineState::Unsupported(crate::math::StepError::UnknownProbability))
        );

        // Conflicting models in the box leave dependent claims grey.
        let conflict = checks("X ~ Binomial(10, 1/2)\nX ~ Binomial(10, 1/3)\nE[X] = 5");
        assert_eq!(
            conflict[0],
            Some(LineState::Unsupported(crate::math::StepError::ConflictingProbability))
        );
        assert_eq!(
            conflict[2],
            Some(LineState::Unsupported(crate::math::StepError::ConflictingProbability))
        );

        // Probability lines are their own lane, like givens: they do not
        // supply context to the algebra chain around them.
        let mixed = checks("2x+6=14\nX ~ Binomial(10, 1/2)\nE[X] = 5\n2x=8");
        assert_eq!(mixed[0], None);
        assert_eq!(mixed[2], Some(LineState::Probability));
        assert_eq!(mixed[3], None);
    }

    #[test]
    fn bare_e_and_p_calls_without_a_model_belong_to_givens() {
        // `E(x)` and `P(x)` as given functions are givens claims, not
        // probability claims, when no model for `x` is declared.
        let states = checks("given E(x) = 5\nE(x) = 5");
        assert_eq!(states[0], None);
        assert_eq!(states[1], Some(LineState::Given));
        let states = checks("given P(x) = 5\nP(x) = 5");
        assert_eq!(states[1], Some(LineState::Given));
        let states = checks("given E(x) = 5\nE(x) = 6");
        assert!(matches!(states[1], Some(LineState::Wrong { .. })));

        // With a model for the variable, `E(X)` is a probability claim.
        let states = checks("X ~ Binomial(10, 1/2)\nE(X) = np");
        assert_eq!(states[1], Some(LineState::Probability));
    }

    #[test]
    fn sums_stay_exact() {
        assert_eq!(answer("12 × 4 =").as_deref(), Some("48"));
        assert_eq!(answer("1 ÷ 3 + 1 ÷ 6 =").as_deref(), Some("0.5"));
        assert_eq!(answer("2^10 =").as_deref(), Some("1024"));
        assert_eq!(answer("2^-3 =").as_deref(), Some("0.125"));
        assert_eq!(answer("1 ÷ 0 ="), None);
        assert_eq!(answer("0^0 ="), None);
    }

    #[test]
    fn a_mixed_number_in_a_sum_keeps_its_whole_part() {
        for (sum, comes_to) in [
            ("2 1/2 =", "2.5"),
            ("2 1/2 + 1 1/2 =", "4"),
            ("3 − 1 1/4 =", "1.75"),
            ("6 ÷ 1 1/2 =", "4"),
            ("-2 1 / 2 =", "−2.5"),
            // Not mixed: no gap, or a number spaced in threes.
            ("21/2 =", "10.5"),
            ("10 000 ÷ 4 =", "2500"),
            ("1 200 + 5 =", "1205"),
        ] {
            assert_eq!(answer(sum).as_deref(), Some(comes_to), "{sum}");
        }
        for unsure in ["1 200/3 =", "2 5/2 =", "2 3 + 1 =", "1.5 1/2 =", "2 1/2.5 =", "2^2 1/2 =", "1/2 1/3 =", "2 1/", "2 1/ ="] {
            assert_eq!(answer(unsure), None, "{unsure}");
        }
    }

    #[test]
    fn laid_out_cache_stays_within_its_byte_budget() {
        let t = Text::default();
        let look = Look::default();
        // 16 layouts: each retains megabytes of run structs, so the
        // 8 MB budget fills within the first few and eviction must run
        // again and again. 120 layouts only re-proved that, slowly.
        for i in 0..16 {
            // Each text is only a few KB, but its 4000 runs retain far more.
            let text = format!("{}\ntail {i}", "\n".repeat(4_000));
            let laid = runs(&t, &text, 20.0, &look, 0, 400.0, false);
            assert!(laid.len() > 4_000);
            assert!(laid_out_bytes() <= MAX_LAID_BYTES, "cache holds {} bytes", laid_out_bytes());
        }
    }

    #[test]
    fn only_lines_of_maths_are_set_as_maths() {
        for maths in ["x=4", "lim_{x->0} sin(x)/x", "d/dx (x^2) =", "dy/dx = 2x", "x = 1 or x = 2", "3*4 =", "int x dx", "sqrt(9)", "pi ≈ 3.14", "(x^2-1)/(x-1)", "x+1", "2x-4"] {
            assert!(only_maths(maths), "{maths}");
        }
        for words in ["", "x", "a", "12/13/2026", "3-4", "see page 4", "speed = distance/time", "I do", "a/b", "then x = 4", "pi", "grade B+", "2+2 people", "4-6 x week"] {
            assert!(!only_maths(words), "{words}");
        }
        let t = Text::default();
        let look = Look::default();
        let laid = runs(&t, "x=4\nint_0^1 (x^2+1)/2 dx = 2/3\nan ordinary line", 20.0, &look, 0, 400.0, false);
        assert!(laid[0].set.is_some() && laid[1].set.is_some() && laid[2].set.is_none());
        assert_eq!((laid[0].h, laid[0].base), (laid[2].h, laid[2].base), "plain maths keeps the lines' spacing");
        assert!(laid[1].h > 1.5 * laid[0].h, "a fraction has the room it needs");
        for r in laid.iter() {
            if let Some(s) = &r.set {
                assert!(s.lay.ascent * s.em <= r.base + 0.01 && s.lay.descent * s.em <= r.h - r.base + 0.01, "{} stays in its row", r.text);
            }
        }
        let bold = Look { bold: true, ..Default::default() };
        assert!(runs(&t, "x=4", 20.0, &bold, 0, 400.0, false)[0].set.is_none(), "there is no bold maths face");
    }

    #[test]
    fn a_box_is_as_tall_as_its_rows() {
        // The typing path sizes boxes with this alone, so it must match a
        // full layout exactly, indents included.
        let t = Text::default();
        let plain = Look::default();
        let numbered = Look { list: crate::model::List::Numbers, ..Default::default() };
        for (text, look, room) in [
            ("", &plain, 400.0),
            ("one line", &plain, 400.0),
            ("a\nb\nc", &plain, 400.0),
            ("aaaaaaaaaa bbbbbbbbbb cccccccccc dddddddddd", &plain, 70.0),
            ("aaaaaaaaaa bbbbbbbbbb cccccccccc dddddddddd", &numbered, 70.0),
            // At this room the indent alone forces the second line.
            ("aaaaaaaaaa bbbbbbbbbb", &numbered, 240.0),
            ("aaaaaaaaaa bbbbbbbbbb cccccccccc dddddddddd", &numbered, 400.0),
            ("2x+6=14\n2x=8\nx=4", &numbered, 90.0),
            ("lim_{x->0} sin(x)/x = 1\nso\nd/dx (x^2/2) = x", &plain, 400.0),
            ("lim_{x->0} sin(x)/x = 1\nso\nd/dx (x^2/2) = x", &numbered, 60.0),
        ] {
            let laid = runs(&t, text, 20.0, look, 0, room, false);
            let (a, b) = (height(&t, text, 20.0, look, room), laid.last().map_or(0.0, |r| r.y + r.h));
            assert!((a - b).abs() < 0.01, "{text:?} room {room}: {a} against {b}");
            assert!(laid.windows(2).all(|w| w[0].y + w[0].h == w[1].y), "rows meet");
        }
    }

    #[test]
    fn the_caret_stands_on_the_line_as_drawn() {
        let (t, look, b) = (Text::default(), Look::default(), rect(30.0, 100.0, 560.0, 200.0));
        for text in ["1/2x+3=4\n1/3x=1/2\nx^2=9\nend", "one\ntwo\nthree\nend"] {
            for (row, _) in text.split('\n').enumerate() {
                let end = text.split('\n').take(row + 1).map(|p| p.chars().count() + 1).sum::<usize>() - 1;
                let (_, y) = caret_spot(&t, text, 20.0, &look, &b, end);
                assert!((y - (100.0 + row as f32 * 20.0 * LEAD + 3.0)).abs() < 0.01, "{text:?} row {row}: {y}");
            }
        }
    }

    #[test]
    fn an_item_number_is_not_part_of_its_sum() {
        for (sum, comes_to) in [
            ("1. 5+5=", "10"),
            ("2. 12 × 4 =", "48"),
            ("3)  7-2 =", "5"),
            ("4. -5+3=", "−2"),
            ("5. 1.5+5=", "6.5"),
            // No blank, no item number.
            ("1.5+5=", "6.5"),
        ] {
            assert_eq!(answer(sum).as_deref(), Some(comes_to), "{sum}");
        }
        for unsure in ["1. 5=", "104. 5+5=", "2+3. 5=", "1. 2. 5+5=", "5. - 3 =", "0. 5+1="] {
            assert_eq!(answer(unsure), None, "{unsure}");
        }
    }

    #[test]
    fn an_oversized_layout_is_used_but_not_pinned() {
        let t = Text::default();
        let look = Look::default();
        // Enough empty lines that the retained runs alone pass the budget.
        let text = format!("{}\nend", "\n".repeat(60_000));
        let laid = runs(&t, &text, 20.0, &look, 0, 400.0, false);
        assert!(laid.len() > 60_000, "the layout itself still works");
        assert_eq!(laid_out_bytes(), 0, "a layout over the budget is never retained");
    }

    #[test]
    fn deep_sign_runs_and_power_towers_are_refused() {
        // Minus runs and `^` towers recurse in `sign`; past the shared
        // depth budget the sum is refused, never a stack overflow.
        let minuses = format!("{}1=", "-".repeat(30_000));
        assert_eq!(answer(&minuses), None);
        let tower = format!("1{}=", "^1".repeat(30_000));
        assert_eq!(answer(&tower), None);
        // Short runs and towers still compute.
        assert_eq!(answer("--1=").as_deref(), Some("1"));
        assert_eq!(answer("-2^2=").as_deref(), Some("−4"));
        assert_eq!(answer("2^3^2=").as_deref(), Some("512"));
    }

    #[test]
    fn named_quantities_take_exact_values_from_earlier_lines() {
        let states = checks("A=pi*r^2\nr=3\nA=9*pi");
        assert_eq!(states[0], None);
        assert_eq!(states[1], None);
        assert_eq!(states[2], Some(LineState::Proven));

        let states = checks("A=pi*r^2\nr=3\nA=18*pi");
        assert!(matches!(states[2], Some(LineState::Wrong { .. })));

        // `C` is a quantity name here, not a counting call.
        let states = checks("C=2*pi*r\nr=3\nC=6*pi");
        assert_eq!(states[2], Some(LineState::Proven));
        let states = checks("P=2*pi*r\nr=3\nP=6*pi");
        assert_eq!(states[2], Some(LineState::Proven));

        let states = checks("V=l*w*h\nl=2\nw=3\nh=4\nV=24");
        assert_eq!(states[4], Some(LineState::Proven));
        let states = checks("V=l*w*h\nl=2\nw=3\nh=4\nV=25");
        assert!(matches!(states[4], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn named_quantities_refuse_two_unknowns_and_conflicting_values() {
        let states = checks("V=l*w*h\nl=2\nV=24");
        assert_eq!(
            states[2],
            Some(LineState::Unsupported(StepError::UnresolvedQuantity))
        );

        let states = checks("r=3\nr=4\nA=pi*r^2\nA=9*pi");
        assert_eq!(
            states[0],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        assert_eq!(
            states[1],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        assert_eq!(
            states[3],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        // A bare `r = 3` can be sequence context, but a second value for `r`
        // is a quantity conflict.
        let states = checks("r=3\nr=4");
        assert!(matches!(
            states[0],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        ));
        assert!(matches!(
            states[1],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        ));
    }

    #[test]
    fn an_algebra_unknown_is_not_a_quantity() {
        let states = checks("a^2 + 3^2 = 5^2\na = 4");
        assert_eq!(
            states[1],
            Some(LineState::Unsupported(StepError::IncompleteSolutions))
        );
    }

    #[test]
    fn named_quantities_refuse_other_meanings() {
        // A unit, an algebra body or a function body gives the name another
        // meaning, so no later formula claim can use an earlier scalar value.
        for text in [
            "r=3 m\nm=2\nA=pi*r^2\nA=36*pi",
            "r=3m\nm=2\nA=pi*r^2\nA=36*pi",
            "r=3 m/s\nm=2\nA=pi*r^2\nA=36*pi",
            "A=2x+1\nA=pi*r^2\nr=3\nA=9*pi",
            "A=(x+1)^2\nA=pi*r^2\nr=3\nA=9*pi",
            "A=exp(2)\nA=pi*r^2\nr=3\nA=9*pi",
            "A=log(2)\nA=pi*r^2\nr=3\nA=9*pi",
            "A=sqrt(2)\nA=pi*r^2\nr=3\nA=9*pi",
            "A=2x+1 m\nA=pi*r^2\nr=3\nA=9*pi",
            "A=2 m x\nA=pi*r^2\nr=3\nA=9*pi",
            "A=2 m log(2)\nA=pi*r^2\nr=3\nA=9*pi",
            "A=1/0\nA=pi*r^2\nr=3\nA=9*pi",
        ] {
            let states = checks(text);
            assert!(
                states
                    .iter()
                    .all(|state| !matches!(state, Some(LineState::Proven | LineState::Wrong { .. }))),
                "{text:?} => {states:?}"
            );
        }
        // A unit-shaped line is not a red quantity claim.
        let states = checks("m=2\n2 m=10");
        assert!(!matches!(states[1], Some(LineState::Wrong { .. })));
    }

    #[test]
    fn named_quantities_leave_structured_lanes_alone() {
        // A counting call with C keeps the discrete lane.
        let states = checks("C(5,2) = 10");
        assert_eq!(states[0], Some(LineState::Discrete));
        // A coordinate point with A keeps the coordinate lane.
        let states = checks("A = (1, 2)");
        assert_eq!(states[0], None);
        // A system in x and y is unchanged.
        let states = checks("x+y=3 and x-y=1\nx=2 and y=1");
        assert_eq!(states[0], Some(LineState::Premise));
        assert_eq!(states[1], Some(LineState::Proven));
        // A coordinate value claim is still proven on its own.
        let states = checks("r=3\ndistance((1, 2), (4, 6)) = 5");
        assert_eq!(states[1], Some(LineState::Proven));
        // Structured lines keep their lanes even when a quantity box is
        // active and its value line exists.
        let states = checks("A=pi*r^2\nr=3\nA=9*pi\n1 m = 1 m");
        assert_eq!(states[3], Some(LineState::Unit));
        let states = checks("A=pi*r^2\nr=3\nA=9*pi\nC(5,2) = 10");
        assert_eq!(states[3], Some(LineState::Discrete));
        let states = checks("A=pi*r^2\nr=3\nA=9*pi\ndistance((1, 2), (4, 6)) = 5");
        assert_eq!(states[3], Some(LineState::Proven));
        let states = checks(
            "A=pi*r^2\nr=3\nA=9*pi\nx+y=3 and x-y=1\nx=2 and y=1",
        );
        assert_eq!(states[3], Some(LineState::Premise));
        assert_eq!(states[4], Some(LineState::Proven));
        // A C/P system is unchanged: this lane reads neither line.
        let states = checks("C+P=5 and C-P=1\nC=3 and P=2");
        assert_eq!(states[0], None);
        assert_eq!(states[1], None);
    }

    #[test]
    fn a_given_scalar_value_supplies_quantity_context() {
        let states = checks("given r = 3\nA=pi*r^2\nA=9*pi");
        assert_eq!(states[0], None);
        assert_eq!(states[2], Some(LineState::Proven));
    }

    #[test]
    fn a_quantity_claim_never_supplies_an_algebra_hint() {
        let text = "2x=4\nA=pi*r^2\nr=3\nA=9*pi\n2x=5";
        assert_eq!(context(text, 4), Some(("2x=4", "2x=5")));
    }

    #[test]
    fn a_given_after_a_formula_is_a_definition_conflict() {
        let states = checks("A=pi*r^2\nr=3\ngiven A=18*pi\nA=9*pi");
        assert_eq!(
            states[2],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        assert_eq!(
            states[3],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        let states = checks("r=3\ngiven r=4\nA=pi*r^2\nA=9*pi");
        assert_eq!(
            states[0],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        assert_eq!(
            states[1],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
        assert_eq!(
            states[3],
            Some(LineState::Unsupported(StepError::ConflictingQuantity))
        );
    }

    #[test]
    fn a_structured_name_is_not_a_scalar_quantity() {
        for text in [
            "U={1,2,3}\nr=3\nU=pi*r^2\nU=9*pi",
            "given A(x)=x^2\nr=3\nA=pi*r^2\nA=9*pi",
            "B ~ Bernoulli(1/3)\nr=3\nB=pi*r^2\nB=9*pi",
        ] {
            let states = checks(text);
            assert!(
                !matches!(states[2], Some(LineState::Proven | LineState::Wrong { .. })),
                "{text:?}"
            );
            assert!(
                !matches!(states[3], Some(LineState::Proven | LineState::Wrong { .. })),
                "{text:?}"
            );
        }
    }

    #[test]
    fn typed_domain_only_trig_identities_are_yellow() {
        // A domain-only rewrite is yellow in a typed box too, in both the
        // one-angle and two-angle lanes; its false twin stays red.
        assert!(matches!(
            checks("tan(x)cos(x) = sin(x)")[0],
            Some(LineState::TrigDomainOnly { .. })
        ));
        assert!(matches!(
            checks("tan(x+y) = (tan(x)+tan(y))/(1-tan(x)tan(y))")[0],
            Some(LineState::TrigDomainOnly { .. })
        ));
        assert!(matches!(
            checks("tan(x)cos(x) = cos(x)")[0],
            Some(LineState::Wrong { .. })
        ));
    }

    #[test]
    fn given_c_and_p_take_precedence_over_discrete_and_unmodeled_probability() {
        let c_right = checks("given C(x, y) = x + y\nC(2, 3) = 5");
        assert_eq!(c_right[0], None);
        assert_eq!(c_right[1], Some(LineState::Given));
        let c_wrong = checks("given C(x, y) = x + y\nC(2, 3) = 0");
        assert!(matches!(c_wrong[1], Some(LineState::Wrong { .. })));

        let p_right = checks("given P(x, y) = x + y\nP(5, 2) = 7");
        assert_eq!(p_right[1], Some(LineState::Given));
        let p_wrong = checks("given P(x, y) = x + y\nP(5, 2) = 20");
        assert!(matches!(p_wrong[1], Some(LineState::Wrong { .. })));

        let p_one = checks("given P(x) = 2x + 1\nP(5) = 11\nP(x) + P(x) = 4x + 2");
        assert_eq!(p_one[0], None);
        assert_eq!(p_one[1], Some(LineState::Given));
        assert_eq!(p_one[2], Some(LineState::Given));
    }
}
