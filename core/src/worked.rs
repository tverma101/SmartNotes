//! The rest of a question, worked out: every step from the last checked
//! line to the answer, each with the few words that say what was done.
//!
//! A plan is only a suggestion until the checker has read it. The steps are
//! set under the writer's own lines and the whole page is checked; unless
//! every step comes back plainly right there is no plan, and nothing is
//! shown. Nothing here can change a verdict.

mod algebra;
mod asked;
mod derivative;
mod explog;
mod gather;
mod implicit;
mod integral;
pub(crate) use self::integral::antiderivative;
mod limit;
mod root;

use crate::check::{check, LineState};
use crate::math::{Rational, StepError};

const MAX_BYTES: usize = 400;
const MAX_LINES: usize = 40;
/// The longest plan worth showing. A question that needs more is not one to
/// be unfolded between two lines of a page.
pub const MAX_STEPS: usize = 14;

/// One step of a worked answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// The line as a writer would put it under the one before.
    pub line: String,
    /// What was done to get here, as a short sentence.
    pub why: String,
}

impl Step {
    pub(crate) fn new(line: impl Into<String>, why: impl Into<String>) -> Step {
        Step { line: line.into(), why: why.into() }
    }
}

/// One kind of question. Given the page, and the wrong line standing where
/// the next step belongs if there is one, the steps to the answer.
type Lane = fn(&[&str], Option<&str>) -> Option<Vec<Step>>;

const LANES: [Lane; 6] = [limit::plan, integral::plan, implicit::plan, derivative::plan, asked::plan, algebra::plan];

/// Every step from the last line of `page` to the answer, in order. Empty
/// when the page is already answered, when the question is not one this
/// works out, or when the checker does not prove every step.
pub fn rest(page: &[&str]) -> Vec<Step> {
    toward(page, None)
}

/// The steps that should have followed `page`, where `wrong` was written.
/// What was attempted can say what is asked: `f'(x) = ...` under a function.
pub fn instead(page: &[&str], wrong: &str) -> Vec<Step> {
    toward(page, Some(wrong))
}

fn toward(page: &[&str], wrong: Option<&str>) -> Vec<Step> {
    let Some(last) = page.last() else { return Vec::new() };
    if last.trim().is_empty() || page.len() > MAX_LINES || page.iter().any(|line| line.len() > MAX_BYTES) {
        return Vec::new();
    }
    LANES.iter().find_map(|lane| lane(page, wrong).map(tidied).filter(|steps| holds(page, steps))).unwrap_or_default()
}

/// What was done between two right lines, when it is one plain move.
pub fn why(previous: &str, line: &str) -> Option<String> {
    algebra::why(previous, line)
}

/// A step that says the line above again is no step.
fn tidied(steps: Vec<Step>) -> Vec<Step> {
    let mut kept: Vec<Step> = Vec::with_capacity(steps.len());
    for step in steps {
        if kept.last().is_none_or(|last| crate::insight::norm(&last.line) != crate::insight::norm(&step.line)) {
            kept.push(step);
        }
    }
    kept
}

/// Order two fractions without multiplying out an overflowing cross product.
pub(super) fn cmp_rat(a: Rational, b: Rational) -> std::cmp::Ordering {
    match (a.numer().checked_mul(b.denom()), b.numer().checked_mul(a.denom())) {
        (Some(left), Some(right)) => left.cmp(&right),
        _ => (a.numer() as f64 / a.denom() as f64).total_cmp(&(b.numer() as f64 / b.denom() as f64)),
    }
}

/// Whether the page goes on through every step, each plainly right.
fn holds(page: &[&str], steps: &[Step]) -> bool {
    if steps.is_empty() || steps.len() > MAX_STEPS || steps.iter().any(|s| s.line.len() > MAX_BYTES) {
        return false;
    }
    let mut whole = page.to_vec();
    whole.extend(steps.iter().map(|s| s.line.as_str()));
    let states = check(&whole).lines;
    states.len() == whole.len() && settled(&states[page.len()..], steps)
}

/// What a step that divides by something says after naming it, when the
/// line is only right where that is not zero.
pub(crate) const WHERE_NOT_ZERO: &str = ", where that is not 0.";

/// What a step that squares both sides, or clears a root from below, says
/// after naming it when more may solve the new line.
pub(crate) const MAY_ADD: &str = ", which can add answers.";

/// Whether every step may be shown. After both sides are squared the lines
/// may carry an answer too many, as that step says, until it is thrown out.
pub(crate) fn settled(states: &[LineState], steps: &[Step]) -> bool {
    let mut squared = false;
    for (state, step) in states.iter().zip(steps) {
        squared |= step.why.ends_with(MAY_ADD);
        if !allowed(state, step) && !(squared && matches!(state, LineState::Unsupported(StepError::ExtraSolutions))) {
            return false;
        }
    }
    states.last().is_none_or(|last| !matches!(last, LineState::Unsupported(_)))
}

/// A step may be shown when it is plainly right, or when it is right
/// wherever both sides mean something and says so itself.
pub(crate) fn allowed(state: &LineState, step: &Step) -> bool {
    plainly_right(state) || matches!(state, LineState::ImplicitDomainOnly { .. }) && step.why.ends_with(WHERE_NOT_ZERO)
}

/// Said plainly right: not context, not a guess, not right only in places.
pub(crate) fn plainly_right(state: &LineState) -> bool {
    !matches!(
        state,
        LineState::Premise
            | LineState::Wrong { .. }
            | LineState::Carried { .. }
            | LineState::Unsupported(_)
            | LineState::TrigDomainOnly { .. }
            | LineState::ImplicitDomainOnly { .. }
    )
}
