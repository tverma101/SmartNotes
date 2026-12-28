//! A private, on-device history of checked lines, and what it adds up to.
//!
//! An event is one line reaching a decided state in a real question:
//! proven right or proven wrong. Premise, carried and unsure lines are
//! never evidence. An event holds no ink, no transcript, no note name and
//! no explanation text, only a hashed note number, a step key, a line
//! fingerprint and the verdict facts below.
use crate::app::App;
use crate::check::LineState;
use crate::concepts::Concept;
use crate::math::{
    is_application_claim, is_complex_claim, is_coord_claim, is_coord_formula,
    is_coord_value_claim, is_derivative, is_discrete_claim, is_discrete_set_claim,
    is_given_claim, is_improper_claim, is_integral_claim, is_limit,
    is_matrix_claim, is_method_claim, is_multivar_claim, is_probability_claim,
    is_relation, is_series_claim, is_stats_claim, is_taylor_claim, is_trig_claim,
    is_unit_claim, is_vector_claim, Expr, Polynomial,
};
use crate::model::Body;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::{fs, io};

pub const FILE: &str = "progress.json";
const VERSION: u8 = 1;
/// The most events kept; the oldest are dropped.
pub const MAX_EVENTS: usize = 5000;
/// A topic needs at least this many events before a score is shown.
pub const MIN_EVIDENCE: usize = 3;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Event {
    /// Seconds since the Unix epoch.
    pub time: u64,
    pub topic: Concept,
    pub right: bool,
    /// Right with no earlier scored attempt at the same step.
    pub first_try: bool,
    /// A hint, answer or explanation was opened on the line first.
    pub help: bool,
    /// Note (hashed), question, line fingerprint and verdict.
    pub key: u64,
    /// Note (hashed), question and line place: attempts at one step share
    /// this even when the line was rewritten between them.
    pub step: u64,
    /// The parts `key` and `step` were built from, kept so a restored note
    /// can move the event to its new note number. Zero in old files.
    #[serde(default)]
    pub note: u64,
    #[serde(default)]
    pub question: u64,
    #[serde(default)]
    pub place: u64,
    #[serde(default)]
    pub finger: u64,
}

impl Event {
    #[allow(clippy::too_many_arguments)]
    fn new(time: u64, topic: Concept, right: bool, first_try: bool, help: bool, note: u64, question: u64, place: u64, finger: u64) -> Self {
        Event {
            time,
            topic,
            right,
            first_try,
            help,
            key: event_key(note, question, finger, right),
            step: step_key(note, question, place),
            note,
            question,
            place,
            finger,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct History {
    pub events: Vec<Event>,
    /// The file on disk could not be read or set aside, so it must not be
    /// written over until it can be read again.
    #[serde(skip)]
    pub held: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TopicSummary {
    pub topic: Concept,
    /// None below [`MIN_EVIDENCE`] events: too little to call a level.
    pub score: Option<f64>,
    pub events: usize,
    /// Seconds since the Unix epoch when the topic was last practised.
    pub last: u64,
}

impl History {
    /// Adds the events of `other` not already here, and says how many.
    /// One event per step and verdict is kept, as when recording.
    pub fn absorb(&mut self, other: History) -> usize {
        let mut keys: HashSet<u64> = self.events.iter().map(|e| e.key).collect();
        let mut steps: HashSet<(u64, bool)> = self.events.iter().map(|e| (e.step, e.right)).collect();
        let before = self.events.len();
        for e in other.events {
            if keys.contains(&e.key) || steps.contains(&(e.step, e.right)) {
                continue;
            }
            keys.insert(e.key);
            steps.insert((e.step, e.right));
            self.events.push(e);
        }
        let added = self.events.len() - before;
        if added > 0 {
            self.events.sort_by_key(|e| (e.time, e.key));
            bound(&mut self.events);
        }
        added
    }
}

impl TopicSummary {
    /// The level in plain words.
    pub fn level(&self) -> &'static str {
        match self.score {
            None => "Not enough yet",
            Some(s) if s >= 0.8 => "Confident",
            Some(s) if s >= 0.6 => "Getting there",
            Some(s) if s >= 0.4 => "Building up",
            Some(_) => "Need practice",
        }
    }
}

fn hash(parts: &[u64]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for part in parts {
        let mut v = *part;
        for _ in 0..8 {
            h ^= v & 0xff;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
            v >>= 8;
        }
        h ^= 0xff;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn hash_text(text: &str) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for b in text.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// The hashed note number events are keyed by. The note number itself is
/// not written to the history file, but this hash is not secret: note
/// numbers are small, so anyone with the file can match a hash to its note.
pub fn note_key(id: crate::model::Id) -> u64 {
    hash(&[0x6e6f_7465, id])
}

fn event_key(note: u64, question: u64, finger: u64, right: bool) -> u64 {
    hash(&[note, question, finger, right as u64])
}

fn step_key(note: u64, place: u64, line: u64) -> u64 {
    hash(&[note, place, line])
}

/// One topic's score from its events, weakest first. Topics with too
/// little evidence come after the scored ones, most practised first.
pub fn summaries(events: &[Event], now: u64) -> Vec<TopicSummary> {
    // A clock moved backwards must not hide recorded work.
    let now = now.max(events.iter().map(|e| e.time).max().unwrap_or(0));
    let mut out: Vec<TopicSummary> = Vec::new();
    for topic in Concept::ALL {
        let mine: Vec<&Event> = events.iter().filter(|e| e.topic == topic).collect();
        if mine.is_empty() {
            continue;
        }
        let last = mine.iter().map(|e| e.time).max().unwrap_or(0);
        let score = if mine.len() < MIN_EVIDENCE {
            None
        } else {
            let (mut num, mut den) = (0.0f64, 0.0f64);
            for e in &mine {
                let age_days = now.saturating_sub(e.time) as f64 / 86400.0;
                let w = 0.5f64.powf(age_days / 30.0);
                let mut s = if !e.right {
                    0.0
                } else if e.first_try {
                    1.0
                } else {
                    0.5
                };
                if e.help {
                    s /= 2.0;
                }
                num += w * s;
                den += w;
            }
            Some(if den > 0.0 { (num / den).clamp(0.0, 1.0) } else { 0.0 })
        };
        out.push(TopicSummary { topic, score, events: mine.len(), last });
    }
    out.sort_by(|a, b| match (a.score, b.score) {
        (Some(x), Some(y)) => x.partial_cmp(&y).unwrap_or(std::cmp::Ordering::Equal).then(b.events.cmp(&a.events)),
        (Some(_), None) => std::cmp::Ordering::Less,
        (None, Some(_)) => std::cmp::Ordering::Greater,
        (None, None) => b.events.cmp(&a.events).then(a.topic.cmp(&b.topic)),
    });
    out
}

/// Keeps the newest [`MAX_EVENTS`] events, by time.
fn bound(events: &mut Vec<Event>) {
    if events.len() > MAX_EVENTS {
        let mut sorted: Vec<Event> = std::mem::take(events);
        sorted.sort_by_key(|e| (e.time, e.key));
        let drop = sorted.len() - MAX_EVENTS;
        sorted.drain(..drop);
        *events = sorted;
    }
}

fn load_from(dir: &Path) -> History {
    let path = dir.join(FILE);
    let bytes = match fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return History::default(),
        // There, but not readable just now (permissions, a busy file): leave
        // it in place and keep saves from writing over it.
        Err(_) => return History { held: true, ..History::default() },
    };
    let version_ok = serde_json::from_slice::<serde_json::Value>(&bytes)
        .ok()
        .and_then(|v| v.get("version").and_then(serde_json::Value::as_u64))
        == Some(VERSION as u64);
    let parsed: Option<History> = if version_ok { serde_json::from_slice(&bytes).ok() } else { None };
    match parsed {
        Some(mut h) => {
            bound(&mut h.events);
            h
        }
        None => {
            // Keep what cannot be read, out of the way, as notes are kept:
            // numbered, so a second bad file never replaces the first.
            if crate::store::set_aside(&path).is_err() {
                return History { held: true, ..History::default() };
            }
            History::default()
        }
    }
}

/// The saved history in `dir`, or empty when there is none. A file that
/// will not open is set aside, never overwritten.
pub fn load(dir: &Path) -> History {
    load_from(dir)
}

fn save_to(dir: &Path, history: &History) -> io::Result<()> {
    let mut value = serde_json::to_value(history).map_err(io::Error::other)?;
    value.as_object_mut().expect("history object").insert("version".into(), VERSION.into());
    let bytes = serde_json::to_vec_pretty(&value).map_err(io::Error::other)?;
    // The same whole-file replacement notes use, so a crash cannot leave
    // half a history.
    let fresh = dir.join(FILE).with_extension("new");
    fs::write(&fresh, bytes)?;
    fs::rename(fresh, dir.join(FILE))
}

/// Writes `history` to `dir` atomically, keeping the newest events.
pub fn save(dir: &Path, history: &mut History) -> io::Result<()> {
    if history.held {
        // Try the held-back file again; save only once it has been read
        // (or set aside), keeping both its events and these.
        let on_disk = load_from(dir);
        if on_disk.held {
            return Err(io::Error::other("progress history not readable; not overwritten"));
        }
        history.held = false;
        history.absorb(on_disk);
    }
    bound(&mut history.events);
    save_to(dir, history)
}

/// Merges the history in `from` into the one in `dir`, without duplicates,
/// and writes the result to `dir`. Returns how many events were new.
pub fn merge(dir: &Path, from: &Path) -> io::Result<usize> {
    merge_remapped(dir, from, &HashMap::new())
}

/// Like [`merge`], but moves events from a backup note's hashed number to
/// the local note number it was restored as.
pub fn merge_remapped(dir: &Path, from: &Path, remap: &HashMap<u64, u64>) -> io::Result<usize> {
    let mut here = load_from(dir);
    if here.held {
        return Err(io::Error::other("progress history not readable; not overwritten"));
    }
    let mut incoming = load_from(from);
    for e in &mut incoming.events {
        if let Some(&note) = remap.get(&e.note) {
            e.note = note;
            e.key = event_key(note, e.question, e.finger, e.right);
            e.step = step_key(note, e.question, e.place);
        }
    }
    let added = here.absorb(incoming);
    save_to(dir, &here)?;
    Ok(added)
}

// ---- topic tagging ----

fn has_trig(e: &Expr) -> bool {
    match e {
        Expr::Sin(_)
        | Expr::Cos(_)
        | Expr::Tan(_)
        | Expr::Sec(_)
        | Expr::Csc(_)
        | Expr::Cot(_)
        | Expr::Asin(_)
        | Expr::Acos(_)
        | Expr::Atan(_) => true,
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        Expr::Neg(a) | Expr::Pow(a, _) | Expr::Sqrt(a) | Expr::Abs(a) | Expr::Angle(a, _) => has_trig(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            has_trig(a) || has_trig(b)
        }
        Expr::Log { base, arg } => has_trig(base) || has_trig(arg),
    }
}

fn has_log(e: &Expr) -> bool {
    match e {
        Expr::Log { .. } => true,
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        Expr::Neg(a)
        | Expr::Pow(a, _)
        | Expr::Sqrt(a)
        | Expr::Abs(a)
        | Expr::Angle(a, _)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => has_log(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            has_log(a) || has_log(b)
        }
    }
}

fn has_exp(e: &Expr) -> bool {
    match e {
        Expr::Exp(_, by) => {
            // A numeric power of a number is arithmetic, not exponents
            // work; a variable exponent (or base) is.
            names_x(by)
        }
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        Expr::Neg(a)
        | Expr::Pow(a, _)
        | Expr::Sqrt(a)
        | Expr::Abs(a)
        | Expr::Angle(a, _)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => has_exp(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => has_exp(a) || has_exp(b),
        Expr::Log { base, arg } => has_exp(base) || has_exp(arg),
    }
}

fn has_sqrt(e: &Expr) -> bool {
    match e {
        Expr::Sqrt(_) => true,
        Expr::Number(_) | Expr::X | Expr::Pi | Expr::E => false,
        Expr::Neg(a)
        | Expr::Pow(a, _)
        | Expr::Abs(a)
        | Expr::Angle(a, _)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => has_sqrt(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Exp(a, b) => {
            has_sqrt(a) || has_sqrt(b)
        }
        Expr::Log { base, arg } => has_sqrt(base) || has_sqrt(arg),
    }
}

fn names_x(e: &Expr) -> bool {
    match e {
        Expr::X => true,
        Expr::Number(_) | Expr::Pi | Expr::E => false,
        Expr::Neg(a)
        | Expr::Pow(a, _)
        | Expr::Sqrt(a)
        | Expr::Abs(a)
        | Expr::Angle(a, _)
        | Expr::Sin(a)
        | Expr::Cos(a)
        | Expr::Tan(a)
        | Expr::Sec(a)
        | Expr::Csc(a)
        | Expr::Cot(a)
        | Expr::Asin(a)
        | Expr::Acos(a)
        | Expr::Atan(a) => names_x(a),
        Expr::Exp(a, b) | Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) => {
            names_x(a) || names_x(b)
        }
        Expr::Log { base, arg } => names_x(base) || names_x(arg),
    }
}

/// A factored form: a product or power of sums, as in `(x+1)(x-1)`.
fn factored(e: &Expr) -> bool {
    match e {
        Expr::Mul(a, b) => {
            matches!(a.as_ref(), Expr::Add(..) | Expr::Sub(..))
                || matches!(b.as_ref(), Expr::Add(..) | Expr::Sub(..))
                || (names_x(a) && names_x(b))
        }
        Expr::Pow(a, by) => *by >= 2 && matches!(a.as_ref(), Expr::Add(..) | Expr::Sub(..)),
        Expr::Neg(a) => factored(a),
        _ => false,
    }
}

/// Sides and operators of a relation, split at its top level only.
fn relation_parts(line: &str) -> Option<(Vec<Expr>, Vec<&'static str>)> {
    const OPS: [&str; 9] = ["<=", ">=", "!=", "≤", "≥", "≠", "<", ">", "="];
    let mut sides = Vec::new();
    let mut ops = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < line.len() {
        let rest = &line[i..];
        let c = rest.chars().next()?;
        if depth == 0 {
            if let Some(op) = OPS.iter().find(|op| rest.starts_with(**op)) {
                sides.push(crate::math::parse(line[start..i].trim()).ok()?);
                ops.push(*op);
                i += op.len();
                start = i;
                continue;
            }
        }
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        i += c.len_utf8();
    }
    sides.push(crate::math::parse(line[start..].trim()).ok()?);
    if ops.is_empty() { None } else { Some((sides, ops)) }
}

fn excluded(line: &str) -> bool {
    is_series_claim(line)
        || is_taylor_claim(line)
        || is_stats_claim(line)
        || is_probability_claim(line)
        || is_discrete_claim(line)
        || is_discrete_set_claim(line)
        || is_matrix_claim(line)
        || is_vector_claim(line)
        || is_complex_claim(line)
        || is_multivar_claim(line)
        || is_improper_claim(line)
}

/// The topic of one decided line, from the checker's own forms. `None`
/// when the topic is not clear, and then no event is recorded. The list
/// stops at Calculus 1: series, statistics, probability, discrete,
/// matrix, complex, multivariable and improper-integral lines get none.
pub fn topic(previous: Option<&str>, line: &str, state: &LineState) -> Option<Concept> {
    match state {
        LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } | LineState::Premise | LineState::Carried { .. } | LineState::Unsupported(_) => return None,
        LineState::Limit { .. } => return Some(Concept::Limits),
        LineState::Derivative { .. } => return Some(Concept::Derivatives),
        LineState::Trig { .. } => return Some(Concept::Trigonometry),
        LineState::Unit => return Some(Concept::Units),
        LineState::Integral { .. } | LineState::Definite | LineState::Area => return Some(Concept::Integrals),
        LineState::Improper { .. } => return None,
        LineState::Series { .. } | LineState::Discrete | LineState::Probability | LineState::Stats | LineState::Given => return None,
        LineState::Application => return Some(Concept::Derivatives),
        LineState::LongDivision => return Some(Concept::Arithmetic),
        LineState::Proven | LineState::Recovered | LineState::Wrong { .. } => {}
    }
    if excluded(line) {
        return None;
    }
    // A wrong self-contained claim names its lane in its evidence.
    if let LineState::Wrong { counterexample } = state {
        if counterexample.limit_pair().is_some() {
            return Some(Concept::Limits);
        }
        if counterexample.derivative_evidence().is_some() {
            return Some(Concept::Derivatives);
        }
        if counterexample.trig_evidence().is_some() {
            return Some(Concept::Trigonometry);
        }
        if counterexample.unit_evidence().is_some() {
            return Some(Concept::Units);
        }
        if let Some(evidence) = counterexample.integral_evidence() {
            return if matches!(evidence, crate::math::IntegralEvidence::Improper(_)) { None } else { Some(Concept::Integrals) };
        }
        if counterexample.application_evidence().is_some() {
            return Some(Concept::Derivatives);
        }
        if counterexample.series_evidence().is_some()
            || counterexample.discrete_evidence().is_some()
            || counterexample.stats_evidence().is_some()
            || counterexample.probability_evidence().is_some()
        {
            return None;
        }
        if counterexample.long_division_evidence().is_some() {
            return Some(Concept::Arithmetic);
        }
        if counterexample.division_evidence().is_some() {
            return Some(Concept::Arithmetic);
        }
    }
    if is_limit(line) {
        return Some(Concept::Limits);
    }
    if is_derivative(line) || is_application_claim(line) {
        return Some(Concept::Derivatives);
    }
    if is_unit_claim(line) {
        return Some(Concept::Units);
    }
    if is_integral_claim(line) {
        return Some(Concept::Integrals);
    }
    if is_coord_value_claim(line) || is_coord_claim(line) || is_coord_formula(line) {
        return Some(Concept::Geometry);
    }
    if is_trig_claim(line) {
        return Some(Concept::Trigonometry);
    }
    if is_method_claim(line) || is_given_claim(line) {
        return None;
    }
    // A system is equations joined with `and`; one line naming another
    // variable is not, by itself, system work.
    let is_system = |text: &str| {
        crate::system::shaped(text) && crate::system::parses(text) && text.contains(" and ")
    };
    if is_system(line) {
        return Some(Concept::Systems);
    }
    if let Some(prev) = previous {
        if is_system(prev) {
            return Some(Concept::Systems);
        }
    }
    // An identity rewrite: expanding or factoring, from the parse trees.
    if !is_relation(line) {
        let Ok(cur) = crate::math::parse(line.trim()) else { return None };
        if has_trig(&cur) {
            return Some(Concept::Trigonometry);
        }
        if has_log(&cur) {
            return Some(Concept::Logarithms);
        }
        if has_exp(&cur) || has_sqrt(&cur) {
            return Some(Concept::Exponents);
        }
        if !names_x(&cur) {
            return match Polynomial::from_expr(&cur) {
                Ok(_) => Some(Concept::Arithmetic),
                Err(_) => None,
            };
        }
        let prev = previous?;
        let Ok(prev) = crate::math::parse(prev.trim()) else { return None };
        if factored(&prev) && !factored(&cur) {
            return Some(Concept::Expanding);
        }
        if !factored(&prev) && factored(&cur) && (factored(&prev) || matches!(prev, Expr::Add(..) | Expr::Sub(..) | Expr::Neg(..))) {
            return Some(Concept::Factoring);
        }
        return None;
    }
    // A relation line: read its sides through the one parser.
    let (sides, ops) = relation_parts(line)?;
    if sides.iter().any(has_trig) {
        return Some(Concept::Trigonometry);
    }
    if sides.iter().any(has_log) {
        return Some(Concept::Logarithms);
    }
    if sides.iter().any(has_exp) {
        return Some(Concept::Exponents);
    }
    let any_x = sides.iter().any(names_x);
    if !ops.iter().all(|op| *op == "=") {
        return Some(Concept::Inequalities);
    }
    if !any_x {
        return Some(Concept::Arithmetic);
    }
    if sides.iter().any(has_sqrt) {
        return Some(Concept::Exponents);
    }
    let mut degree = 0usize;
    for side in &sides {
        match Polynomial::from_expr(side) {
            Ok(p) => {
                // `x` alone is degree 1; a constant side is degree 0.
                let d = if names_x(side) { p.degree().unwrap_or(0) } else { 0 };
                degree = degree.max(d);
            }
            Err(_) => return None,
        }
    }
    match degree {
        1 => Some(Concept::LinearEquations),
        2 => Some(Concept::Quadratics),
        _ => None,
    }
}

// ---- recording ----

impl App {
    /// One decided line, recorded once. `step` names the step's place, so
    /// a later right line at the same step knows an earlier try failed.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_decided(&mut self, note: u64, question: u64, place: u64, finger_text: &str, previous: Option<&str>, line: &str, state: &LineState) {
        if !self.shelf.prefs.progress {
            return;
        }
        let right = match state {
            LineState::Proven
            | LineState::Recovered
            | LineState::Limit { .. }
            | LineState::Derivative { .. }
            | LineState::Trig { .. }
            | LineState::Unit
            | LineState::Application
            | LineState::Integral { .. }
            | LineState::Definite
            | LineState::Improper { .. }
            | LineState::Area
            | LineState::Series { .. }
            | LineState::Discrete
            | LineState::Given
            | LineState::Probability
            | LineState::Stats
            | LineState::LongDivision => true,
            LineState::Wrong { .. } => false,
            LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } | LineState::Premise | LineState::Carried { .. } | LineState::Unsupported(_) => return,
        };
        let step = step_key(note, question, place);
        let Some(topic) = topic(previous, line, state) else {
            // An untopiced attempt still happened: a later right line at
            // this step is not first try.
            self.progress_attempts.insert(step);
            return;
        };
        let finger = hash_text(finger_text);
        let key = event_key(note, question, finger, right);
        let seen_before = self.progress_attempts.contains(&step)
            || self.progress.events.iter().any(|e| e.step == step);
        self.progress_attempts.insert(step);
        // One event per step and verdict: the same line read again, or
        // lightly rewritten with the same verdict, is not new work.
        if self.progress.events.iter().any(|e| e.key == key || (e.step == step && e.right == right)) {
            return;
        }
        let help = self.progress_help.remove(&step);
        let first_try = right && !seen_before;
        self.progress.events.push(Event::new(crate::store::now(), topic, right, first_try, help, note, question, place, finger));
        bound(&mut self.progress.events);
        self.progress_dirty = true;
        self.save_at = Some(self.now + 0.8);
    }

    /// Records a fresh handwritten check of question `q` in note `i`.
    /// Re-checks of the same lines find their keys already recorded.
    pub(crate) fn record_handwritten(&mut self, i: usize, q: usize, texts: &[String]) {
        let note = &self.notes[i];
        if note.demo || note.questions.get(q).is_none_or(|q| !q.alive || q.script.is_some()) {
            return;
        }
        let Some(states) = note.line_states().get(&q).cloned() else { return };
        self.record_lines(i, q as u64, &states, texts);
    }

    fn record_lines(&mut self, i: usize, place: u64, states: &[LineState], texts: &[String]) {
        let note = note_key(self.notes[i].id);
        for (l, (state, text)) in states.iter().zip(texts).enumerate() {
            let previous = if l > 0 { texts.get(l - 1).map(String::as_str) } else { None };
            self.record_decided(note, place, l as u64, text, previous, text, state);
        }
    }

    /// Records the checked paragraphs of a typed box when the box closes.
    /// While the box is open its text is still changing, so nothing here
    /// runs until then.
    pub(crate) fn record_typed(&mut self, i: usize, k: usize, text: &str) {
        let note = &self.notes[i];
        if note.demo {
            return;
        }
        // A typed box inside a scripted demo question is demo work, not
        // the writer's.
        if let Some(item) = note.items().get(k) {
            let centre = [(item.bounds.x + item.bounds.w / 2.0), (item.bounds.y + item.bounds.h / 2.0)];
            if let Some(q) = note.at(centre[0], centre[1]) {
                if note.questions.get(q).is_some_and(|q| q.script.is_some()) {
                    return;
                }
            }
        }
        let note_id = note_key(note.id);
        let states = crate::words::checks(text);
        let paras: Vec<&str> = text.split('\n').collect();
        for (para, state) in states.iter().enumerate() {
            let Some(state) = state else { continue };
            let line = paras.get(para).map_or("", |p| p.trim());
            if line.is_empty() {
                continue;
            }
            // Same step key shape as handwriting, in its own place space.
            let previous = if para > 0 { paras.get(para - 1).map(|p| p.trim()) } else { None };
            self.record_decided(note_id, k as u64 ^ 0x7479_7065, para as u64, line, previous, line, state);
        }
    }

    /// Marks help as opened on one handwritten step.
    pub(crate) fn note_help_handwritten(&mut self, i: usize, q: usize, l: usize) {
        if !self.shelf.prefs.progress {
            return;
        }
        if let Some(note) = self.notes.get(i) {
            if !note.demo {
                let step = step_key(note_key(note.id), q as u64, l as u64);
                self.progress_help.insert(step);
            }
        }
    }

    /// Marks help as opened on one typed paragraph.
    pub(crate) fn note_help_typed(&mut self, i: usize, k: usize, para: usize) {
        if !self.shelf.prefs.progress {
            return;
        }
        if let Some(note) = self.notes.get(i) {
            if !note.demo {
                let step = step_key(note_key(note.id), k as u64 ^ 0x7479_7065, para as u64);
                self.progress_help.insert(step);
            }
        }
    }

    /// Clears the whole history. Notes are not touched.
    pub(crate) fn clear_progress(&mut self) {
        self.progress.events.clear();
        self.progress_attempts.clear();
        self.progress_help.clear();
        self.progress_dirty = true;
        if let Some(dir) = self.store.clone() {
            if self.progress.held || crate::progress::save(&dir, &mut self.progress).is_err() {
                self.save_at = Some(self.now + 10.0);
                self.say("Couldn't clear the progress history");
                return;
            }
            self.progress_dirty = false;
            crate::store::sync_dir(&dir);
        }
        self.save_at = None;
        self.say("Progress history cleared");
    }
}

/// The typed text of a words item, for the close-of-box record.
pub(crate) fn words_text(note: &crate::model::Note, k: usize) -> Option<&str> {
    match &note.items().get(k)?.body {
        Body::Words { text, .. } => Some(text),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::LineState;
    use crate::math::Counterexample;

    fn ev(topic: Concept, time: u64, right: bool, first_try: bool, help: bool, key: u64) -> Event {
        Event { time, topic, right, first_try, help, key, step: key, note: 0, question: 0, place: 0, finger: 0 }
    }

    #[test]
    fn scores_weight_recent_work_more() {
        let day = 86400;
        let now = 100 * day;
        let events = vec![
            ev(Concept::Limits, now - 60 * day, true, true, false, 1),
            ev(Concept::Limits, now, false, false, false, 2),
            ev(Concept::Limits, now, true, true, false, 3),
        ];
        let s = summaries(&events, now);
        assert_eq!(s.len(), 1);
        let score = s[0].score.expect("enough evidence");
        // The 60-day-old right weighs 1/4 of each fresh one.
        assert!((score - (0.25 + 1.0) / 2.25).abs() < 1e-9, "{score}");
        assert_eq!(s[0].level(), "Building up");
    }

    #[test]
    fn help_halves_and_a_second_try_counts_half() {
        let now = 10 * 86400;
        let events = vec![
            ev(Concept::Arithmetic, now, true, true, true, 1),
            ev(Concept::Arithmetic, now, true, false, false, 2),
            ev(Concept::Arithmetic, now, false, false, false, 3),
        ];
        let s = summaries(&events, now);
        assert!((s[0].score.unwrap() - (0.5 + 0.5 + 0.0) / 3.0).abs() < 1e-9);
    }

    #[test]
    fn too_little_evidence_shows_no_score() {
        let events = vec![ev(Concept::Units, 5, true, true, false, 1)];
        let s = summaries(&events, 5);
        assert_eq!(s[0].score, None);
        assert_eq!(s[0].level(), "Not enough yet");
        assert_eq!(s[0].events, 1);
    }

    #[test]
    fn weakest_scored_topic_comes_first() {
        let now = 0;
        let mut events = Vec::new();
        for k in 0..3 {
            events.push(ev(Concept::Derivatives, now, false, false, false, 10 + k));
            events.push(ev(Concept::Limits, now, true, true, false, 20 + k));
        }
        events.push(ev(Concept::Units, now, true, true, false, 30));
        let s = summaries(&events, now);
        assert_eq!(s[0].topic, Concept::Derivatives);
        assert_eq!(s[1].topic, Concept::Limits);
        assert_eq!(s[2].topic, Concept::Units, "unscored evidence last");
    }

    #[test]
    fn a_clock_moved_backwards_hides_nothing() {
        let events = vec![
            ev(Concept::Limits, 1_000_000, true, true, false, 1),
            ev(Concept::Limits, 1_000_000, true, true, false, 2),
            ev(Concept::Limits, 1_000_000, false, false, false, 3),
        ];
        assert!(summaries(&events, 10)[0].score.is_some());
    }

    #[test]
    fn bound_keeps_only_the_newest() {
        let mut events: Vec<Event> = (0..MAX_EVENTS as u64 + 5).map(|t| ev(Concept::Units, t, true, true, false, t)).collect();
        bound(&mut events);
        assert_eq!(events.len(), MAX_EVENTS);
        assert_eq!(events.iter().map(|e| e.time).min(), Some(5));
    }

    #[test]
    fn topics_come_from_the_checkers_own_forms() {
        let proven = LineState::Proven;
        let wrong = LineState::Wrong { counterexample: Counterexample::x(crate::math::Rational::ZERO) };
        assert_eq!(topic(Some("x+1=3"), "x=2", &proven), Some(Concept::LinearEquations));
        assert_eq!(topic(Some("x^2=4"), "x^2-4=0", &proven), Some(Concept::Quadratics));
        assert_eq!(topic(Some("x<5"), "x<3", &proven), Some(Concept::Inequalities));
        assert_eq!(topic(Some("2(x+3)"), "2x+6", &proven), Some(Concept::Expanding));
        assert_eq!(topic(Some("x^2+5x+6"), "(x+2)(x+3)", &proven), Some(Concept::Factoring));
        assert_eq!(topic(Some("2+3=5"), "2+2=4", &proven), Some(Concept::Arithmetic));
        assert_eq!(topic(None, "lim_{x->0} sin(x)/x = 1", &LineState::Limit { value: crate::math::LimitValue::Finite(crate::math::Rational::ONE), continuity: crate::math::Continuity::ContinuousAt(crate::math::Rational::ZERO) }), Some(Concept::Limits));
        assert_eq!(topic(None, "d/dx (x^2) = 2x", &wrong), Some(Concept::Derivatives));
        assert_eq!(topic(None, "2 m = 200 cm", &LineState::Unit), Some(Concept::Units));
        assert_eq!(topic(None, "int x dx = x^2/2", &wrong), Some(Concept::Integrals));
        assert_eq!(topic(Some("x+y=3"), "x=1", &proven), Some(Concept::LinearEquations), "one line from a system is not system work");
        assert_eq!(topic(Some("x+y=3 and x-y=1"), "x=2 and y=1", &proven), Some(Concept::Systems));
        assert_eq!(topic(None, "sin(x)^2+cos(x)^2=1", &LineState::Trig { proof: crate::math::TrigProof::Identity { exclusions: false } }), Some(Concept::Trigonometry));
        assert_eq!(topic(None, "ln(x)=2", &proven), Some(Concept::Logarithms));
        assert_eq!(topic(None, "2^x=8", &proven), Some(Concept::Exponents));
        assert_eq!(topic(None, "sqrt(x)=3", &proven), Some(Concept::Exponents));
    }

    #[test]
    fn out_of_list_and_undecided_lines_have_no_topic() {
        let proven = LineState::Proven;
        assert_eq!(topic(None, "int_1^inf 1/x dx = 0", &LineState::Improper { verdict: crate::math::ImproperVerdict::Diverges }), None);
        assert_eq!(topic(None, "x", &LineState::Premise), None);
        assert_eq!(topic(None, "x=2", &LineState::Carried { root: 0, counterexample: Counterexample::x(crate::math::Rational::ZERO) }), None);
        assert_eq!(topic(None, "x=2", &LineState::Series { result: crate::math::SeriesResult::Series { verdict: crate::math::SeriesVerdict::ConvergesAbsolutely, sum: None } }), None);
        assert_eq!(topic(None, "x=2", &LineState::Discrete), None);
        assert_eq!(topic(None, "x = 2 or x = -2", &proven), None, "a disjunction shape stays unclaimed");
    }

    #[test]
    fn an_old_shelf_without_the_switch_means_on() {
        let old: crate::settings::Prefs = serde_json::from_str("{}").unwrap();
        assert!(old.progress, "history keeping defaults on, as it always was absent");
        let off: crate::settings::Prefs = serde_json::from_str("{\"progress\":false}").unwrap();
        assert!(!off.progress);
    }

    #[test]
    fn save_load_merge_and_set_aside() {
        let dir = std::env::temp_dir().join(format!("smartnotes-progress-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let other = dir.join("other");
        fs::create_dir_all(&other).unwrap();
        let mut h = History { events: vec![ev(Concept::Limits, 10, true, true, false, 7)], ..History::default() };
        save(&dir, &mut h).unwrap();
        let mut h2 = History { events: vec![ev(Concept::Limits, 10, true, true, false, 7), ev(Concept::Units, 20, false, false, false, 8)], ..History::default() };
        save(&other, &mut h2).unwrap();
        assert_eq!(merge(&dir, &other).unwrap(), 1, "the shared event is not duplicated");
        assert_eq!(load(&dir).events.len(), 2);
        assert_eq!(merge(&dir, &other).unwrap(), 0, "merging again adds nothing");
        fs::write(dir.join(FILE), b"not json").unwrap();
        // load() via the public path sets the bad file aside.
        let got = load(&dir);
        assert!(got.events.is_empty());
        assert!(dir.join("progress.unreadable").exists(), "the unreadable file is kept aside");
        assert!(!dir.join(FILE).exists());
        // A second bad file is numbered, never written over the first.
        fs::write(dir.join(FILE), b"also not json").unwrap();
        assert!(load(&dir).events.is_empty());
        assert_eq!(fs::read(dir.join("progress.unreadable")).unwrap(), b"not json");
        assert_eq!(fs::read(dir.join("progress-2.unreadable")).unwrap(), b"also not json");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn absorb_keeps_one_event_per_step_and_verdict() {
        let mut here = History { events: vec![ev(Concept::Limits, 10, true, true, false, 1)], ..History::default() };
        let mut again = ev(Concept::Limits, 20, true, true, false, 2);
        again.step = 1;
        let other = History { events: vec![again.clone()], ..History::default() };
        assert_eq!(here.absorb(other), 0, "same step and verdict under another fingerprint");
        again.right = false;
        assert_eq!(here.absorb(History { events: vec![again], ..History::default() }), 1, "a changed verdict is a new event");
    }

    #[test]
    fn merge_remapped_moves_events_to_the_restored_note() {
        let dir = std::env::temp_dir().join(format!("smartnotes-progress-remap-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let from = dir.join("backup");
        fs::create_dir_all(&from).unwrap();
        let old_note = note_key(41);
        let new_note = note_key(93);
        let (question, place, finger) = (2u64, 1u64, hash_text("x=2"));
        let mut backup = History {
            events: vec![Event::new(10, Concept::LinearEquations, true, true, false, old_note, question, place, finger)],
            ..History::default()
        };
        save(&from, &mut backup).unwrap();
        let mut remap = HashMap::new();
        remap.insert(old_note, new_note);
        assert_eq!(merge_remapped(&dir, &from, &remap).unwrap(), 1);
        let want = Event::new(10, Concept::LinearEquations, true, true, false, new_note, question, place, finger);
        assert_eq!(load(&dir).events, vec![want.clone()]);
        assert_eq!(merge_remapped(&dir, &from, &remap).unwrap(), 0, "restoring again adds nothing");
        let recheck = Event::new(20, Concept::LinearEquations, true, true, false, new_note, question, place, finger);
        let mut after = load(&dir);
        assert_eq!(after.absorb(History { events: vec![recheck], ..History::default() }), 0, "a later check of the restored note is not counted twice");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn handwritten_checks_count_once_and_keep_help_and_first_try() {
        let mut app = App::new(800.0, 600.0, 1.0);
        app.new_note();
        let i = app.notes.len() - 1;
        let wrong = LineState::Wrong { counterexample: Counterexample::x(crate::math::Rational::ZERO) };
        app.record_lines(i, 0, &[wrong], &["x=5".to_string()]);
        assert_eq!(app.progress.events.len(), 1);
        assert!(!app.progress.events[0].right);
        app.note_help_handwritten(i, 0, 0);
        app.record_lines(i, 0, &[LineState::Proven], &["x=2".to_string()]);
        assert_eq!(app.progress.events.len(), 2);
        assert!(app.progress.events[1].right && !app.progress.events[1].first_try && app.progress.events[1].help);
        app.record_lines(i, 0, &[LineState::Proven], &["x=2".to_string()]);
        assert_eq!(app.progress.events.len(), 2, "a recheck of the same line counts once");
        // With the switch off, attempts and help flags leave no trace.
        app.shelf.prefs.progress = false;
        app.note_help_handwritten(i, 0, 1);
        app.record_lines(i, 0, &[LineState::Premise, LineState::Proven], &["x=2".to_string(), "x=4".to_string()]);
        assert_eq!(app.progress.events.len(), 2);
        app.shelf.prefs.progress = true;
        app.record_lines(i, 0, &[LineState::Premise, LineState::Proven], &["x=2".to_string(), "x=4".to_string()]);
        assert_eq!(app.progress.events.len(), 3);
        assert!(app.progress.events[2].first_try && !app.progress.events[2].help, "off-mode flags do not carry over");
    }

    #[test]
    fn attempts_while_history_is_off_do_not_affect_later_first_try() {
        let mut app = App::new(800.0, 600.0, 1.0);
        app.shelf.prefs.progress = false;
        let wrong = LineState::Wrong { counterexample: crate::math::Counterexample::x(crate::math::Rational::ZERO) };
        app.record_decided(42, 0, 1, "x=5", Some("x+1=4"), "x=5", &wrong);
        assert!(app.progress.events.is_empty());
        assert!(app.progress_attempts.is_empty());

        app.shelf.prefs.progress = true;
        app.record_decided(42, 0, 1, "x=3", Some("x+1=4"), "x=3", &LineState::Proven);
        assert_eq!(app.progress.events.len(), 1);
        assert!(app.progress.events[0].first_try, "OFF-mode attempt must not spoil first_try");
    }
}
