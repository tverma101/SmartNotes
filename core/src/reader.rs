//! The boundary between a handwriting reader and the exact checker.
//!
//! A reader returns a transcript and confidence, never a verdict. Only a
//! confident transcript, translated from its declared format, reaches
//! `check::check`; anything else is grey and breaks the derivation. Read and
//! proof results are cached by content, so an unchanged line or derivation is
//! never reprocessed.

use crate::check::{check_with_cache, CheckCache, LineState};
use crate::line_input::{build, Input};
use crate::lines::{group, Group};
use crate::math::StepError;
use crate::model::{Id, Item, Note};
use crate::transcript::{canonical, VERSION as TRANSCRIPT_VERSION};
use std::collections::{HashMap, VecDeque};

pub use crate::transcript::TextFormat;

/// Bumped when the proof meaning changes.
pub(crate) const CHECKER_VERSION: u64 = 18;
const MAX_QUESTIONS: usize = 64;
const MAX_READS: usize = 512;
const MAX_PROOFS: usize = 16;

/// A range in a transcript that the reader could not resolve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub from: usize,
    pub to: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Confidence {
    Sure,
    Unsure,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub text: Option<String>,
    pub confidence: Confidence,
    pub unreadable: Option<Span>,
}

impl Read {
    /// A confident line, in the notation its transport declared.
    pub fn sure(text: impl Into<String>) -> Self {
        Read { text: Some(text.into()), confidence: Confidence::Sure, unreadable: None }
    }

    pub fn unsure() -> Self {
        Read { text: None, confidence: Confidence::Unsure, unreadable: None }
    }
}

/// A reader sees one bounded line and returns text it believes it saw.
pub trait LineReader {
    /// Results from another version are not reused.
    fn version(&self) -> u32 {
        1
    }

    /// The notation this reader emits for every line. A reader declares one
    /// format for its lifetime; changing it changes cached results and must
    /// come with a new `version`.
    fn format(&self) -> TextFormat {
        TextFormat::Exact
    }

    fn read(&mut self, line: &Input) -> Read;
}

/// A reader that never guesses. Useful until a real recognizer is fitted.
pub struct Unsure;

impl LineReader for Unsure {
    fn read(&mut self, _: &Input) -> Read {
        Read::unsure()
    }
}

/// A deterministic reader for fixed generated lines.
#[derive(Clone, Debug)]
pub struct Fixture {
    reads: HashMap<u64, Read>,
    format: TextFormat,
}

impl Default for Fixture {
    fn default() -> Self {
        Fixture { reads: HashMap::new(), format: TextFormat::Exact }
    }
}

impl Fixture {
    pub fn new() -> Self {
        Self::default()
    }

    /// Declares the notation this fixture's lines use.
    pub fn set_format(&mut self, format: TextFormat) {
        self.format = format;
    }

    /// Reads for each grouped line, in order. A missing line stays unsure.
    pub fn for_lines(note: &Note, q: usize, reads: &[Read]) -> Self {
        let mut f = Fixture::new();
        for (i, read) in reads.iter().enumerate() {
            f.set_line(note, q, i, read.clone());
        }
        f
    }

    /// Sets one grouped line's read by its current position, top to bottom.
    pub fn set_line(&mut self, note: &Note, q: usize, line: usize, read: Read) -> bool {
        let (strokes, groups) = question_lines(note, q);
        let Some(group) = groups.get(line) else { return false };
        let Ok(input) = build(&strokes, group) else { return false };
        self.reads.insert(input.fingerprint, read);
        true
    }

    pub fn set(&mut self, fingerprint: u64, read: Read) {
        self.reads.insert(fingerprint, read);
    }
}

impl LineReader for Fixture {
    fn format(&self) -> TextFormat {
        self.format
    }

    fn read(&mut self, line: &Input) -> Read {
        self.reads.get(&line.fingerprint).cloned().unwrap_or_else(Read::unsure)
    }
}

/// How much work a cache actually did.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub reads: usize,
    pub proofs: usize,
}

/// The checker states and the confident transcript lines they came from.
/// Transcripts stay with the open note for feedback and are never saved.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outcome {
    pub states: Vec<LineState>,
    pub texts: Vec<String>,
}

/// One settled question handed to a reader outside core. A missing input is
/// a line core could not build; its row still comes back unsure.
pub struct Batch {
    pub id: u64,
    pub lines: Vec<Option<Input>>,
}

/// Bounded retry policy for a shell reader that failed to load. The
/// first attempt is due immediately; each failure backs off from one
/// second, doubling to a thirty-second cap, until success or a
/// [`LoadRetry::reset`] (for example when the configured bundle
/// changes). Shells consult it only when a new batch arrives, so a
/// failing reader can neither busy-loop nor keep the app awake.
#[derive(Clone, Debug)]
pub struct LoadRetry {
    next_at: Option<std::time::Instant>,
    delay: std::time::Duration,
}

impl Default for LoadRetry {
    fn default() -> Self {
        Self::new()
    }
}

impl LoadRetry {
    const BASE: std::time::Duration = std::time::Duration::from_secs(1);
    const MAX: std::time::Duration = std::time::Duration::from_secs(30);

    pub fn new() -> LoadRetry {
        LoadRetry { next_at: None, delay: Self::BASE }
    }

    /// Whether a load attempt is due at `now`.
    pub fn due(&self, now: std::time::Instant) -> bool {
        self.next_at.is_none_or(|at| at <= now)
    }

    /// Records a failed attempt at `now` and schedules the next one
    /// after the current backoff, which then doubles up to the cap.
    pub fn failed(&mut self, now: std::time::Instant) {
        self.next_at = Some(now + self.delay);
        self.delay = (self.delay * 2).min(Self::MAX);
    }

    /// Records a successful load; the next failure starts at the base
    /// delay again.
    pub fn succeeded(&mut self) {
        self.next_at = None;
        self.delay = Self::BASE;
    }

    /// Forgets past failures so the next batch retries immediately.
    pub fn reset(&mut self) {
        self.succeeded();
    }
}

/// A shell's transport for one settled question. `send` is non-blocking: a
/// false answer means this transport cannot take the batch now, and core
/// retires it as unsure instead of wedging the read loop.
pub trait BatchSink {
    /// The notation this transport's reader emits for every line. A
    /// transport declares one format for its lifetime; core alone translates
    /// it, so no row can carry a competing declaration.
    fn format(&self) -> TextFormat {
        TextFormat::Exact
    }

    fn send(&self, batch: Batch) -> bool;
}

/// Bounded in-memory results. Keys cover the exact ink, question, reader and
/// checker versions, so a changed line can never reuse an old mark.
pub struct Cache {
    entries: HashMap<(Id, usize), Entry>,
    order: VecDeque<(Id, usize)>,
    capacity: usize,
    stats: Stats,
}

/// A full proof-cache key: the reader and format that produced the texts,
/// the checker version, and the exact transcript texts themselves. A hit
/// compares every text, so a hash collision can never serve one line's
/// proof for another. Entries already separate questions, so the question
/// id needs no place in the key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ProofKey {
    reader: u32,
    format: u8,
    transcript: u64,
    checker: u64,
    texts: Vec<String>,
}

struct Entry {
    reader: u32,
    format: TextFormat,
    reads: HashMap<u64, Read>,
    read_order: VecDeque<u64>,
    proofs: HashMap<ProofKey, Vec<LineState>>,
    proof_order: VecDeque<ProofKey>,
    steps: CheckCache,
}

impl Default for Entry {
    fn default() -> Self {
        Entry {
            reader: 1,
            format: TextFormat::Exact,
            reads: HashMap::new(),
            read_order: VecDeque::new(),
            proofs: HashMap::new(),
            proof_order: VecDeque::new(),
            steps: CheckCache::new(),
        }
    }
}

impl Cache {
    pub fn new() -> Self {
        Cache { entries: HashMap::new(), order: VecDeque::new(), capacity: MAX_QUESTIONS, stats: Stats::default() }
    }

    pub fn set_capacity(&mut self, questions: usize) {
        self.capacity = questions.max(1);
        while self.entries.len() > self.capacity {
            if let Some(old) = self.order.pop_front() {
                self.entries.remove(&old);
            }
        }
    }

    pub fn stats(&self) -> Stats {
        self.stats
    }

    pub fn read_question(&mut self, note: &Note, q: usize, reader: &mut dyn LineReader) -> Vec<LineState> {
        self.read_question_with_text(note, q, reader).states
    }

    pub fn read_question_with_text(&mut self, note: &Note, q: usize, reader: &mut dyn LineReader) -> Outcome {
        let (strokes, groups) = question_lines(note, q);
        if groups.is_empty() {
            return Outcome::default();
        }
        let inputs: Vec<Result<Input, crate::line_input::Error>> =
            groups.iter().map(|g| build(&strokes, g)).collect();
        let version = reader.version();
        let format = reader.format();
        let (mut reads, mut proofs) = (0, 0);
        let (states, texts) = {
            let entry = self.entry((note.id, q));
            entry.ready(version, format);
            let mut texts = Vec::new();
            for input in inputs.iter() {
                let Ok(input) = input else { break };
                let read = entry.read(input, reader, &mut reads);
                let Some(text) = transcript(&read, format) else { break };
                texts.push(text);
            }
            // The proof depends only on the exact ordered transcripts, the
            // reader's one declared format, and the reader, transcript and
            // checker versions: the same ink under another format is another
            // proof.
            let key = proof_key(version, format, &texts);
            if let Some(states) = entry.proofs.get(&key) {
                (states.clone(), texts)
            } else {
                proofs += 1;
                let states = states_for_texts(&texts, groups.len(), &mut entry.steps);
                entry.remember(key, &states);
                (states, texts)
            }
        };
        self.stats.reads += reads;
        self.stats.proofs += proofs;
        Outcome { states, texts }
    }

    fn entry(&mut self, key: (Id, usize)) -> &mut Entry {
        if !self.entries.contains_key(&key) {
            while self.entries.len() >= self.capacity {
                let Some(old) = self.order.pop_front() else { break };
                self.entries.remove(&old);
            }
            self.entries.insert(key, Entry::default());
            self.order.push_back(key);
        }
        self.entries.get_mut(&key).expect("entry")
    }
}

impl Default for Cache {
    fn default() -> Self {
        Self::new()
    }
}

impl Entry {
    fn ready(&mut self, reader: u32, format: TextFormat) {
        if self.reader != reader || self.format != format {
            self.reads.clear();
            self.read_order.clear();
            self.proofs.clear();
            self.proof_order.clear();
            self.reader = reader;
            self.format = format;
        }
    }

    fn read(&mut self, input: &Input, reader: &mut dyn LineReader, misses: &mut usize) -> Read {
        if let Some(read) = self.reads.get(&input.fingerprint) {
            return read.clone();
        }
        *misses += 1;
        // The reader's one declaration governs every line; a read carries
        // text and confidence only.
        let read = reader.read(input);
        if self.reads.len() >= MAX_READS {
            if let Some(old) = self.read_order.pop_front() {
                self.reads.remove(&old);
            }
        }
        self.reads.insert(input.fingerprint, read.clone());
        self.read_order.push_back(input.fingerprint);
        read
    }

    fn remember(&mut self, key: ProofKey, states: &[LineState]) {
        if self.proofs.len() >= MAX_PROOFS {
            if let Some(old) = self.proof_order.pop_front() {
                self.proofs.remove(&old);
            }
        }
        self.proofs.insert(key.clone(), states.to_vec());
        self.proof_order.push_back(key);
    }
}

/// Reads and proves every grouped line in a question. A reader's text is only
/// evidence for the checker; it never carries a right or wrong mark itself.
pub fn read_question(note: &Note, q: usize, reader: &mut dyn LineReader) -> Vec<LineState> {
    Cache::new().read_question(note, q, reader)
}

/// The checker states for the confident prefix `texts`, padded with grey
/// through `count` lines when the prefix ends early.
fn states_for_texts(texts: &[String], count: usize, cache: &mut CheckCache) -> Vec<LineState> {
    let mut states = if texts.is_empty() {
        Vec::new()
    } else {
        let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
        check_with_cache(&refs, cache).lines
    };
    if texts.len() < count {
        states.push(LineState::Unsupported(StepError::Unreadable));
        while states.len() < count {
            states.push(LineState::Unsupported(StepError::NoContext));
        }
    }
    states
}

/// The outcome for reads returned from outside core. Only confident
/// transcripts reach the checker; the first unsure row ends the prefix and
/// every row after it stays grey.
pub(crate) fn outcome_from_reads(reads: &[Read], format: TextFormat) -> Outcome {
    let texts: Vec<String> = reads.iter().map_while(|read| transcript(read, format)).collect();
    let states = states_for_texts(&texts, reads.len(), &mut CheckCache::new());
    Outcome { states, texts }
}

/// The reader inputs for one question, one per grouped line. A question
/// with no lines, or more than `limit` lines, has none: the cap is checked
/// before any line is rasterized.
pub(crate) fn inputs(note: &Note, q: usize, limit: usize) -> Option<Vec<Option<Input>>> {
    let (strokes, groups) = question_lines(note, q);
    if groups.is_empty() || groups.len() > limit {
        return None;
    }
    Some(groups.iter().map(|g| build(&strokes, g).ok()).collect())
}

fn question_lines(note: &Note, q: usize) -> (Vec<&Item>, Vec<Group>) {
    if note.questions.get(q).is_none_or(|q| !q.alive) {
        return (Vec::new(), Vec::new());
    }
    let strokes: Vec<&Item> = note.in_question(q).collect();
    let groups = group(&strokes);
    (strokes, groups)
}

fn proof_key(reader: u32, format: TextFormat, texts: &[String]) -> ProofKey {
    ProofKey {
        reader,
        format: match format {
            TextFormat::Exact => 1,
            TextFormat::Latex => 2,
        },
        transcript: TRANSCRIPT_VERSION,
        checker: CHECKER_VERSION,
        texts: texts.to_vec(),
    }
}

/// The checker input a reader's line means, if any. Unsure, malformed and
/// partially unreadable reads have none, and a line its declared format
/// cannot translate exactly has none either. A refusal is grey, never a guess.
pub fn transcript(read: &Read, format: TextFormat) -> Option<String> {
    if read.confidence != Confidence::Sure || read.unreadable.is_some() {
        return None;
    }
    canonical(format, read.text.as_deref()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::math::Rational;
    use crate::model::{Body, Nib, Point, Question};
    use crate::theme::INK;

    fn note() -> Note {
        let mut n = Note::blank(9, "reader", INK);
        n.questions.push(Question { frame: rect(20.0, 20.0, 400.0, 300.0), alive: true, script: None, completed: false, formatted: false });
        for i in 0..3 {
            add_line(&mut n, 0, 40.0 + i as f32 * 70.0);
        }
        n
    }

    fn add_line(n: &mut Note, q: usize, y: f32) {
        let points = vec![
            Point { x: 40.0, y, r: 2.0 },
            Point { x: 100.0, y: y - 3.0, r: 2.0 },
            Point { x: 160.0, y: y + 2.0, r: 2.0 },
        ];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(q);
        n.items.push(item);
    }

    fn fixture(note: &Note, reads: &[Read]) -> Fixture {
        Fixture::for_lines(note, 0, reads)
    }

    fn move_line(n: &mut Note, line: usize, dx: f32, dy: f32) {
        let Body::Ink { points, .. } = &mut n.items[line].body else { panic!("ink") };
        for p in points {
            p.x += dx;
            p.y += dy;
        }
        n.items[line].bounds.x += dx;
        n.items[line].bounds.y += dy;
    }

    #[test]
    fn load_retry_backs_off_caps_and_resets() {
        use std::time::{Duration, Instant};
        let start = Instant::now();
        let mut retry = LoadRetry::new();
        assert!(retry.due(start), "the first attempt is due now");
        retry.failed(start);
        assert!(!retry.due(start + Duration::from_millis(999)));
        assert!(retry.due(start + Duration::from_secs(1)));
        // Repeated failures at their due times double to the 30s cap.
        let mut now = start + Duration::from_secs(1);
        let mut gap = Duration::from_secs(2);
        for _ in 0..6 {
            assert!(retry.due(now));
            retry.failed(now);
            assert!(!retry.due(now + gap - Duration::from_millis(1)));
            assert!(retry.due(now + gap));
            now += gap;
            gap = (gap * 2).min(Duration::from_secs(30));
        }
        assert_eq!(gap, Duration::from_secs(30), "backoff caps at thirty seconds");
        retry.succeeded();
        assert!(retry.due(now));
        retry.failed(now);
        assert!(retry.due(now + Duration::from_secs(1)), "success restores the base delay");
        retry.failed(now);
        retry.reset();
        assert!(retry.due(now), "a change of bundle retries immediately");
    }

    #[test]
    fn confident_transcripts_are_checked_exactly() {
        let n = note();
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]);
        assert_eq!(
            read_question(&n, 0, &mut reader),
            [LineState::Premise, LineState::Proven, LineState::Proven]
        );
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=5")]);
        assert!(matches!(read_question(&n, 0, &mut reader)[2], LineState::Wrong { .. }));
    }

    #[test]
    fn confident_numeric_transcripts_are_checked_exactly() {
        let n = note();
        let mut reader = fixture(
            &n,
            &[Read::sure("1/2 + 1/4 = 3/4"), Read::sure("3/4 = 0.75"), Read::sure("0.75 = 75%")],
        );
        assert_eq!(
            read_question(&n, 0, &mut reader),
            [LineState::Premise, LineState::Proven, LineState::Proven]
        );
        let mut reader = fixture(&n, &[Read::sure("1/2 = 0.5"), Read::sure("1/2 = 0.6"), Read::sure("1/2 = 0.5")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(
            &states[1],
            LineState::Wrong { counterexample }
                if counterexample.number_pair() == Some((Rational::new(1, 2).unwrap(), Rational::new(3, 5).unwrap()))
        ));
        assert_eq!(states[2], LineState::Recovered);
    }

    #[test]
    fn confident_identity_transcripts_are_checked_exactly() {
        let n = note();
        let mut reader = fixture(
            &n,
            &[Read::sure("(x+1)(x-1)"), Read::sure("x^2-1"), Read::sure("(x+1)^2")],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise);
        assert_eq!(states[1], LineState::Proven);
        assert!(matches!(
            &states[2],
            LineState::Wrong { counterexample }
                if counterexample.is_identity()
                    && counterexample.values().first() == Some(&('x', Rational::from_int(0)))
        ));
    }

    #[test]
    fn unsure_or_malformed_text_stays_grey() {
        let n = note();
        for read in [Read::unsure(), Read::sure("2x=8\nx=4"), Read::sure("  ")] {
            let mut reader = fixture(&n, &[Read::sure("2x+6=14"), read, Read::sure("x=4")]);
            let states = read_question(&n, 0, &mut reader);
            assert_eq!(states[0], LineState::Premise);
            assert_eq!(states[1], LineState::Unsupported(StepError::Unreadable));
            assert_eq!(states[2], LineState::Unsupported(StepError::NoContext));
            assert!(!states.iter().any(|s| matches!(s, LineState::Wrong { .. } | LineState::Proven)));
        }
    }

    #[test]
    fn a_null_reader_leaves_every_line_grey() {
        let n = note();
        assert!(read_question(&n, 0, &mut Unsure)
            .iter()
            .all(|s| matches!(s, LineState::Unsupported(_))));
    }

    #[test]
    fn an_unsupported_transcript_is_grey_and_breaks_the_chain() {
        let n = note();
        let mut reader = fixture(&n, &[Read::sure("x^0.5=2"), Read::sure("x=1.414"), Read::sure("x=2")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(states[0], LineState::Unsupported(_)));
        assert_eq!(states[1], LineState::Unsupported(StepError::NoContext));
        assert_eq!(states[2], LineState::Unsupported(StepError::NoContext));
    }

    #[test]
    fn a_reader_boundary_has_no_verdict() {
        // The only way to influence a mark is a transcript handed to the
        // checker; the reader cannot construct a LineState.
        let n = note();
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::unsure(), Read::sure("x=4")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(states.iter().all(|s| !matches!(s, LineState::Wrong { .. } | LineState::Carried { .. })));
    }

    #[test]
    fn a_changed_line_reuses_siblings_and_undo_restores_exact_states() {
        let mut n = note();
        n.questions.push(Question { frame: rect(450.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false });
        add_line(&mut n, 1, 60.0);
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]);
        assert!(reader.set_line(&n, 1, 0, Read::sure("3x=9")));
        let mut cache = Cache::new();
        let first = cache.read_question(&n, 0, &mut reader);
        assert_eq!(first, [LineState::Premise, LineState::Proven, LineState::Proven]);
        assert_eq!(cache.read_question(&n, 1, &mut reader), [LineState::Premise]);
        assert_eq!(cache.stats(), Stats { reads: 4, proofs: 2 });

        move_line(&mut n, 2, 25.0, 0.0);
        assert!(reader.set_line(&n, 0, 2, Read::sure("x=5")));
        let edited = cache.read_question(&n, 0, &mut reader);
        assert!(matches!(edited[2], LineState::Wrong { .. }));
        assert_eq!(cache.stats().reads, 5);
        assert_eq!(cache.read_question(&n, 1, &mut reader), [LineState::Premise]);
        assert_eq!(cache.stats().reads, 5, "an unrelated question was reread");

        move_line(&mut n, 2, -25.0, 0.0);
        assert_eq!(cache.read_question(&n, 0, &mut reader), first);
        assert_eq!(cache.stats().reads, 5, "undo reread unchanged ink");
        assert_eq!(cache.stats().proofs, 3, "undo did not reuse its proof");
    }

    #[test]
    fn erase_and_reorder_never_show_a_stale_state() {
        let mut n = note();
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=5")]);
        let mut cache = Cache::new();
        let before = cache.read_question(&n, 0, &mut reader);
        assert!(matches!(before[2], LineState::Wrong { .. }));

        n.items[2].alive = false;
        assert_eq!(cache.read_question(&n, 0, &mut reader), [LineState::Premise, LineState::Proven]);
        n.items[2].alive = true;
        assert_eq!(cache.read_question(&n, 0, &mut reader), before);

        // Move the wrong line to the top; its transcript follows its ink.
        move_line(&mut n, 2, 0.0, -180.0);
        assert!(reader.set_line(&n, 0, 0, Read::sure("x=5")));
        let reordered = cache.read_question(&n, 0, &mut reader);
        assert_eq!(reordered[0], LineState::Premise);
        assert!(matches!(reordered[1], LineState::Wrong { .. }), "{reordered:?}");
        assert_ne!(reordered, before);
    }

    #[test]
    fn moving_a_line_misses_and_restart_starts_clean() {
        let mut n = note();
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]);
        let mut cache = Cache::new();
        let states = cache.read_question(&n, 0, &mut reader);
        assert_eq!(cache.stats().reads, 3);
        move_line(&mut n, 0, 0.0, 400.0);
        assert!(reader.set_line(&n, 0, 2, Read::sure("2x+6=14")));
        cache.read_question(&n, 0, &mut reader);
        assert_eq!(cache.stats().reads, 4);

        let mut fresh = Cache::new();
        assert_eq!(fresh.read_question(&n, 0, &mut reader), states);
        assert_eq!(fresh.stats().reads, 3, "a restart must not claim stored results");
    }

    #[test]
    fn eviction_is_only_a_miss() {
        let mut n = note();
        let mut reader = fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]);
        n.questions.push(Question { frame: rect(450.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false });
        add_line(&mut n, 1, 60.0);
        assert!(reader.set_line(&n, 1, 0, Read::sure("3x=9")));
        let mut cache = Cache::new();
        cache.set_capacity(1);
        let first = cache.read_question(&n, 0, &mut reader);
        cache.read_question(&n, 1, &mut reader);
        assert_eq!(cache.read_question(&n, 0, &mut reader), first);
        assert_eq!(cache.stats().reads, 7);
    }

    #[test]
    fn a_declared_format_change_rereads_and_reproves() {
        let n = note();
        let texts = [Read::sure("2^{x+1}=8"), Read::sure("x=2"), Read::sure("x=3")];
        let mut exact = fixture(&n, &texts);
        let mut cache = Cache::new();
        assert!(matches!(
            cache.read_question(&n, 0, &mut exact)[0],
            LineState::Unsupported(_)
        ));
        assert_eq!(cache.stats().reads, 3);

        // The same reader version under another declared notation is another
        // read and another proof, not a reuse of the exact-format result.
        let mut latex = fixture(&n, &texts);
        latex.set_format(TextFormat::Latex);
        let states = cache.read_question(&n, 0, &mut latex);
        assert_eq!(cache.stats().reads, 6, "a format change rereads the ink");
        assert_eq!(states[0], LineState::Premise, "the translated exponent is a claim");
        assert_eq!(states[1], LineState::Proven);
        assert!(matches!(states[2], LineState::Wrong { .. }));
    }

    #[test]
    fn a_transport_read_is_translated_by_its_declared_format() {
        let reads = [Read::sure("\\frac{1}{2}=0.5"), Read::sure("0.5=50%")];
        let outcome = outcome_from_reads(&reads, TextFormat::Latex);
        assert_eq!(outcome.texts, ["(1)/(2)=0.5", "0.5=50%"]);
        assert_eq!(outcome.states, [LineState::Premise, LineState::Proven]);

        // A line the declared format cannot translate exactly is refused,
        // and the lines after it stay grey.
        let reads = [Read::sure("\\frac12=0.5"), Read::sure("0.5=50%")];
        let outcome = outcome_from_reads(&reads, TextFormat::Latex);
        assert_eq!(outcome.states[0], LineState::Unsupported(StepError::Unreadable));
        assert_eq!(outcome.states[1], LineState::Unsupported(StepError::NoContext));
        assert!(outcome.texts.is_empty());
    }

    #[test]
    fn proof_keys_carry_the_full_texts_so_collisions_cannot_cross() {
        let texts = vec!["2x+6=14".to_string(), "2x=8".to_string()];
        let key = proof_key(1, TextFormat::Exact, &texts);
        assert_eq!(key, proof_key(1, TextFormat::Exact, &texts));
        // Any change to the texts, the reader or the format is another key,
        // compared in full rather than by a bare hash.
        assert_ne!(
            key,
            proof_key(1, TextFormat::Exact, &["2x+6=14".to_string(), "2x=9".to_string()])
        );
        assert_ne!(key, proof_key(2, TextFormat::Exact, &texts));
        assert_ne!(key, proof_key(1, TextFormat::Latex, &texts));
        assert_eq!(key.checker, CHECKER_VERSION);
    }

    #[test]
    fn a_new_reader_version_does_not_reuse_reads() {
        struct Versioned(Fixture, u32);
        impl LineReader for Versioned {
            fn version(&self) -> u32 {
                self.1
            }
            fn read(&mut self, line: &Input) -> Read {
                self.0.read(line)
            }
        }
        let n = note();
        let mut cache = Cache::new();
        let mut one = Versioned(fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]), 1);
        cache.read_question(&n, 0, &mut one);
        assert_eq!(cache.stats().reads, 3);
        let mut two = Versioned(fixture(&n, &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")]), 2);
        cache.read_question(&n, 0, &mut two);
        assert_eq!(cache.stats().reads, 6);
    }
}
