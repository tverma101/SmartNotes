//! The boundary between a handwriting reader and the exact checker.
//!
//! A reader returns a transcript and confidence, never a verdict. Only a
//! confident transcript, translated from its declared format, reaches
//! `check::check`; anything else is grey and breaks the derivation. A sure
//! transcripts (see [`Read::alternatives`]): a line is shown right or wrong
//! only when the main read and every alternative get the same verdict from
//! the checker, otherwise it stays grey. Red is stricter than green: a line
//! shows red only when its own read and the reads of every line its verdict
//! depended on clear [`RED_MIN_PROB`], and an isolated wrong line that the
//! next line recovers from stays grey (see [`states_for_texts`]). Read and
//! proof results are cached by content, so an unchanged line or derivation
//! is never reprocessed.

use crate::check::{check_with_cache, check_with_cache_and_deps, CheckCache, LineState};
use crate::line_input::{build, Input};
use crate::lines::{Group, Layout};
use crate::math::{check_bracket, check_partial, parse_cell, CellVerdict, DivKind, StepError};
use crate::model::{Id, Item, Note};
use crate::reading::typed;
use crate::transcript::{canonical, VERSION as TRANSCRIPT_VERSION};
use std::collections::{HashMap, HashSet, VecDeque};

pub use crate::transcript::TextFormat;

/// Bumped when the proof meaning changes.
pub(crate) const CHECKER_VERSION: u64 = 50;
const MAX_QUESTIONS: usize = 64;
const MAX_READS: usize = 512;
const MAX_PROOFS: usize = 16;
/// The minimum token probability a read must reach before a line it
/// proves wrong may show red, and before every line that red verdict
/// depended on may support a red either. Green has no such bar beyond
/// the reader's own sure gate.
///
/// Measured on a public held-out real-handwriting test set (7,644
/// samples, full-resolution input): among reads the reader calls sure
/// (minimum token probability at least 0.90), 11.7% are misreads; at
/// least 0.93, 8.4% are; at least 0.95, 6.2% are. About half of the
/// correct sure reads clear 0.95, so red keeps roughly half of its
/// current reach and a misread must survive a far stricter gate to
/// turn correct student work red. A misread that makes wrong work look
/// right is much rarer, which is why only red carries this extra bar.
/// A read with no declared probability never clears it.
pub const RED_MIN_PROB: f64 = 0.95;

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

#[derive(Clone, Debug, PartialEq)]
pub struct Read {
    pub text: Option<String>,
    pub confidence: Confidence,
    pub unreadable: Option<Span>,
    /// The read's minimum token probability, when the reader measured
    /// one. A sure read that declares none may still show green, but it
    /// can never support a red line: unknown strength fails safe (see
    /// [`RED_MIN_PROB`]).
    pub min_prob: Option<f64>,
    /// Plausible alternative transcripts for this line, in the same
    /// sure read: the line is shown right or wrong only when the main
    /// read and every alternative agree in the checker (see the module
    /// docs); an alternative the declared format cannot translate counts
    /// as a reading with no verdict, so it blocks a verdict too.
    pub alternatives: Vec<String>,
}

impl Read {
    /// A confident line, in the notation its transport declared. It
    /// declares no token probability, so it can never show red.
    pub fn sure(text: impl Into<String>) -> Self {
        Read { text: Some(text.into()), confidence: Confidence::Sure, unreadable: None, min_prob: None, alternatives: Vec::new() }
    }

    /// Declares the minimum token probability this read measured, in
    /// `0.0..=1.0`. Anything else (including a non-finite value) declares
    /// nothing, exactly like a reader that measured no probability.
    pub fn with_min_prob(mut self, min_prob: f64) -> Self {
        self.min_prob = if min_prob.is_finite() && (0.0..=1.0).contains(&min_prob) { Some(min_prob) } else { None };
        self
    }

    /// A confident line with plausible alternative transcripts, in the
    /// same notation. Duplicates of the main text and of each other are
    pub fn sure_with_alternatives(text: impl Into<String>, alternatives: Vec<String>) -> Self {
        let text = text.into();
        Read {
            alternatives: sanitized_alternatives(&text, alternatives),
            text: Some(text),
            confidence: Confidence::Sure,
            unreadable: None,
            min_prob: None,
        }
    }

    pub fn unsure() -> Self {
        Read { text: None, confidence: Confidence::Unsure, unreadable: None, min_prob: None, alternatives: Vec::new() }
    }
}

fn sanitized_alternatives(main: &str, alternatives: Vec<String>) -> Vec<String> {
    let mut seen = HashSet::new();
    alternatives
        .into_iter()
        .filter(|alt| alt != main && seen.insert(alt.clone()))
        .collect()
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
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Outcome {
    pub states: Vec<LineState>,
    pub texts: Vec<String>,
    /// Aligned with `texts`: what a line ending in a bare '=' comes to when
    /// every reading agrees on it, else None. A hint for drawing, never a
    /// verdict, and never saved.
    pub answers: Vec<Option<String>>,
    /// One per line: its read as the checker took it, strength and
    /// alternatives included, in the exact notation. When the writer types
    /// one line, the others are checked again from these, never made any
    /// surer by it. Empty for long-division cells.
    pub reads: Vec<Read>,
}

/// One settled question handed to a reader outside core. A missing input is
/// a line core could not build; its row still comes back unsure.
pub struct Batch {
    pub id: u64,
    pub lines: Vec<Option<Input>>,
    /// The question's accepted printed premise, captured when the batch
    /// was taken. It travels with the batch so the outcome is judged
    /// against exactly the premise the job was stamped with; the app
    /// drops the outcome if the premise has since changed.
    pub premise: Option<String>,
    /// Present when the batch's inputs are long-division scaffold
    /// cells rather than grouped lines (CHK-10): the layout, the
    /// grouped line each cell touches, and whether the cell holds ink.
    pub scaffold: Option<ScaffoldBatch>,
    /// True for an invisible freeform region on a blank page, where
    /// standalone closed arithmetic relations and single-variable polynomial
    /// claims are checked independently as true/false claims.
    pub freeform: bool,
    /// Optional spatial block id per grouped line for freeform blank pages,
    /// computed from page-space line geometry so separate columns or problems
    /// separated by a blank gap are checked independently, and each line's
    /// neighbour on its row, so a row cut in two is not judged in pieces.
    pub freeform_blocks: Option<Layout>,
    /// What the writer typed each line says, in line order; empty when
    /// nothing was typed. Travels with the batch like the premise does.
    pub stated: Vec<Option<String>>,
}

impl Batch {
    /// Whether a shell should read line `at`. One the writer typed needs no
    /// read, and does not stop the lines below it from being read.
    pub fn needs_read(&self, at: usize) -> bool {
        !matches!(self.stated.get(at), Some(Some(_)))
    }
}

/// How a scaffold batch's cell reads assemble into line states. Cell
/// order is the scaffold's read order ([`crate::scaffold::DivScaffold::cells`]).
#[derive(Clone, Debug)]
pub struct ScaffoldBatch {
    pub kind: DivKind,
    /// Grouped lines in the question: the length of the outcome.
    pub lines: usize,
    /// The grouped lines each cell's ink belongs to (usually one; the
    /// divisor and dividend cells normally share the header line).
    pub cell_lines: Vec<Vec<usize>>,
    /// Whether each cell holds any ink at all: an empty cell is an
    /// incomplete record, ink that could not be read is unreadable.
    pub cell_ink: Vec<bool>,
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

    /// Marks any in-flight batch stale so the worker can abort its decode
    /// early instead of finishing superseded ink.
    fn cancel(&self) {}
}

/// Bounded per-line read cache shared by async shell workers so editing line K
/// of a derivation or filling cell K of a scaffold reuses unchanged line reads
/// instead of re-running O(K^2) neural inferences. Only completed reads (never
/// cancelled or unloaded-session reads) should be inserted.
pub struct LineReadCache {
    key: String,
    reads: HashMap<u64, Read>,
    order: VecDeque<u64>,
    capacity: usize,
}

impl Default for LineReadCache {
    fn default() -> Self {
        Self::new()
    }
}

impl LineReadCache {
    pub fn new() -> Self {
        Self::with_capacity(MAX_READS)
    }

    pub fn with_capacity(capacity: usize) -> Self {
        LineReadCache {
            key: String::new(),
            reads: HashMap::new(),
            order: VecDeque::new(),
            capacity: capacity.max(1),
        }
    }

    /// Switches the cache's reader/bundle identity, dropping stale reads if
    /// the bundle or configuration changed.
    pub fn set_key(&mut self, key: &str) {
        if self.key != key {
            self.key.clear();
            self.key.push_str(key);
            self.reads.clear();
            self.order.clear();
        }
    }

    pub fn clear(&mut self) {
        self.reads.clear();
        self.order.clear();
    }

    pub fn get(&self, fingerprint: u64) -> Option<&Read> {
        self.reads.get(&fingerprint)
    }

    pub fn insert(&mut self, fingerprint: u64, read: Read) {
        if let std::collections::hash_map::Entry::Occupied(mut e) = self.reads.entry(fingerprint) {
            e.insert(read);
            return;
        }
        self.reads.insert(fingerprint, read);
        self.order.push_back(fingerprint);
        while self.reads.len() > self.capacity {
            if let Some(old) = self.order.pop_front() {
                self.reads.remove(&old);
            }
        }
    }
}

/// Bounded in-memory results. Keys cover the exact ink, question, reader and
/// checker versions, so a changed line can never reuse an old mark.
pub struct Cache {
    entries: HashMap<(Id, usize), Entry>,
    order: crate::lru::Lru<(Id, usize)>,
    capacity: usize,
    stats: Stats,
}

/// A full proof-cache key: the reader and format that produced the texts,
/// the checker version, the exact transcript texts themselves, the raw
/// alternative transcripts aligned with them, each line's declared
/// minimum token probability (as bits, `None` apart), and the grouped
/// line count the states are made for. The alternatives
/// are part of the proof because a verdict depends on whether they
/// agree, and the probabilities are part of it because a red verdict
/// depends on whether every supporting read clears [`RED_MIN_PROB`], so the same
/// main texts with different alternatives or strengths are different
/// proofs. The count is part of it because a read that stops short pads
/// the states to it: the same texts under another count are another
/// proof. A hit compares every text, so a hash collision can never
/// serve one line's proof for another. Entries already separate
/// questions, so the question id needs no place in the key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ProofKey {
    reader: u32,
    format: u8,
    transcript: u64,
    checker: u64,
    texts: Vec<String>,
    alternatives: Vec<Vec<String>>,
    min_probs: Vec<Option<u64>>,
    /// The grouped line count the states were made for: a proof of the
    /// wrong length would be served and then refused, leaving the
    /// question unmarked.
    count: usize,
    freeform: bool,
    freeform_blocks: Option<Vec<usize>>,
}

struct Entry {
    reader: u32,
    format: TextFormat,
    reads: HashMap<u64, Read>,
    read_order: crate::lru::Lru<u64>,
    proofs: HashMap<ProofKey, Vec<LineState>>,
    proof_order: crate::lru::Lru<ProofKey>,
    steps: CheckCache,
}

impl Default for Entry {
    fn default() -> Self {
        Entry {
            reader: 1,
            format: TextFormat::Exact,
            reads: HashMap::new(),
            read_order: crate::lru::Lru::new(),
            proofs: HashMap::new(),
            proof_order: crate::lru::Lru::new(),
            steps: CheckCache::new(),
        }
    }
}

impl Cache {
    pub fn new() -> Self {
        Cache { entries: HashMap::new(), order: crate::lru::Lru::new(), capacity: MAX_QUESTIONS, stats: Stats::default() }
    }

    pub fn set_capacity(&mut self, questions: usize) {
        self.capacity = questions.max(1);
        while self.entries.len() > self.capacity {
            if let Some(old) = self.order.pop_oldest() {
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
        // A scaffold question is read cell by cell through the same
        // reader seam and assembled into a record (CHK-10); its cells
        // are never grouped into derivation lines. Reads are cached by
        // cell fingerprint like line reads; the record check itself is
        // cheap and bounded, so it is not proof-cached.
        if let Some((cell_inputs, scaffold)) = scaffold_batch(note, q) {
            let version = reader.version();
            let format = reader.format();
            let mut reads = 0;
            let cell_reads: Vec<Read> = {
                let entry = self.entry((note.id, q));
                entry.ready(version, format);
                cell_inputs
                    .iter()
                    .map(|input| match input {
                        Some(input) => entry.read(input, reader, &mut reads),
                        None => Read::unsure(),
                    })
                    .collect()
            };
            self.stats.reads += reads;
            return scaffold_outcome(&cell_reads, format, &scaffold);
        }
        let inputs: Vec<Result<Input, crate::line_input::Error>> =
            groups.iter().map(|g| build(&strokes, g)).collect();
        let version = reader.version();
        let format = reader.format();
        let freeform = note.questions.get(q).is_some_and(|qq| qq.auto);
        let (mut reads, mut proofs) = (0, 0);
        let (states, texts, answers, heard) = {
            let entry = self.entry((note.id, q));
            entry.ready(version, format);
            let mut texts = Vec::new();
            let mut raw_alternatives: Vec<Vec<String>> = Vec::new();
            let mut min_probs: Vec<Option<f64>> = Vec::new();
            let mut heard: Vec<Read> = Vec::new();
            // A line the writer typed is taken as typed, never read.
            let stated = note.stated(q);
            if freeform {
                for (input, said) in inputs.iter().zip(&stated) {
                    if let Some(said) = said {
                        heard.push(typed(said));
                        texts.push(said.clone());
                        raw_alternatives.push(Vec::new());
                        min_probs.push(Some(1.0));
                        continue;
                    }
                    let read = match input {
                        Ok(input) => entry.read(input, reader, &mut reads),
                        Err(_) => Read::unsure(),
                    };
                    heard.push(exact_read(&read, format));
                    if let Some(text) = transcript(&read, format) {
                        texts.push(text);
                        raw_alternatives.push(read.alternatives.clone());
                        min_probs.push(read.min_prob);
                    } else {
                        texts.push(String::new());
                        raw_alternatives.push(Vec::new());
                        min_probs.push(None);
                    }
                }
            } else {
                for (input, said) in inputs.iter().zip(&stated) {
                    if let Some(said) = said {
                        heard.push(typed(said));
                        texts.push(said.clone());
                        raw_alternatives.push(Vec::new());
                        min_probs.push(Some(1.0));
                        continue;
                    }
                    let Ok(input) = input else { break };
                    let read = entry.read(input, reader, &mut reads);
                    let Some(text) = transcript(&read, format) else { break };
                    heard.push(exact_read(&read, format));
                    texts.push(text);
                    raw_alternatives.push(read.alternatives.clone());
                    min_probs.push(read.min_prob);
                }
            }
            heard.resize(groups.len(), Read::unsure());
            // An accepted printed premise is the previous line the ink is
            // judged against: exact text-layer text (never the handwriting
            // reader's LaTeX format), with no alternatives. It takes part only
            // when at least one ink line was read, and its own state is
            // stripped before the outcome is returned: the premise is print,
            // not student work. Untranslatable print simply never becomes
            // context, so the ink stays grey.
            let premise = if freeform {
                None
            } else {
                note.premise_text(q)
                    .and_then(|t| canonical(TextFormat::Exact, t))
            };
            let (full_texts, full_alts, full_probs, count) = match &premise {
                Some(p) if !texts.is_empty() => {
                    let mut ft = vec![p.clone()];
                    ft.extend(texts.iter().cloned());
                    let mut fa: Vec<Vec<Option<String>>> = vec![Vec::new()];
                    fa.extend(
                        raw_alternatives
                            .iter()
                            .enumerate()
                            .map(|(i, raw)| translated_alternatives(raw, format, &texts[i])),
                    );
                    let mut fp = vec![Some(1.0)];
                    fp.extend(min_probs.iter().copied());
                    (ft, fa, fp, groups.len() + 1)
                }
                _ => {
                    let fa: Vec<Vec<Option<String>>> = texts
                        .iter()
                        .enumerate()
                        .map(|(i, text)| {
                            if text.is_empty() {
                                Vec::new()
                            } else {
                                translated_alternatives(&raw_alternatives[i], format, text)
                            }
                        })
                        .collect();
                    (texts.clone(), fa, min_probs.clone(), groups.len())
                }
            };
            // The proof depends only on the exact ordered transcripts and
            // their alternatives, the reader's one declared format, and
            // the reader, transcript and checker versions: the same ink
            // under another format is another proof. The premise text is
            // part of the key, so verdicts made under another premise are
            // never reused.
            let full_raw: Vec<Vec<String>> = match &premise {
                Some(_) if !texts.is_empty() => {
                    let mut fr = vec![Vec::new()];
                    fr.extend(raw_alternatives.iter().cloned());
                    fr
                }
                _ => raw_alternatives.clone(),
            };
            let blocks = freeform.then(|| layout(note, q));
            let key = proof_key(
                version,
                format,
                &full_texts,
                &full_raw,
                &full_probs,
                count,
                freeform,
                blocks.as_ref().map(Layout::key),
            );
            let states = if entry.proofs.contains_key(&key) {
                entry.proof_order.touch(&key);
                entry.proofs[&key].clone()
            } else {
                proofs += 1;
                let states = if freeform {
                    states_for_freeform_blocks(
                        &full_texts,
                        &full_alts,
                        &full_probs,
                        blocks.as_ref(),
                        &mut entry.steps,
                    )
                } else {
                    states_for_texts(
                        &full_texts,
                        &full_alts,
                        &full_probs,
                        count,
                        &mut entry.steps,
                        false,
                    )
                };
                entry.remember(key, &states);
                states
            };
            // Live answers are worked out from the readings either way: one
            // exact evaluation per line, from alternatives the proof cache
            // does not keep.
            let mut answers = crate::live::answers(&full_texts, &full_alts, &vec![freeform; full_texts.len()]);
            if freeform {
                hush_torn(&mut answers, &full_texts, blocks.as_ref());
            }
            match premise {
                Some(_) if !texts.is_empty() => {
                    answers.drain(..1);
                    (strip_premise(states), texts, answers, heard)
                }
                _ => (states, texts, answers, heard),
            }
        };
        self.stats.reads += reads;
        self.stats.proofs += proofs;
        Outcome { states, texts, answers, reads: heard }
    }

    /// Drops every cached question for one note, called when the note is
    /// deleted so its readings and proofs do not stay resident.
    pub fn forget_note(&mut self, note: Id) {
        self.entries.retain(|(id, _), _| *id != note);
        self.order.retain(|(id, _)| *id != note);
    }

    fn entry(&mut self, key: (Id, usize)) -> &mut Entry {
        if self.entries.contains_key(&key) {
            self.order.touch(&key);
        } else {
            while self.entries.len() >= self.capacity {
                let Some(old) = self.order.pop_oldest() else { break };
                self.entries.remove(&old);
            }
            self.entries.insert(key, Entry::default());
            self.order.touch(&key);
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
        if self.reads.contains_key(&input.fingerprint) {
            self.read_order.touch(&input.fingerprint);
            return self.reads[&input.fingerprint].clone();
        }
        *misses += 1;
        // The reader's one declaration governs every line; a read carries
        // text and confidence only.
        let read = reader.read(input);
        while self.reads.len() >= MAX_READS {
            let Some(old) = self.read_order.pop_oldest() else { break };
            self.reads.remove(&old);
        }
        self.reads.insert(input.fingerprint, read.clone());
        self.read_order.touch(&input.fingerprint);
        read
    }

    fn remember(&mut self, key: ProofKey, states: &[LineState]) {
        if self.proofs.contains_key(&key) {
            self.proof_order.touch(&key);
            self.proofs.insert(key, states.to_vec());
            return;
        }
        while self.proofs.len() >= MAX_PROOFS {
            let Some(old) = self.proof_order.pop_oldest() else { break };
            self.proofs.remove(&old);
        }
        self.proofs.insert(key.clone(), states.to_vec());
        self.proof_order.touch(&key);
    }
}

/// Reads and proves every grouped line in a question. A reader's text is only
/// evidence for the checker; it never carries a right or wrong mark itself.
pub fn read_question(note: &Note, q: usize, reader: &mut dyn LineReader) -> Vec<LineState> {
    Cache::new().read_question(note, q, reader)
}

/// The checker states for the confident prefix `texts`, padded with grey
/// through `count` lines when the prefix ends early. `alternatives` is
/// aligned with `texts`: each entry holds that line's plausible readings
/// after translation (`None` for one the declared format cannot translate,
/// a reading with no verdict). A line keeps the main verdict only when
/// every checked alternative reading gives it the same verdict; a line
/// whose readings disagree is grey (`AmbiguousReading`) instead of green, yellow or red.
/// Premise and every right proof share one verdict: a reading that would
/// leave the line unsupported is grey, and a later line judged differently
/// under an earlier line's alternative is grey too. `min_probs` is aligned with
/// `texts` as well: after the agreement check, [`apply_red_restrictions`]
/// greys every red whose own read, or the read of any line its verdict
/// depended on in the main derivation, does not clear [`RED_MIN_PROB`],
/// and every wrong line the next line recovers from. Green and yellow are
/// never restricted this way.
fn check_variant(
    texts: &[String],
    changes: &[(usize, &str)],
    main: &[Verdict],
    states: &mut [LineState],
    greyed: &mut [bool],
    cache: &mut CheckCache,
    freeform: bool,
) {
    let mut variant: Vec<&str> = texts.iter().map(String::as_str).collect();
    for &(at, text) in changes {
        variant[at] = text;
    }
    let lines = if freeform {
        crate::check::check_freeform_with_cache_and_deps(&variant, cache).0.lines
    } else {
        check_with_cache(&variant, cache).lines
    };
    for (line, state) in lines.iter().enumerate() {
        if verdict_of(state) != main[line] {
            greyed[line] = true;
        } else if matches!(state, LineState::Premise) {
            states[line] = state.clone();
        }
    }
}

fn states_for_texts(
    texts: &[String],
    alternatives: &[Vec<Option<String>>],
    min_probs: &[Option<f64>],
    count: usize,
    cache: &mut CheckCache,
    freeform: bool,
) -> Vec<LineState> {
    // The dependencies come from the main-reading derivation, taken now,
    // before any alternative reading greys a line: the lines a verdict
    // was actually judged against are the main reads, whatever an
    // alternative later does to those lines' displayed states.
    let (mut states, main_deps) = if texts.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
        let derivation = if freeform {
            crate::check::check_freeform_with_cache_and_deps(&refs, cache)
        } else {
            check_with_cache_and_deps(&refs, cache)
        };
        (derivation.0.lines, derivation.1)
    };
    if texts.len() < count {
        states.push(LineState::Unsupported(StepError::Unreadable));
        while states.len() < count {
            states.push(LineState::Unsupported(StepError::NoContext));
        }
    }
    if texts.is_empty() || alternatives.iter().all(|alts| alts.is_empty()) {
        apply_red_restrictions(&mut states, texts.len(), min_probs, &main_deps);
        return states;
    }
    let main: Vec<Verdict> = states[..texts.len()].iter().map(verdict_of).collect();
    let mut greyed = vec![false; texts.len()];
    // A hostile read can offer thousands of alternatives per line, and every
    // pair is a full checker derivation. This bounds the work: a normal read
    // spends a handful, and a very messy one greys rather than stalls. Once
    // it is spent every line is grey, because an unchecked alternative could
    // change any verdict.
    const VARIANT_CHECKS: usize = 8192;
    let mut left = VARIANT_CHECKS;
    let mut exhausted = false;
    let mut at = 0usize;
    'singles: while at < texts.len() && !greyed.iter().all(|g| *g) {
        for alt in alternatives.get(at).map(Vec::as_slice).unwrap_or(&[]) {
            if greyed.iter().all(|g| *g) {
                break;
            }
            if left == 0 {
                exhausted = true;
                break 'singles;
            }
            left -= 1;
            check_variant(texts, &[(at, alt.as_deref().unwrap_or(""))], &main, &mut states, &mut greyed, cache, freeform);
        }
        at += 1;
    }
    let mut at = 0usize;
    'pairs: while at + 1 < texts.len() && !greyed.iter().all(|g| *g) && !exhausted {
        let here = alternatives.get(at).map(Vec::as_slice).unwrap_or(&[]);
        let next = alternatives.get(at + 1).map(Vec::as_slice).unwrap_or(&[]);
        for first in here {
            if greyed.iter().all(|g| *g) {
                break;
            }
            for second in next {
                if greyed.iter().all(|g| *g) {
                    break;
                }
                if left == 0 {
                    exhausted = true;
                    break 'pairs;
                }
                left -= 1;
                let changes = [
                    (at, first.as_deref().unwrap_or("")),
                    (at + 1, second.as_deref().unwrap_or("")),
                ];
                check_variant(texts, &changes, &main, &mut states, &mut greyed, cache, freeform);
            }
        }
        at += 1;
    }
    if exhausted {
        greyed.iter_mut().for_each(|g| *g = true);
    }
    for (line, state) in states[..texts.len()].iter_mut().enumerate() {
        if greyed[line] && verdict_of(state) != Verdict::Grey {
            *state = LineState::Unsupported(StepError::AmbiguousReading);
        }
    }
    apply_red_restrictions(&mut states, texts.len(), min_probs, &main_deps);
    states
}

/// Whether the read at `at` supports a red line: it declared a minimum
/// token probability and that probability clears [`RED_MIN_PROB`]. An
/// undeclared, non-finite or out-of-range probability never does.
fn strong_enough(min_probs: &[Option<f64>], at: usize) -> bool {
    matches!(min_probs.get(at), Some(Some(p)) if p.is_finite() && (0.0..=1.0).contains(p) && *p >= RED_MIN_PROB)
}

/// Red is stricter than green. A `Wrong` or `Carried` line keeps its red
/// only when its own read clears [`RED_MIN_PROB`] and so does the read of
/// every line its verdict depended on in the main derivation (`deps`, from
/// [`crate::check::check_with_cache_and_deps`] before any alternative
/// greying): the last proven line an algebra step was judged against,
/// every scope or declaration line a scoped claim used (before or after
/// the claim), and the root of a `Carried` line. A self-contained claim
/// depended on no other line, so only its own read gates it. Strength is
/// tested on those lines whatever their displayed state. Unknown
/// dependencies fail closed: a red line whose dependency set was not
/// recorded is grey. A `Carried` line whose root is grey for any reason
/// (weak, isolated, or an ambiguous reading) is grey too, never red
/// attributed to a root that does not show. Otherwise a gated line is
/// grey as `WeakReading`. Then an isolated wrong gives way too: a `Wrong`
/// line directly followed by a `Recovered` line is grey as
/// `IsolatedWrong`, because the next line follows from the last proven
/// line before it, so this line was misread or the writer already
/// corrected it. A `Wrong` followed by `Carried` stays red, and the last
/// line has no next line yet, so it stays red when its reads are strong.
/// This lives here, not in `check::check`, so the checker keeps reporting
/// the pure derivation states the typed path and checkbench rely on; only
/// what a handwriting read may show is restricted. Green lines are never
/// touched, and no colour is ever created or flipped: only red can
/// become grey here.
fn apply_red_restrictions(
    states: &mut [LineState],
    texts: usize,
    min_probs: &[Option<f64>],
    deps: &[Option<Vec<usize>>],
) {
    // In line order, so a root greyed here greys the `Carried` lines that
    // blame it when their turn comes.
    for line in 0..texts {
        if matches!(states[line], LineState::Wrong { .. } | LineState::Carried { .. }) {
            let deps_strong = deps
                .get(line)
                .and_then(|known| known.as_ref())
                .is_some_and(|set| set.iter().all(|&at| strong_enough(min_probs, at)));
            let root_shown = match states[line] {
                LineState::Carried { root, .. } => {
                    !matches!(states.get(root), Some(LineState::Unsupported(_)))
                }
                _ => true,
            };
            if !strong_enough(min_probs, line) || !deps_strong || !root_shown {
                states[line] = LineState::Unsupported(StepError::WeakReading);
            }
        }
    }
    for line in 0..texts {
        if matches!(states[line], LineState::Wrong { .. })
            && matches!(states.get(line + 1), Some(LineState::Recovered))
        {
            states[line] = LineState::Unsupported(StepError::IsolatedWrong);
        }
    }
    // Fail safe to the end: no `Carried` line may stay red on a root that
    // the passes above (or the agreement check before them) greyed.
    for line in 0..texts {
        if let LineState::Carried { root, .. } = states[line] {
            if matches!(states.get(root), Some(LineState::Unsupported(_))) {
                states[line] = LineState::Unsupported(StepError::WeakReading);
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Right,
    Wrong,
    DomainOnly,
    Grey,
}

fn verdict_of(state: &LineState) -> Verdict {
    match state {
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
        | LineState::Given
        | LineState::Discrete
        | LineState::Probability
        | LineState::Stats
        | LineState::LongDivision
        | LineState::Premise => Verdict::Right,
        LineState::Wrong { .. } | LineState::Carried { .. } => Verdict::Wrong,
        LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => Verdict::DomainOnly,
        LineState::Unsupported(_) => Verdict::Grey,
    }
}

/// One line's alternatives after translation under the declared format,
/// aligned with its main transcript. An alternative that translates to
/// the main text is formatting-only and drops out; duplicates drop out;
/// one that cannot be translated stays as `None`, a plausible reading
fn translated_alternatives(raw: &[String], format: TextFormat, main: &str) -> Vec<Option<String>> {
    let mut kept = Vec::new();
    let mut seen = HashSet::new();
    for alt in raw {
        let translated = canonical(format, alt);
        if translated.as_deref() != Some(main) && seen.insert(translated.clone()) {
            kept.push(translated);
        }
    }
    kept
}

/// A read as the checker takes it: its transcript and alternatives in the
/// exact notation, its strength unchanged, and unsure when it has no
/// transcript. An alternative with no translation stays as an empty one,
/// which has none in the exact notation either.
fn exact_read(read: &Read, format: TextFormat) -> Read {
    let Some(text) = transcript(read, format) else { return Read::unsure() };
    let alternatives = translated_alternatives(&read.alternatives, format, &text).into_iter().map(Option::unwrap_or_default).collect();
    Read { alternatives, min_prob: read.min_prob, ..Read::sure(text) }
}

/// The reads of one question in the exact notation, with every line the
/// writer typed in place of its read.
pub(crate) fn with_stated(reads: &[Read], format: TextFormat, stated: &[Option<String>]) -> Vec<Read> {
    reads
        .iter()
        .enumerate()
        .map(|(l, read)| match stated.get(l) {
            Some(Some(said)) => typed(said),
            _ => exact_read(read, format),
        })
        .collect()
}

/// The outcome for reads returned from outside core. Only confident
/// transcripts reach the checker; the first unsure row ends the prefix and
/// every row after it stays grey. Alternatives on the confident prefix
/// take part in the agreement check exactly as on the cached path.
///
/// This is a pure function of the reads, the declared format and `cache`:
/// it touches no app state, so a shell's reader worker can run it between
/// reading a batch and handing the outcome back for the app to apply. The
/// cache only ever holds step and claim results keyed by their exact
/// texts, so a warm cache gives the same states as a fresh one; it stays
/// bounded by its own caps. A worker keeps one cache for its lifetime and
/// passes it to every batch.
pub fn outcome_from_reads_cached(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
) -> Outcome {
    outcome_with_premise_cached(reads, format, cache, None)
}

/// [`outcome_from_reads_cached`] with the question's accepted printed
/// premise as the previous line. The premise is exact PDF text-layer text
/// (translated as [`TextFormat::Exact`], never the reader's LaTeX format),
/// carries probability 1.0 (it is read from the file, not recognised), and its
/// own state is stripped from the outcome. When no ink line was read, or
/// the premise cannot be translated, it takes no part and the ink stays
/// grey exactly as without one.
pub fn outcome_with_premise_cached(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
    premise: Option<&str>,
) -> Outcome {
    outcome_with_options_cached(reads, format, cache, premise, false)
}

/// Like [`outcome_with_premise_cached`], enabling independent closed
/// arithmetic and polynomial checking when `freeform` is true (blank-note auto regions).
pub fn outcome_with_options_cached(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
    premise: Option<&str>,
    freeform: bool,
) -> Outcome {
    outcome_with_options_and_blocks_cached(reads, format, cache, premise, freeform, None)
}

/// Checks reads with optional freeform spatial block ids so separate columns
/// or vertically gapped problems on a blank page never share derivation state.
pub fn outcome_with_options_and_blocks_cached(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
    premise: Option<&str>,
    freeform: bool,
    freeform_blocks: Option<&Layout>,
) -> Outcome {
    let premise = premise
        .and_then(|t| canonical(TextFormat::Exact, t))
        .filter(|_| {
            reads
                .iter()
                .next()
                .is_some_and(|r| transcript(r, format).is_some())
        });
    let Some(premise) = premise else {
        return outcome_inner(reads, format, cache, freeform, freeform_blocks);
    };
    // Full path: premise (already canonical) first, then the ink reads.
    let mut texts = vec![premise];
    let mut alternatives: Vec<Vec<Option<String>>> = vec![Vec::new()];
    let mut min_probs: Vec<Option<f64>> = vec![Some(1.0)];
    for read in reads {
        let Some(text) = transcript(read, format) else {
            break;
        };
        let raw: Vec<String> = read.alternatives.clone();
        alternatives.push(translated_alternatives(&raw, format, &text));
        texts.push(text);
        min_probs.push(read.min_prob);
    }
    let ink_texts: Vec<String> = texts[1..].to_vec();
    let states = states_for_texts(&texts, &alternatives, &min_probs, reads.len() + 1, cache, freeform);
    let mut answers = crate::live::answers(&texts, &alternatives, &vec![freeform; texts.len()]);
    answers.drain(..1);
    Outcome {
        states: strip_premise(states),
        texts: ink_texts,
        answers,
        reads: reads.iter().map(|read| exact_read(read, format)).collect(),
    }
}

fn outcome_inner(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
    freeform: bool,
    freeform_blocks: Option<&Layout>,
) -> Outcome {
    if freeform {
        return outcome_freeform(reads, format, cache, freeform_blocks);
    }
    let mut texts = Vec::new();
    let mut alternatives: Vec<Vec<Option<String>>> = Vec::new();
    let mut min_probs: Vec<Option<f64>> = Vec::new();
    for read in reads {
        let Some(text) = transcript(read, format) else { break };
        let raw: Vec<String> = read.alternatives.clone();
        alternatives.push(translated_alternatives(&raw, format, &text));
        texts.push(text);
        min_probs.push(read.min_prob);
    }
    let states = states_for_texts(&texts, &alternatives, &min_probs, reads.len(), cache, false);
    let answers = crate::live::answers(&texts, &alternatives, &[]);
    let reads = reads.iter().map(|read| exact_read(read, format)).collect();
    Outcome { states, texts, answers, reads }
}

/// Checks a blank freeform page partitioned by spatial block ids (when given)
/// and further split into contiguous readable segments separated by unreadable
/// reads, so neither an unreadable line nor an independent column/problem
/// blocks or corrupts another problem on the page.
fn outcome_freeform(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
    freeform_blocks: Option<&Layout>,
) -> Outcome {
    let n = reads.len();
    let mut texts = Vec::with_capacity(n);
    let mut alternatives: Vec<Vec<Option<String>>> = Vec::with_capacity(n);
    let mut min_probs = Vec::with_capacity(n);
    for read in reads {
        if let Some(text) = transcript(read, format) {
            alternatives.push(translated_alternatives(&read.alternatives, format, &text));
            texts.push(text);
            min_probs.push(read.min_prob);
        } else {
            alternatives.push(Vec::new());
            texts.push(String::new());
            min_probs.push(None);
        }
    }
    let states = states_for_freeform_blocks(&texts, &alternatives, &min_probs, freeform_blocks, cache);
    let mut answers = crate::live::answers(&texts, &alternatives, &vec![true; texts.len()]);
    hush_torn(&mut answers, &texts, freeform_blocks);
    let reads = reads.iter().map(|read| exact_read(read, format)).collect();
    Outcome { states, texts, answers, reads }
}

fn block_index_lists(len: usize, blocks: Option<&Layout>) -> Vec<Vec<usize>> {
    let Some(blocks) = blocks.filter(|b| b.len() == len) else {
        return if len == 0 { Vec::new() } else { vec![(0..len).collect()] };
    };
    let mut order: Vec<usize> = Vec::new();
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (idx, &b) in blocks.iter().enumerate() {
        if let Some(slot) = order.iter().position(|&id| id == b) {
            groups[slot].push(idx);
        } else {
            order.push(b);
            groups.push(vec![idx]);
        }
    }
    groups
}

/// The lines of a blank page that are only pieces of a row its grouping cut
/// at a wide gap: `5 +` and `1 = 6` from `5 + 1 = 6`. Two whole equations
/// side by side leave no operator hanging between them, so they stay lines.
/// So does a line the writer typed the rest of its row into: the pieces
/// beside it are then said already.
fn torn_pieces(texts: &[String], layout: Option<&Layout>) -> Vec<usize> {
    let relation = |c: char| "=<>≤≥≠≈→".contains(c);
    let operator = |c: char| "+*×·/÷^".contains(c);
    let minus = |c: char| "-−±".contains(c);
    let n = texts.len();
    let layout = layout.filter(|layout| layout.len() == n && layout.typed.len() == n);
    let texts: Vec<String> = texts.iter().map(|text| text.split_whitespace().collect()).collect();
    let left = |i: usize| layout.and_then(|layout| layout.left[i]);
    let typed = |i: usize| layout.is_some_and(|layout| layout.typed[i]);
    // Unread, and narrow enough to be the sign between its neighbours.
    let sign = |i: usize| texts[i].is_empty() && layout.is_some_and(|layout| layout.small[i]);
    // A typed line that also says this part of its row.
    let says = |i: usize, part: &str| typed(i) && !part.is_empty() && part.len() < texts[i].len();
    let mut torn = vec![false; n];
    let (mut says_left, mut says_right) = (vec![false; n], vec![false; n]);
    for i in 0..n {
        // What the row says from each line further left up to this one, but
        // for this one and but for that one.
        let (mut before, mut after) = (String::new(), texts[i].clone());
        let mut row = vec![i];
        while let Some(l) = left(row[row.len() - 1]) {
            before.insert_str(0, &texts[l]);
            row.push(l);
            if says(i, &before) && texts[i].starts_with(&before) {
                says_left[i] = true;
                row[1..].iter().for_each(|&piece| torn[piece] = true);
            }
            if says(l, &after) && texts[l].ends_with(&after) {
                says_right[l] = true;
                row[..row.len() - 1].iter().for_each(|&piece| torn[piece] = true);
            }
            after.insert_str(0, &texts[l]);
        }
    }
    for (i, text) in texts.iter().enumerate() {
        let beside = left(i);
        let before = beside.map_or("", |l| texts[l].as_str());
        // A minus may also open an equation of its own (`-x = 3`), but
        // beside other work nothing tells the two apart.
        let hangs = text.starts_with(operator)
            || before.ends_with(|c| operator(c) || minus(c))
            || text.starts_with(minus) && !before.is_empty() && !is_label(before);
        // `=` beside a whole equation goes on from the line above it.
        let goes_on = text.starts_with(relation) && !before.is_empty() && !before.contains(relation);
        // Beside a typed line, an unread one is a sign only between two.
        let after_sign = beside.is_some_and(|l| sign(l) && (!typed(i) || left(l).is_some()));
        torn[i] |= (hangs || goes_on || after_sign) && !says_left[i];
        if let Some(l) = beside {
            let before_sign = sign(i) && (!typed(l) || (0..n).any(|r| left(r) == Some(i)));
            torn[l] |= (hangs || before_sign) && !says_right[l];
        }
    }
    (0..n).filter(|&i| torn[i] && !texts[i].is_empty()).collect()
}

/// Whether text beside an equation numbers it, as `(a)`, `2)` or `1.` does.
fn is_label(text: &str) -> bool {
    let name = text.trim_start_matches('(').trim_end_matches([')', '.']);
    name.len() < text.len() && name.len() <= 2 && name.chars().all(|c| c.is_ascii_alphanumeric())
}

/// Takes back the live answers of [`torn_pieces`]: `1 =` after `10 -` is not 1.
fn hush_torn(answers: &mut [Option<String>], texts: &[String], layout: Option<&Layout>) {
    for torn in torn_pieces(texts, layout) {
        answers[torn] = None;
    }
}

fn states_for_freeform_blocks(
    texts: &[String],
    alternatives: &[Vec<Option<String>>],
    min_probs: &[Option<f64>],
    blocks: Option<&Layout>,
    cache: &mut CheckCache,
) -> Vec<LineState> {
    let n = texts.len();
    let mut states = vec![LineState::Unsupported(StepError::Unreadable); n];
    // A piece of a row says nothing on its own, so it is neither judged nor
    // the line before another.
    let mut whole: Vec<bool> = texts.iter().map(|text| !text.is_empty()).collect();
    for torn in torn_pieces(texts, blocks) {
        whole[torn] = false;
        states[torn] = LineState::Unsupported(StepError::TornRow);
    }
    for group in block_index_lists(n, blocks) {
        let mut pos = 0;
        while pos < group.len() {
            let first_idx = group[pos];
            if !whole[first_idx] {
                pos += 1;
                continue;
            }
            let mut seg_indices = vec![first_idx];
            let mut seg_texts = vec![texts[first_idx].clone()];
            let mut seg_alts = vec![alternatives[first_idx].clone()];
            let mut seg_probs = vec![min_probs[first_idx]];
            let mut end = pos + 1;
            while end < group.len() {
                let idx = group[end];
                if !whole[idx] {
                    break;
                }
                seg_indices.push(idx);
                seg_texts.push(texts[idx].clone());
                seg_alts.push(alternatives[idx].clone());
                seg_probs.push(min_probs[idx]);
                end += 1;
            }
            let seg_states =
                states_for_texts(&seg_texts, &seg_alts, &seg_probs, seg_texts.len(), cache, true);
            for (k, state) in seg_states.into_iter().enumerate() {
                let orig = seg_indices[k];
                states[orig] = match state {
                    LineState::Carried {
                        root,
                        counterexample,
                    } => LineState::Carried {
                        root: seg_indices[root],
                        counterexample,
                    },
                    other => other,
                };
            }
            pos = end;
        }
    }
    states
}

/// Drops the premise's own state (index 0) from a derivation made with
/// the premise prepended, renumbering carried roots onto the ink lines.
/// A line carried by the premise's own wrongness has no ink root left
/// and goes grey instead.
fn strip_premise(states: Vec<LineState>) -> Vec<LineState> {
    let mut iter = states.into_iter();
    let _ = iter.next();
    iter.map(|s| match s {
        LineState::Carried { root: 0, .. } => LineState::Unsupported(StepError::WeakReading),
        LineState::Carried {
            root,
            counterexample,
        } => LineState::Carried {
            root: root - 1,
            counterexample,
        },
        other => other,
    })
    .collect()
}

/// [`outcome_from_reads_cached`] with a fresh cache, for callers that
/// check on the spot. Same states either way; only the reuse differs.
#[allow(dead_code)] // kept for tests and shells without a premise
pub(crate) fn outcome_from_reads(reads: &[Read], format: TextFormat) -> Outcome {
    outcome_from_reads_cached(reads, format, &mut CheckCache::new())
}

pub(crate) type LineBatchInputs = (Vec<Option<Input>>, Option<Layout>);

/// Returns a question's reader inputs and, for blank freeform (`auto`) pages,
/// the spatial block id per grouped line.
pub(crate) fn inputs_and_blocks(note: &Note, q: usize) -> Option<LineBatchInputs> {
    if let Some((cell_inputs, _)) = scaffold_batch(note, q) {
        return Some((cell_inputs, None));
    }
    let (strokes, groups) = question_lines(note, q);
    if groups.is_empty() {
        return None;
    }
    let blocks = note.questions.get(q).is_some_and(|qq| qq.auto).then(|| layout(note, q));
    Some((groups.iter().map(|g| build(&strokes, g).ok()).collect(), blocks))
}

/// How the lines of a blank page's question sit, and which were typed over.
pub(crate) fn layout(note: &Note, q: usize) -> Layout {
    let mut layout = crate::lines::freeform_blocks(&note.rows(q).groups);
    layout.typed = note.stated(q).iter().map(Option::is_some).collect();
    layout
}

/// The per-cell reader inputs for a question's long-division scaffold,
/// with the assembly descriptor a shell batch carries. Each cell's
/// input rasterizes only that cell's ink at the cell's own bounds, so
/// the reader sees one number at a time and the cell the user placed
/// it in supplies its role. A stroke belongs to the cell holding its
/// middle. `None` outside a scaffold question (scripts never carry one).
pub fn scaffold_batch(note: &Note, q: usize) -> Option<(Vec<Option<Input>>, ScaffoldBatch)> {
    let question = note.questions.get(q)?;
    if !question.alive || question.script.is_some() {
        return None;
    }
    let scaffold = question.division?;
    let (strokes, groups) = question_lines(note, q);
    let cells = scaffold.cells(question.frame);
    // Which grouped line each stroke fell into, for the descriptor.
    let mut line_of = vec![usize::MAX; strokes.len()];
    for (l, g) in groups.iter().enumerate() {
        for &i in &g.strokes {
            line_of[i] = l;
        }
    }
    let mut cell_strokes: Vec<Vec<usize>> = vec![Vec::new(); cells.len()];
    for (i, s) in strokes.iter().enumerate() {
        let [x, y] = s.middle();
        if let Some(c) = scaffold.cell_at(question.frame, x, y) {
            cell_strokes[c].push(i);
        }
    }
    let mut cell_inputs = Vec::with_capacity(cells.len());
    let mut cell_lines = Vec::with_capacity(cells.len());
    let mut cell_ink = Vec::with_capacity(cells.len());
    for (c, (_, rect)) in cells.iter().enumerate() {
        cell_ink.push(!cell_strokes[c].is_empty());
        let mut touching: Vec<usize> = cell_strokes[c].iter().map(|&i| line_of[i]).filter(|&l| l != usize::MAX).collect();
        touching.sort_unstable();
        touching.dedup();
        cell_lines.push(touching);
        // Union the cell rect with the strokes assigned to it so any digit
        // tail overhanging the cell edge still fits inside the raster instead
        // of being clipped at the bitmap border.
        let (mut left, mut right, mut top, mut bottom) =
            (rect.x, rect.x + rect.w, rect.y, rect.y + rect.h);
        for &i in &cell_strokes[c] {
            let b = strokes[i].bounds;
            left = left.min(b.x);
            right = right.max(b.right());
            top = top.min(b.y);
            bottom = bottom.max(b.bottom());
        }
        let group = Group {
            strokes: cell_strokes[c].clone(),
            left,
            right,
            top,
            bottom,
            fingerprint: 0,
        };
        cell_inputs.push(build(&strokes, &group).ok());
    }
    Some((
        cell_inputs,
        ScaffoldBatch { kind: scaffold.kind, lines: groups.len(), cell_lines, cell_ink },
    ))
}

/// Judges one scaffold batch's cell reads exactly (CHK-10) and maps the
/// cell verdicts onto the question's grouped lines. A grouped line
/// takes the first wrong cell touching it, else grey if any touching
/// cell is grey, else green when a touching cell is right; a line no
/// cell touches (ink outside the scaffold) is grey. Red needs every
/// inked cell's read at [`RED_MIN_PROB`] or better, and every cell's
/// single-cell and joint 2-cell plausible alternatives must leave the
/// record's verdicts unchanged, or the affected cells stay grey.
pub fn scaffold_outcome(reads: &[Read], format: TextFormat, batch: &ScaffoldBatch) -> Outcome {
    fn parsed_of(reads: &[Read], format: TextFormat) -> Vec<Option<(i64, String)>> {
        reads.iter().map(|r| transcript(r, format).and_then(|t| parse_cell(&t))).collect()
    }
    fn judge(parsed: &[Option<(i64, String)>], kind: DivKind) -> Vec<CellVerdict> {
        let value = |i: usize| parsed.get(i).and_then(|p| p.as_ref().map(|(v, _)| *v));
        match kind {
            DivKind::Bracket => {
                let dividend = parsed.get(1).and_then(|p| p.as_ref().map(|(v, d)| (*v, d.as_str())));
                let steps: Vec<(Option<i64>, Option<i64>)> =
                    (0..).map(|i| (value(3 + 2 * i), value(4 + 2 * i))).take(parsed.len().saturating_sub(3) / 2).collect();
                check_bracket(value(0), dividend, value(2), &steps)
            }
            DivKind::Partial => {
                let chunks: Vec<(Option<i64>, Option<i64>)> =
                    (0..).map(|i| (value(4 + 2 * i), value(5 + 2 * i))).take(parsed.len().saturating_sub(4) / 2).collect();
                check_partial(value(0), value(1), value(2), value(3), &chunks)
            }
        }
    }
    let min_cells = match batch.kind {
        DivKind::Bracket => 3,
        DivKind::Partial => 4,
    };
    if reads.len() < min_cells
        || batch.cell_ink.len() < reads.len()
        || batch.cell_lines.len() < reads.len()
    {
        return Outcome {
            states: vec![LineState::Unsupported(StepError::LongDivisionForm); batch.lines],
            texts: vec![String::new(); batch.lines],
            answers: vec![None; batch.lines],
            reads: Vec::new(),
        };
    }
    let transcripts: Vec<Option<String>> = reads.iter().map(|r| transcript(r, format)).collect();
    let parsed = parsed_of(reads, format);
    let mut verdicts = judge(&parsed, batch.kind);
    if verdicts.len() < reads.len() {
        verdicts.resize(reads.len(), CellVerdict::Grey);
    }
    // Parse and deduplicate each cell's alternatives once, dropping only those
    // that parse identically to the main cell value.
    let cell_alts: Vec<Vec<Option<(i64, String)>>> = reads
        .iter()
        .enumerate()
        .map(|(i, read)| {
            let mut alts = Vec::new();
            for alt in &read.alternatives {
                let p = canonical(format, alt).and_then(|t| parse_cell(&t));
                if p != parsed[i] && !alts.contains(&p) {
                    alts.push(p);
                }
            }
            alts
        })
        .collect();
    // Alternative readings: test every single-cell alternative and every joint
    // 2-cell pair of alternatives (e.g. Divisor + Dividend) under a shared
    // check budget. Any cell whose verdict moves in any checked variant stays
    // grey; exhausting the budget fails closed by greying every cell.
    const SCAFFOLD_VARIANT_CHECKS: usize = 8192;
    let mut left = SCAFFOLD_VARIANT_CHECKS;
    let mut exhausted = false;
    let mut ambiguous = vec![false; verdicts.len()];
    let mut variant = parsed.clone();
    'singles: for i in 0..reads.len() {
        if ambiguous.iter().all(|a| *a) {
            break;
        }
        let saved = variant[i].clone();
        for alt in &cell_alts[i] {
            if ambiguous.iter().all(|a| *a) {
                break;
            }
            if left == 0 {
                exhausted = true;
                break 'singles;
            }
            left -= 1;
            variant[i] = alt.clone();
            let moved = judge(&variant, batch.kind);
            for (j, (a, b)) in moved.iter().zip(&verdicts).enumerate() {
                if a != b {
                    ambiguous[j] = true;
                }
            }
        }
        variant[i] = saved;
    }
    'pairs: for i in 0..reads.len() {
        if exhausted || ambiguous.iter().all(|a| *a) {
            break;
        }
        if cell_alts[i].is_empty() {
            continue;
        }
        let saved_i = variant[i].clone();
        for j in (i + 1)..reads.len() {
            if ambiguous.iter().all(|a| *a) {
                break 'pairs;
            }
            if cell_alts[j].is_empty() {
                continue;
            }
            let saved_j = variant[j].clone();
            for alt_i in &cell_alts[i] {
                variant[i] = alt_i.clone();
                for alt_j in &cell_alts[j] {
                    if ambiguous.iter().all(|a| *a) {
                        variant[j] = saved_j;
                        variant[i] = saved_i;
                        break 'pairs;
                    }
                    if left == 0 {
                        exhausted = true;
                        variant[j] = saved_j;
                        variant[i] = saved_i;
                        break 'pairs;
                    }
                    left -= 1;
                    variant[j] = alt_j.clone();
                    let moved = judge(&variant, batch.kind);
                    for (k, (a, b)) in moved.iter().zip(&verdicts).enumerate() {
                        if a != b {
                            ambiguous[k] = true;
                        }
                    }
                }
            }
            variant[j] = saved_j;
        }
        variant[i] = saved_i;
    }
    if exhausted {
        ambiguous.fill(true);
    }
    // Red's confidence bar, applied to the whole record: one weak cell
    // can change what every other cell should hold.
    let strong = reads.iter().zip(&batch.cell_ink).zip(&transcripts).all(|((r, ink), text)| {
        !ink
            || text.is_none()
            || r.min_prob
                .is_some_and(|prob| prob.is_finite() && (0.0..=1.0).contains(&prob) && prob >= RED_MIN_PROB)
    });
    let weak_red: Vec<bool> = verdicts
        .iter()
        .map(|v| !strong && matches!(v, CellVerdict::Wrong(_)))
        .collect();
    for (i, v) in verdicts.iter_mut().enumerate() {
        if weak_red[i] || ambiguous[i] {
            *v = CellVerdict::Grey;
        }
    }
    let grey_reason = |i: usize| -> StepError {
        if ambiguous.get(i).copied().unwrap_or(false) {
            StepError::AmbiguousReading
        } else if weak_red.get(i).copied().unwrap_or(false) {
            StepError::WeakReading
        } else if !batch.cell_ink.get(i).copied().unwrap_or(false) {
            StepError::LongDivisionForm
        } else if transcripts.get(i).is_none_or(Option::is_none)
            || parsed.get(i).is_none_or(Option::is_none)
        {
            StepError::Unreadable
        } else {
            StepError::LongDivisionForm
        }
    };
    let mut states = vec![LineState::Unsupported(StepError::LongDivisionForm); batch.lines];
    let mut texts = vec![String::new(); batch.lines];
    for (l, state) in states.iter_mut().enumerate() {
        let touching: Vec<usize> = batch
            .cell_lines
            .iter()
            .enumerate()
            .take(verdicts.len())
            .filter(|(_, lines)| lines.contains(&l))
            .map(|(i, _)| i)
            .collect();
        if touching.is_empty() {
            continue;
        }
        texts[l] = touching
            .iter()
            .filter_map(|&i| transcripts.get(i).and_then(Clone::clone))
            .collect::<Vec<_>>()
            .join(" ");
        if let Some(i) = touching.iter().copied().find(|&i| matches!(verdicts[i], CellVerdict::Wrong(_))) {
            let CellVerdict::Wrong(evidence) = &verdicts[i] else { unreachable!() };
            *state = LineState::Wrong { counterexample: crate::math::Counterexample::long_division(evidence.clone()) };
        } else if let Some(i) = touching.iter().copied().find(|&i| matches!(verdicts[i], CellVerdict::Grey)) {
            *state = LineState::Unsupported(grey_reason(i));
        } else {
            *state = LineState::LongDivision;
        }
    }
    let answers = vec![None; texts.len()];
    Outcome { states, texts, answers, reads: Vec::new() }
}

/// The checked outcome for one shell batch: a scaffold batch assembles
/// from its cell reads, every other batch goes through the line
/// derivation exactly as [`outcome_from_reads_cached`] does, with the
/// lines the writer typed in place of their reads. Shells
/// decide nothing here; they hand core the batch and its reads.
pub fn outcome_from_batch_cached(
    batch: &Batch,
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
) -> Outcome {
    match &batch.scaffold {
        Some(scaffold) => scaffold_outcome(reads, format, scaffold),
        None => outcome_with_options_and_blocks_cached(
            &with_stated(reads, format, &batch.stated),
            TextFormat::Exact,
            cache,
            batch.premise.as_deref(),
            batch.freeform,
            batch.freeform_blocks.as_ref(),
        ),
    }
}

fn question_lines(note: &Note, q: usize) -> (Vec<&Item>, Vec<Group>) {
    if note.questions.get(q).is_none_or(|q| !q.alive) {
        return (Vec::new(), Vec::new());
    }
    let rows = note.rows(q);
    let items = note.items();
    let strokes: Vec<&Item> = rows.ids.iter().map(|&k| &items[k]).collect();
    (strokes, rows.groups.clone())
}

#[allow(clippy::too_many_arguments)]
fn proof_key(
    reader: u32,
    format: TextFormat,
    texts: &[String],
    alternatives: &[Vec<String>],
    min_probs: &[Option<f64>],
    count: usize,
    freeform: bool,
    freeform_blocks: Option<Vec<usize>>,
) -> ProofKey {
    ProofKey {
        reader,
        format: match format {
            TextFormat::Exact => 1,
            TextFormat::Latex => 2,
        },
        transcript: TRANSCRIPT_VERSION,
        checker: CHECKER_VERSION,
        texts: texts.to_vec(),
        alternatives: alternatives.to_vec(),
        min_probs: min_probs.iter().map(|p| p.map(f64::to_bits)).collect(),
        count,
        freeform,
        freeform_blocks,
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
        n.questions.push(Question { frame: rect(20.0, 20.0, 400.0, 300.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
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
        n.items_mut().push(item);
    }

    fn fixture(note: &Note, reads: &[Read]) -> Fixture {
        Fixture::for_lines(note, 0, reads)
    }

    /// A sure read that declares a strength clearing [`RED_MIN_PROB`], so
    /// a line it proves wrong may show red. Plain `Read::sure` reads
    /// declare no probability and can never show red.
    fn strong(text: &str) -> Read {
        Read::sure(text).with_min_prob(0.99)
    }

    /// A sure read below the red bar: it may show green, never red.
    fn weak(text: &str) -> Read {
        Read::sure(text).with_min_prob(0.92)
    }

    fn move_line(n: &mut Note, line: usize, dx: f32, dy: f32) {
        let items = n.items_mut();
        let Body::Ink { points, .. } = &mut items[line].body else { panic!("ink") };
        for p in points {
            p.x += dx;
            p.y += dy;
        }
        items[line].bounds.x += dx;
        items[line].bounds.y += dy;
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
        let mut reader = fixture(&n, &[strong("2x+6=14"), strong("2x=8"), strong("x=5")]);
        assert!(matches!(read_question(&n, 0, &mut reader)[2], LineState::Wrong { .. }));
    }

    #[test]
    fn reader_trig_given_lines_use_the_quantity_lane() {
        let n = note();
        // One exact value leaves the quadrant undecided, so the right
        // magnitude with either sign stays grey.
        let mut reader = fixture(&n, &[strong("sin(a)=3/5"), strong("cos(a)=4/5")]);
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise);
        assert!(
            matches!(states[1], LineState::Unsupported(_)),
            "an undecided sign stays grey: {states:?}"
        );
        // The given's own reciprocal keeps its exact sign.
        let mut reader = fixture(&n, &[strong("sin(a)=3/5"), strong("csc(a)=5/3")]);
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[1], LineState::Proven);
        let mut reader = fixture(&n, &[strong("sin(a)=3/5"), strong("csc(a)=-5/3")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(states[1], LineState::Wrong { .. }));
        // The other undecided-sign forms stay grey too.
        let mut reader = fixture(&n, &[strong("sin(a)=3/5"), strong("cos(a)=-4/5")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(states[1], LineState::Unsupported(_)));
        let mut reader = fixture(&n, &[strong("sin(a)=3/5"), strong("tan(a)=3/4")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(states[1], LineState::Unsupported(_)));
        // A wrong magnitude is red with the exact values.
        let mut reader = fixture(&n, &[strong("sin(a)=3/5"), strong("cos(a)=3/5")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(states[1], LineState::Wrong { .. }));
    }

    #[test]
    fn reader_sequence_lists_and_claims_use_the_sequence_lane() {
        let n = note();
        // A list has no `=` and no unit token, so the quantity pre-filter
        // skips it. The sequence lane must still read it as context.
        let mut reader = fixture(&n, &[strong("2, 5, 8, 11")]);
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise, "{states:?}");
        // A sequence relation with no unit-ish token reaches its own lane.
        let mut reader = fixture(&n, &[strong("2, 5, 8, 11"), strong("a_n = 3n - 1")]);
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise, "{states:?}");
        assert_eq!(
            states[1],
            LineState::Series {
                result: crate::math::SeriesResult::NthTerm { name: 'a' }
            },
            "{states:?}"
        );
        // Sequence edges are context, and the claim is still proven.
        let mut reader = fixture(
            &n,
            &[strong("a_1 = 2"), strong("d = 3"), strong("a_n = 3n - 1")],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise, "{states:?}");
        assert_eq!(states[1], LineState::Premise, "{states:?}");
        assert_eq!(
            states[2],
            LineState::Series {
                result: crate::math::SeriesResult::NthTerm { name: 'a' }
            },
            "{states:?}"
        );
    }

    #[test]
    fn reader_sequence_edges_and_quantity_tokens_coexist() {
        let mut n = note();
        add_line(&mut n, 0, 250.0);
        add_line(&mut n, 0, 300.0);
        let mut reader = fixture(
            &n,
            &[
                strong("a_1 = 2"),
                strong("d = 3"),
                strong("a_n = 3n - 1"),
                strong("r = 3 m"),
                strong("A = pi*r^2"),
            ],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise, "{states:?}");
        assert_eq!(states[1], LineState::Premise, "{states:?}");
        assert_eq!(
            states[2],
            LineState::Series {
                result: crate::math::SeriesResult::NthTerm { name: 'a' }
            },
            "{states:?}"
        );
        assert!(matches!(states[3], LineState::Unsupported(_)), "{states:?}");
        assert!(matches!(states[4], LineState::Unsupported(_)), "{states:?}");
    }

    #[test]
    fn reader_sequence_parameters_used_by_quantities_are_definitions() {
        // A sequence parameter that a quantity formula uses is still a
        // quantity definition: the sequence facts must not skip it.
        let n = note();
        let mut reader = fixture(
            &n,
            &[strong("r = 3"), strong("A = pi*r^2"), strong("A = 9*pi")],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise, "{states:?}");
        assert_eq!(states[1], LineState::Premise, "{states:?}");
        assert_eq!(states[2], LineState::Proven, "{states:?}");
        // A repeated sequence parameter is a quantity conflict, not context.
        let n = note();
        let mut reader = fixture(
            &n,
            &[strong("r = 3"), strong("r = 4"), strong("A = pi*r^2")],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(
            states[1],
            LineState::Unsupported(StepError::ConflictingQuantity),
            "{states:?}"
        );
    }

    #[test]
    fn a_one_sided_unit_line_stays_grey_in_a_reader_box() {
        let n = note();
        let mut reader = fixture(&n, &[strong("m=2"), strong("2 m=10")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(
            !matches!(states[1], LineState::Proven | LineState::Wrong { .. }),
            "a one-sided unit line must not become a scalar verdict: {states:?}"
        );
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
        // The third line is wrong another way, so the second line is a
        // carried root, not an isolated wrong the third line recovers
        // from (which would grey it).
        let mut reader = fixture(&n, &[strong("1/2 = 0.5"), strong("1/2 = 0.6"), strong("1/2 = 0.7")]);
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(
            &states[1],
            LineState::Wrong { counterexample }
                if counterexample.number_pair() == Some((Rational::new(1, 2).unwrap(), Rational::new(3, 5).unwrap()))
        ));
        assert!(matches!(states[2], LineState::Carried { .. }));
    }

    #[test]
    fn confident_identity_transcripts_are_checked_exactly() {
        let n = note();
        let mut reader = fixture(
            &n,
            &[strong("(x+1)(x-1)"), strong("x^2-1"), strong("(x+1)^2")],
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
        n.questions.push(Question { frame: rect(450.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        add_line(&mut n, 1, 60.0);
        let mut reader = fixture(&n, &[strong("2x+6=14"), strong("2x=8"), strong("x=4")]);
        assert!(reader.set_line(&n, 1, 0, Read::sure("3x=9")));
        let mut cache = Cache::new();
        let first = cache.read_question(&n, 0, &mut reader);
        assert_eq!(first, [LineState::Premise, LineState::Proven, LineState::Proven]);
        assert_eq!(cache.read_question(&n, 1, &mut reader), [LineState::Premise]);
        assert_eq!(cache.stats(), Stats { reads: 4, proofs: 2 });

        move_line(&mut n, 2, 25.0, 0.0);
        assert!(reader.set_line(&n, 0, 2, strong("x=5")));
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
        let mut reader = fixture(&n, &[strong("2x+6=14"), strong("2x=8"), strong("x=5")]);
        let mut cache = Cache::new();
        let before = cache.read_question(&n, 0, &mut reader);
        assert!(matches!(before[2], LineState::Wrong { .. }));

        n.items_mut()[2].alive = false;
        assert_eq!(cache.read_question(&n, 0, &mut reader), [LineState::Premise, LineState::Proven]);
        n.items_mut()[2].alive = true;
        assert_eq!(cache.read_question(&n, 0, &mut reader), before);

        // Move the wrong line to the top; its transcript follows its ink.
        move_line(&mut n, 2, 0.0, -180.0);
        assert!(reader.set_line(&n, 0, 0, strong("x=5")));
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
        let mut reader = fixture(
            &n,
            &[Read::sure("2x+6=14"), Read::sure("2x=8"), Read::sure("x=4")],
        );
        n.questions.push(Question { frame: rect(450.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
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
        let texts = [strong("2^{x+1}=8"), strong("x=2"), strong("x=3")];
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
        let none: Vec<Vec<String>> = vec![Vec::new(), Vec::new()];
        let probs: Vec<Option<f64>> = vec![None, None];
        let key = proof_key(1, TextFormat::Exact, &texts, &none, &probs, 2, false, None);
        assert_eq!(key, proof_key(1, TextFormat::Exact, &texts, &none, &probs, 2, false, None));
        // Any change to the texts, the alternatives, the reader, the
        // format, a declared strength or the line count is another key,
        // compared in full rather than by a bare hash.
        assert_ne!(
            key,
            proof_key(1, TextFormat::Exact, &["2x+6=14".to_string(), "2x=9".to_string()], &none, &probs, 2, false, None)
        );
        let with_alt = vec![Vec::new(), vec!["x=4".to_string()]];
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &with_alt, &probs, 2, false, None));
        assert_ne!(key, proof_key(2, TextFormat::Exact, &texts, &none, &probs, 2, false, None));
        assert_ne!(key, proof_key(1, TextFormat::Latex, &texts, &none, &probs, 2, false, None));
        let strong: Vec<Option<f64>> = vec![Some(0.99), Some(0.99)];
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &none, &strong, 2, false, None));
        // A proof of the wrong length would be served and then refused.
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &none, &probs, 3, false, None));
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &none, &probs, 2, true, None));
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &none, &probs, 2, true, Some(vec![0, 1])));
        assert_eq!(key.checker, CHECKER_VERSION);
    }

    fn partial_batch() -> ScaffoldBatch {
        // 7 ÷ 3 = 2 remainder 1, written as one chunk row: divisor, dividend,
        // quotient, remainder, then (chunk, running remainder).
        ScaffoldBatch {
            kind: DivKind::Partial,
            lines: 2,
            cell_lines: vec![vec![0], vec![0], vec![1], vec![1], vec![1], vec![1]],
            cell_ink: vec![true; 6],
        }
    }

    #[test]
    fn an_alternative_that_moves_another_cell_greys_that_cell() {
        let reads = vec![
            Read::sure("3"),
            Read::sure("7"),
            Read::sure("2"),
            Read::sure("1"),
            Read::sure("6"),
            Read::sure("1"),
        ];
        let plain = scaffold_outcome(&reads, TextFormat::Exact, &partial_batch());
        assert_eq!(plain.states, [LineState::LongDivision, LineState::LongDivision], "{plain:?}");
        // The divisor read as 2 makes the claimed quotient 2 wrong (6 ÷ 2 is
        // 3). The divisor cell's own verdict does not change, so greying only
        // the cell that carries the alternative would leave the quotient
        // line green: every cell the alternative moves must grey.
        let mut reads = reads;
        reads[0].alternatives.push("2".into());
        let moved = scaffold_outcome(&reads, TextFormat::Exact, &partial_batch());
        assert_eq!(moved.states[0], LineState::LongDivision, "the divisor's own line did not move");
        assert_eq!(moved.states[1], LineState::Unsupported(StepError::AmbiguousReading), "{moved:?}");
    }

    #[test]
    fn a_regroup_does_not_reuse_a_proof_of_the_old_length() {
        let mut n = note();
        let mut reader = fixture(&n, &[Read::sure("x=1"), Read::sure("x=2"), Read::unsure()]);
        let mut cache = Cache::new();
        let first = cache.read_question_with_text(&n, 0, &mut reader);
        assert_eq!(first.states.len(), 3, "three grouped lines, the third unreadable");
        // Erasing the unreadable line leaves two grouped lines, but the
        // reads of the first two are cached: only the line count differs.
        n.items_mut()[2].alive = false;
        let second = cache.read_question_with_text(&n, 0, &mut reader);
        assert_eq!(second.states.len(), 2, "the proof is rebuilt for the new line count");
    }


    #[test]
    fn a_flood_of_alternatives_is_bounded_and_greying() {
        // Two adjacent lines with far more alternatives than the budget can
        // check. Every alternative reads the same way as the main line, so
        // nothing would grey if all of them were checked: the budget itself
        // must stop the work and grey what it did not check.
        let alts: Vec<Option<String>> = (0..200).map(|_| Some("x=4".to_string())).collect();
        let texts = vec!["x=4".to_string(), "x=4".to_string()];
        let alternatives = vec![alts.clone(), alts];
        let mut cache = CheckCache::new();
        let states = states_for_texts(&texts, &alternatives, &[None, None], 2, &mut cache, false);
        assert!(
            states.iter().all(|s| matches!(s, LineState::Unsupported(StepError::AmbiguousReading))),
            "{states:?}"
        );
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

    #[test]
    fn thousands_of_true_alternatives_are_still_checked() {
        let main = "(1+i)+(1-i)=2+0i";
        let alternatives = (0..4101)
            .map(|n| format!("({n}+i)+(0-i)={n}+0i"))
            .filter(|text| text != main)
            .collect();
        let reads = [Read::sure_with_alternatives(main, alternatives), Read::sure("2x=8")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        // An equation after a self-contained claim starts its own work.
        assert_eq!(outcome.states, [LineState::Proven, LineState::Premise]);
    }
    #[test]
    fn alternatives_drop_duplicates_without_a_cap() {
        let read = Read::sure_with_alternatives(
            "x=4",
            vec!["x=4".into(), "x=5".into(), "x=5".into(), "x=6".into(), "x=7".into(), "x=8".into(), "x=9".into()],
        );
        assert_eq!(read.alternatives, ["x=5", "x=6", "x=7", "x=8", "x=9"]);
        assert_eq!(Read::sure("x=4").alternatives, Vec::<String>::new());
        assert_eq!(Read::unsure().alternatives, Vec::<String>::new());
    }

    #[test]
    fn an_agreeing_alternative_keeps_the_verdict() {
        let n = note();
        // Both readings of the second line follow from the premise, and
        // the third line follows from either, so nothing turns grey.
        let mut reader = fixture(
            &n,
            &[
                Read::sure("2x+6=14"),
                Read::sure_with_alternatives("2x=8", vec!["6+2x=14".into()]),
                Read::sure("x=4"),
            ],
        );
        assert_eq!(
            read_question(&n, 0, &mut reader),
            [LineState::Premise, LineState::Proven, LineState::Proven]
        );
    }

    #[test]
    fn a_disagreeing_alternative_turns_a_misread_grey_not_red() {
        let n = note();
        // The main read of the last line is wrong; the true reading is
        // among the alternatives, so the line must not show red.
        let mut reader = fixture(
            &n,
            &[
                Read::sure("2x+6=14"),
                Read::sure("2x=8"),
                Read::sure_with_alternatives("x=5", vec!["x=4".into()]),
            ],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise);
        assert_eq!(states[1], LineState::Proven);
        assert_eq!(states[2], LineState::Unsupported(StepError::AmbiguousReading));
    }

    #[test]
    fn a_wrong_line_with_only_wrong_alternatives_stays_red() {
        let n = note();
        let mut reader = fixture(
            &n,
            &[
                strong("2x+6=14"),
                strong("2x=8"),
                Read::sure_with_alternatives("x=5", vec!["x=6".into()]).with_min_prob(0.99),
            ],
        );
        let states = read_question(&n, 0, &mut reader);
        assert!(matches!(states[2], LineState::Wrong { .. }), "{states:?}");
    }

    #[test]
    fn a_weak_wrong_read_is_grey_and_a_strong_one_is_red() {
        // The wrong read is sure (above the readable bound) but below the
        // red bar, so the line stays grey however wrong it looks.
        let weak = [
            strong("2x+6=14"),
            strong("2x=8"),
            Read::sure("x=5").with_min_prob(0.92),
        ];
        let outcome = outcome_from_reads(&weak, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading));
        // Exactly at the bar counts as strong.
        let at_bar = [
            strong("2x+6=14"),
            strong("2x=8"),
            Read::sure("x=5").with_min_prob(RED_MIN_PROB),
        ];
        let outcome = outcome_from_reads(&at_bar, TextFormat::Exact);
        assert!(matches!(outcome.states[2], LineState::Wrong { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn a_wrong_read_with_no_declared_strength_is_never_red() {
        // Unknown strength fails safe, as for a transport reader that
        // reports no probabilities.
        let reads = [strong("2x+6=14"), strong("2x=8"), Read::sure("x=5")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading));
    }

    #[test]
    fn a_weak_previous_line_greys_the_red_it_supports() {
        // The wrong line is read strongly, but it is judged against the
        // proven line above it, whose read is weak: a misread there
        // would condemn correct work, so the red stays grey.
        let reads = [
            strong("2x+6=14"),
            Read::sure("2x=8").with_min_prob(0.92),
            strong("x=5"),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[1], LineState::Proven, "green has no extra bar");
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading));
    }

    #[test]
    fn green_is_unaffected_by_read_strength() {
        let reads = [
            Read::sure("2x+6=14").with_min_prob(0.91),
            Read::sure("2x=8").with_min_prob(0.91),
            Read::sure("x=4").with_min_prob(0.91),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(
            outcome.states,
            [LineState::Premise, LineState::Proven, LineState::Proven]
        );
    }

    #[test]
    fn a_wrong_line_followed_by_recovery_is_grey_but_carried_work_stays_red() {
        // The next line follows from the last proven line before the
        // wrong one, so the wrong may be a misread or already corrected.
        let reads = [strong("2x+6=14"), strong("2x=8"), strong("x=5"), strong("x=4")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::IsolatedWrong));
        assert_eq!(outcome.states[3], LineState::Recovered);
        // Continued wrong work corroborates the root: it stays red.
        let reads = [strong("2x+6=14"), strong("2x=8"), strong("x=5"), strong("x=6")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert!(matches!(outcome.states[2], LineState::Wrong { .. }), "{:?}", outcome.states);
        assert!(matches!(outcome.states[3], LineState::Carried { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn a_data_declaration_is_not_the_reference_for_an_algebra_wrong_line() {
        // The wrong line is judged against the algebra premise, not the
        // `data` declaration between them: the declaration is strong, the
        // premise is weak, so the red must stay grey.
        let reads = [weak("2x+6=14"), strong("data = [1, 2, 3]"), strong("x=5")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(
            outcome.states,
            [
                LineState::Premise,
                LineState::Premise,
                LineState::Unsupported(StepError::WeakReading)
            ],
            "{:?}",
            outcome.states
        );
        // With a strong premise the same wrong line is red.
        let reads = [strong("2x+6=14"), strong("data = [1, 2, 3]"), strong("x=5")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert!(matches!(outcome.states[2], LineState::Wrong { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn a_scoped_stats_claim_is_gated_by_its_declaration_wherever_it_sits() {
        // The claim comes before its declaration: the declaration is weak,
        // so the wrong median stays grey.
        let reads = [strong("median = 4"), weak("data = [2, 3, 3, 7, 10]")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(
            outcome.states,
            [LineState::Unsupported(StepError::WeakReading), LineState::Premise],
            "{:?}",
            outcome.states
        );
        // A strong algebra premise between the declaration and the claim
        // is not the claim's reference either.
        let reads = [
            weak("data = [2, 3, 3, 7, 10]"),
            strong("2x+6=14"),
            strong("median = 4"),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading), "{:?}", outcome.states);
        // With a strong declaration the wrong median is red.
        let reads = [strong("median = 4"), strong("data = [2, 3, 3, 7, 10]")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert!(matches!(outcome.states[0], LineState::Wrong { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn a_scoped_discrete_claim_is_gated_by_its_definitions_in_either_order() {
        // Definition first, claim second.
        let reads = [weak("U = {1,2,3}"), strong("{1}' = {1,3}")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(
            outcome.states,
            [LineState::Premise, LineState::Unsupported(StepError::WeakReading)],
            "{:?}",
            outcome.states
        );
        // Claim first, definition second: the scope scans every line.
        let reads = [strong("{1}' = {1,3}"), weak("U = {1,2,3}")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(
            outcome.states,
            [LineState::Unsupported(StepError::WeakReading), LineState::Premise],
            "{:?}",
            outcome.states
        );
        // A strong algebra premise between scope and claim changes nothing.
        let reads = [
            weak("A = {1,2}"),
            strong("2x+6=14"),
            strong("A ∪ {3} = {1,2}"),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading), "{:?}", outcome.states);
        // With strong definitions the same wrong claim is red.
        let reads = [strong("U = {1,2,3}"), strong("{1}' = {1,3}")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert!(matches!(outcome.states[1], LineState::Wrong { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn a_reference_greyed_as_ambiguous_still_gates_red_by_its_main_read() {
        // Line 1's alternative greys line 1 itself, but the wrong last
        // line was judged against line 1's main read, which is weak: the
        // greyed display of line 1 must not let an earlier strong line
        // take its place as the reference.
        let reads = [
            strong("2x+6=14"),
            Read::sure_with_alternatives("2x=8", vec!["2x=9".into()]).with_min_prob(0.92),
            strong("x=5"),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[1], LineState::Unsupported(StepError::AmbiguousReading), "{:?}", outcome.states);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading), "{:?}", outcome.states);
    }

    #[test]
    fn a_self_contained_limit_is_not_gated_by_an_earlier_weak_line() {
        // The limit is judged on its own line alone, so the weak premise
        // above it imposes no context: a strong wrong limit stays red.
        let reads = [weak("2x+6=14"), strong("lim_{x->1} (x+1) = 3")];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[0], LineState::Premise);
        assert!(matches!(outcome.states[1], LineState::Wrong { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn a_carried_line_on_a_greyed_root_is_grey() {
        // The root reads weak, so it is grey itself; the carried line must
        // not stay red attributed to that greyed root.
        let reads = [
            strong("2x+6=14"),
            strong("2x=8"),
            weak("x=5"),
            strong("2x=10"),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Unsupported(StepError::WeakReading), "{:?}", outcome.states);
        assert_eq!(outcome.states[3], LineState::Unsupported(StepError::WeakReading), "{:?}", outcome.states);
    }

    #[test]
    fn a_bounded_trig_proven_line_is_not_the_algebra_reference() {
        // The bounded solution is proven strong, but the algebra wrong
        // line after it is still judged against the weak algebra premise:
        // the bounded exercise never set the algebra `last_proven`.
        let reads = [
            weak("2x+6=14"),
            strong("sin(x) = 1/2 for 0 <= x <= 2pi"),
            strong("x = pi/6 or x = 5pi/6"),
            strong("x=5"),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states[2], LineState::Proven, "{:?}", outcome.states);
        assert_eq!(outcome.states[3], LineState::Unsupported(StepError::WeakReading), "{:?}", outcome.states);
        // With a strong premise the same wrong line is red.
        let mut reads = reads;
        reads[0] = strong("2x+6=14");
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert!(matches!(outcome.states[3], LineState::Wrong { .. }), "{:?}", outcome.states);
    }

    #[test]
    fn red_gating_fails_closed_on_unknown_deps_and_a_greyed_carried_root() {
        let evidence = || crate::math::Counterexample::x(Rational::from_int(4));
        let strong_probs = [Some(0.99), Some(0.99), Some(0.99)];
        // Unknown dependencies fail closed for red, and never touch green.
        let mut states = vec![
            LineState::Premise,
            LineState::Wrong { counterexample: evidence() },
            LineState::Proven,
        ];
        let deps = vec![None, None, None];
        apply_red_restrictions(&mut states, 3, &strong_probs, &deps);
        assert_eq!(states[1], LineState::Unsupported(StepError::WeakReading));
        assert_eq!(states[2], LineState::Proven, "green is never gated");
        // A carried line on an ambiguous (greyed) root is grey even when
        // every read is strong and every dependency is known.
        let mut states = vec![
            LineState::Premise,
            LineState::Unsupported(StepError::AmbiguousReading),
            LineState::Carried { root: 1, counterexample: evidence() },
        ];
        let deps = vec![None, None, Some(vec![0, 1])];
        apply_red_restrictions(&mut states, 3, &strong_probs, &deps);
        assert_eq!(states[2], LineState::Unsupported(StepError::WeakReading));
    }

    #[test]
    fn declared_strengths_are_sanitized_to_a_probability_or_nothing() {
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -0.1, 1.1] {
            assert_eq!(Read::sure("x=4").with_min_prob(bad).min_prob, None, "{bad}");
        }
        assert_eq!(Read::sure("x=4").with_min_prob(0.95).min_prob, Some(0.95));
        assert_eq!(Read::sure("x=4").min_prob, None);
        assert_eq!(Read::unsure().min_prob, None);
    }

    #[test]
    fn a_pair_reading_late_in_a_long_question_is_still_compared() {
        // Many agreeing lines come first. The last two lines only
        // disagree when both are read their other way at once, so the
        // pair must still be checked this far down.
        let mut reads = vec![Read::sure_with_alternatives(
            "2x+6=14",
            vec!["14=2x+6".into(), "6+2x=14".into(), "2(x+3)=14".into(), "2x=14-6".into()],
        )];
        for _ in 1..38 {
            reads.push(Read::sure_with_alternatives(
                "2x=8",
                vec!["8=2x".into(), "2x-8=0".into(), "x+x=8".into(), "8=x+x".into()],
            ));
        }
        reads.push(Read::sure_with_alternatives("A = {1,2}", vec!["A = {1,2,3}".into(), "A = {2,1}".into()]));
        reads.push(Read::sure_with_alternatives("A ∪ {3} = {1,2,3}", vec!["A ∩ {2,3} = {2}".into()]));
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states.len(), 40);
        assert_eq!(outcome.states[39], LineState::Unsupported(StepError::AmbiguousReading), "{:?}", &outcome.states[37..]);
    }

    #[test]
    fn an_alternative_for_an_earlier_line_greys_later_lines_it_changes() {
        let n = note();
        // The premise could equally read 2x+6=15; under that reading the
        // next steps no longer follow, so they stay grey even though
        // their own readings are sure and unchanged.
        let mut reader = fixture(
            &n,
            &[
                Read::sure_with_alternatives("2x+6=14", vec!["2x+6=15".into()]),
                Read::sure("2x=8"),
                Read::sure("x=4"),
            ],
        );
        let states = read_question(&n, 0, &mut reader);
        assert_eq!(states[0], LineState::Premise);
        assert_eq!(states[1], LineState::Unsupported(StepError::AmbiguousReading), "{states:?}");
        assert_eq!(states[2], LineState::Unsupported(StepError::AmbiguousReading), "{states:?}");
    }

    #[test]
    fn an_untranslatable_alternative_blocks_the_verdict() {
        // The alternative is a plausible token reading the declared
        // format cannot translate exactly, so it has no verdict to agree
        // with the main proven line.
        let reads = [
            Read::sure("\\frac{1}{2}=0.5"),
            Read::sure_with_alternatives("0.5=50%", vec!["\\frac12=0.5".into()]),
        ];
        let outcome = outcome_from_reads(&reads, TextFormat::Latex);
        assert_eq!(outcome.states[0], LineState::Premise);
        assert_eq!(outcome.states[1], LineState::Unsupported(StepError::AmbiguousReading), "{:?}", outcome.states);
    }

    #[test]
    fn a_respacing_alternative_does_not_block_the_verdict() {
        // The alternative respells the same equation; judged either way
        // it is the premise, so the verdict agrees.
        let reads = [Read::sure_with_alternatives("1/2=0.5", vec!["1/2 = 0.5".into()])];
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states, [LineState::Premise]);
    }

    #[test]
    fn scaffold_joint_two_cell_alternatives_prevent_false_red_and_false_green() {
        // Issue #296 False-Red repro: true student work 17 / 6 = 2 R 5, product 12,
        // remainder 5, misread as 18 / 5 with single-cell alternatives 6 and 17.
        // Neither single-cell variant changes cell 2's verdict, only the joint
        // 2-cell variant (6, 17) does; cell 2 must stay grey, never red.
        let batch = ScaffoldBatch {
            kind: DivKind::Bracket,
            lines: 4,
            cell_lines: vec![vec![0], vec![0], vec![1], vec![2], vec![3]],
            cell_ink: vec![true; 5],
        };
        let false_red = vec![
            Read::sure_with_alternatives("5", vec!["6".into()]).with_min_prob(0.99),
            Read::sure_with_alternatives("18", vec!["17".into()]).with_min_prob(0.99),
            Read::sure("2").with_min_prob(0.99),
            Read::sure("12").with_min_prob(0.99),
            Read::sure("5").with_min_prob(0.99),
        ];
        let out = scaffold_outcome(&false_red, TextFormat::Latex, &batch);
        assert_eq!(
            out.states[1],
            LineState::Unsupported(StepError::AmbiguousReading),
            "joint 2-cell alt must grey quotient instead of false red: {:?}",
            out.states
        );

        // Issue #296 False-Green repro: wrong quotient 3 under 17 / 6, where
        // (5, 18), (6, 18), and (5, 17) all agree on quotient 3, but joint (6, 17)
        // disagrees; cell 2 must stay grey, never green.
        let false_green = vec![
            Read::sure_with_alternatives("5", vec!["6".into()]).with_min_prob(0.99),
            Read::sure_with_alternatives("18", vec!["17".into()]).with_min_prob(0.99),
            Read::sure("3").with_min_prob(0.99),
            Read::sure("15").with_min_prob(0.99),
            Read::sure("3").with_min_prob(0.99),
        ];
        let out = scaffold_outcome(&false_green, TextFormat::Latex, &batch);
        assert_eq!(
            out.states[1],
            LineState::Unsupported(StepError::AmbiguousReading),
            "joint 2-cell alt must grey quotient instead of false green: {:?}",
            out.states
        );

        // Non-finite or out-of-range min_prob constructed directly on Read never
        // clears the red confidence bar, and short/mismatched batches fail closed
        // without panicking.
        let mut bogus = Read::sure("99");
        bogus.min_prob = Some(f64::INFINITY);
        let reads = vec![
            Read::sure("5").with_min_prob(0.99),
            Read::sure("18").with_min_prob(0.99),
            bogus,
            Read::sure("15").with_min_prob(0.99),
            Read::sure("3").with_min_prob(0.99),
        ];
        let out = scaffold_outcome(&reads, TextFormat::Latex, &batch);
        assert_eq!(out.states[1], LineState::Unsupported(StepError::WeakReading));

        let short = scaffold_outcome(&[Read::sure("5")], TextFormat::Latex, &batch);
        assert_eq!(short.states.len(), 4);
        assert!(short
            .states
            .iter()
            .all(|s| matches!(s, LineState::Unsupported(StepError::LongDivisionForm))));
    }

    #[test]
    fn printed_pdf_premises_always_translate_as_exact_not_latex() {
        let mut cache = CheckCache::new();
        // Under Latex format, `join_digit_gaps` would silently merge `"3  2x = 8"`
        // into `"32x = 8"`, falsely proving `x = 1/4` green and `x = 4` red.
        let reads_wrong = [Read::sure("x = \\frac{1}{4}").with_min_prob(0.99)];
        let out_wrong = outcome_with_premise_cached(
            &reads_wrong,
            TextFormat::Latex,
            &mut cache,
            Some("3  2x = 8"),
        );
        assert_ne!(out_wrong.states[0], LineState::Proven, "{:?}", out_wrong.states);

        let reads_right = [Read::sure("x = 4").with_min_prob(0.99)];
        let out_right = outcome_with_premise_cached(
            &reads_right,
            TextFormat::Latex,
            &mut cache,
            Some("3  2x = 8"),
        );
        assert!(
            !matches!(out_right.states[0], LineState::Wrong { .. }),
            "problem number must not merge into equation: {:?}",
            out_right.states
        );

        // Plain-text PDF premises rejected by Latex translation (e.g. `2^(x+1) = 8`,
        // `2^-1 = 1/2`) still supply exact context for Latex handwriting reads.
        let reads_exp = [Read::sure("x = 2").with_min_prob(0.99)];
        let out_exp = outcome_with_premise_cached(
            &reads_exp,
            TextFormat::Latex,
            &mut cache,
            Some("2^(x+1) = 8"),
        );
        assert_eq!(out_exp.states, [LineState::Proven]);
    }

    #[test]
    fn scaffold_batch_unions_overhanging_stroke_bounds() {
        use crate::draw::rect;
        use crate::math::DivKind;
        use crate::model::{Item, Nib, Point, Question};
        use crate::scaffold::DivScaffold;
        use crate::theme::INK;

        let mut note = Note::blank(1, "div", INK);
        let frame = rect(20.0, 20.0, 420.0, 420.0);
        let scaffold = DivScaffold { kind: DivKind::Bracket, rel: rect(10.0, 10.0, 380.0, 380.0) };
        note.questions.push(Question {
            frame,
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: Some(scaffold),
            auto: false,
        });
        let (_, divisor_rect) = scaffold.cells(frame)[0];
        // Draw a vertical bar whose middle is inside the divisor cell, with its
        // top overhanging above the cell edge.
        let cx = divisor_rect.x + divisor_rect.w * 0.5;
        let top_y = divisor_rect.y - 10.0;
        let bot_y = divisor_rect.y + divisor_rect.h * 0.75;
        let mut item = Item::ink(
            vec![Point { x: cx, y: top_y, r: 2.0 }, Point { x: cx, y: bot_y, r: 2.0 }],
            Nib::Ball,
            INK,
        );
        item.question = Some(0);
        note.items_mut().push(item);

        let (inputs, _) = scaffold_batch(&note, 0).expect("scaffold batch");
        let divisor = inputs[0].as_ref().expect("divisor raster");
        let top_mapped = divisor.strokes[0].points[0][1];
        assert!(
            top_mapped >= 0.0 && top_mapped < crate::line_input::HEIGHT as f32,
            "overhanging tip must map inside bitmap, got y={top_mapped}"
        );
    }

    #[test]
    fn line_read_cache_evicts_and_invalidates_on_key_change() {
        let mut cache = LineReadCache::with_capacity(2);
        cache.set_key("bundle-a");
        cache.insert(1, Read::sure("x=1"));
        cache.insert(2, Read::sure("x=2"));
        assert_eq!(cache.get(1).and_then(|r| r.text.as_deref()), Some("x=1"));
        cache.insert(3, Read::sure("x=3"));
        assert!(cache.get(1).is_none(), "oldest fingerprint evicted");
        assert_eq!(cache.get(2).and_then(|r| r.text.as_deref()), Some("x=2"));
        assert_eq!(cache.get(3).and_then(|r| r.text.as_deref()), Some("x=3"));
        cache.set_key("bundle-b");
        assert!(cache.get(2).is_none());
        assert!(cache.get(3).is_none());
    }
}
