//! The boundary between a handwriting reader and the exact checker.
//!
//! A reader returns a transcript and confidence, never a verdict. Only a
//! confident transcript, translated from its declared format, reaches
//! `check::check`; anything else is grey and breaks the derivation. A sure
//! read may also carry a small bounded set of plausible alternative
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
use crate::lines::{group, Group};
use crate::math::{check_bracket, check_partial, parse_cell, CellVerdict, DivKind, StepError};
use crate::model::{Id, Item, Note};
use crate::transcript::{canonical, VERSION as TRANSCRIPT_VERSION};
use std::collections::{HashMap, VecDeque};

pub use crate::transcript::TextFormat;

/// Bumped when the proof meaning changes.
pub(crate) const CHECKER_VERSION: u64 = 34;
const MAX_QUESTIONS: usize = 64;
const MAX_READS: usize = 512;
const MAX_PROOFS: usize = 16;
/// The most plausible alternative transcripts one line may carry into the
/// agreement check. Readers bound themselves to this; core also caps any
/// reader that does not, so checking cost stays bounded.
pub const MAX_ALTERNATIVES_PER_LINE: usize = 4;
/// Cap on the extra checker derivations one question may spend comparing
/// alternative readings: every single-line substitution plus every
/// adjacent pair. It covers a full reader batch (64 lines with
/// [`MAX_ALTERNATIVES_PER_LINE`] each: 64 * 4 + 63 * 16 = 1264). A
/// question that would need more is not partly checked: every line in it
/// is grey, so no unchecked reading can leave a line green or red.
const MAX_VARIANT_DERIVATIONS: usize = 1280;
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
    /// declared notation as [`Read::text`], most plausible first. Bounded
    /// to [`MAX_ALTERNATIVES_PER_LINE`], never repeating the main text.
    /// Empty for readers that offer none. Alternatives only matter on a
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
    /// dropped and the set is capped at [`MAX_ALTERNATIVES_PER_LINE`].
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

/// The alternatives worth keeping: at most the cap, in the reader's
/// order, with the main text and later duplicates removed. Texts are
/// kept exactly as supplied; translation and its refusals happen in
/// core when the alternatives are aligned with the main transcripts.
fn sanitized_alternatives(main: &str, alternatives: Vec<String>) -> Vec<String> {
    let mut kept: Vec<String> = Vec::new();
    for alt in alternatives {
        if kept.len() >= MAX_ALTERNATIVES_PER_LINE {
            break;
        }
        if alt != main && !kept.contains(&alt) {
            kept.push(alt);
        }
    }
    kept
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
/// `answers` is aligned with `texts`: the exact value a line ending in a
/// bare '=' comes to when every reading agrees on it, else None. An
/// answer is a hint for drawing, never a verdict.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outcome {
    pub states: Vec<LineState>,
    pub texts: Vec<String>,
    pub answers: Vec<Option<String>>,
    /// The reader's other readings behind `texts`, translated and
    /// aligned with them. Empty where the reader offered none.
    pub alternatives: Vec<Vec<String>>,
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
    /// The lines are loose handwriting grouped without a box. A written
    /// question number at a line's head is set aside there, and a numbered
    /// line starts a fresh derivation within the batch.
    pub auto: bool,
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
}

/// Bounded in-memory results. Keys cover the exact ink, question, reader and
/// checker versions, so a changed line can never reuse an old mark.
pub struct Cache {
    entries: HashMap<CacheKey, Entry>,
    order: VecDeque<CacheKey>,
    capacity: usize,
    stats: Stats,
}

/// One cache entry's question: a boxed question by index, or an automatic
/// question by its derived key. Both read and prove through the same code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CacheKey {
    Boxed(Id, usize),
    Auto(Id, u64),
}

/// A full proof-cache key: the reader and format that produced the texts,
/// the checker version, the exact transcript texts themselves, the raw
/// alternative transcripts aligned with them, and each line's declared
/// minimum token probability (as bits, `None` apart). The alternatives
/// are part of the proof because a verdict depends on whether they
/// agree, and the probabilities are part of it because a red verdict
/// depends on whether every supporting read clears [`RED_MIN_PROB`], so the same
/// main texts with different alternatives or strengths are different
/// proofs. A hit compares every text, so a hash collision can never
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
                let entry = self.entry(CacheKey::Boxed(note.id, q));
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
        let premise = note.premise_text(q).map(str::to_owned);
        self.read_group(CacheKey::Boxed(note.id, q), &strokes, &groups, premise.as_deref(), false, reader)
    }

    /// Reads and proves one automatic question: loose handwriting grouped
    /// without a box, through exactly the boxed path above. There is no
    /// printed premise and no scaffold; a written question number at a
    /// line's head is set aside rather than fed to the checker as math.
    pub fn read_auto_with_text(&mut self, note: &Note, spec: &crate::auto::AutoSpec, reader: &mut dyn LineReader) -> Outcome {
        let strokes: Vec<&Item> = spec.strokes().iter().map(|&k| &note.items()[k]).collect();
        let groups = spec.groups();
        if groups.is_empty() {
            return Outcome::default();
        }
        self.read_group(CacheKey::Auto(note.id, spec.key), &strokes, &groups, None, true, reader)
    }

    fn read_group(
        &mut self,
        cache_key: CacheKey,
        strokes: &[&Item],
        groups: &[Group],
        premise_text: Option<&str>,
        auto: bool,
        reader: &mut dyn LineReader,
    ) -> Outcome {
        let inputs: Vec<Result<Input, crate::line_input::Error>> =
            groups.iter().map(|g| build(strokes, g)).collect();
        let version = reader.version();
        let format = reader.format();
        let (mut reads, mut proofs) = (0, 0);
        let (states, texts, answers) = {
            let entry = self.entry(cache_key);
            entry.ready(version, format);
            let mut texts = Vec::new();
            let mut raw_alternatives: Vec<Vec<String>> = Vec::new();
            let mut min_probs: Vec<Option<f64>> = Vec::new();
            for input in inputs.iter() {
                let Ok(input) = input else { break };
                let read = entry.read(input, reader, &mut reads);
                let Some(text) = transcript(&read, format) else { break };
                texts.push(text);
                raw_alternatives.push(read.alternatives.iter().take(MAX_ALTERNATIVES_PER_LINE).cloned().collect());
                min_probs.push(read.min_prob);
            }
            // An accepted printed premise is the previous line the ink is
            // judged against: exact text-layer text, translated like a
            // reader line in this reader's format, with no alternatives.
            // It takes part only when at least one ink line was read, and
            // its own state is stripped before the outcome is returned:
            // the premise is print, not student work. Untranslatable
            // print simply never becomes context, so the ink stays grey.
            let premise = premise_text.and_then(|t| canonical(format, t));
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
                            translated_alternatives(&raw_alternatives[i], format, text)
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
            let key = proof_key(version, format, &full_texts, &full_raw, &full_probs);
            let states = if let Some(states) = entry.proofs.get(&key) {
                states.clone()
            } else {
                proofs += 1;
                let states = if auto {
                    derive_auto(&full_texts, &full_alts, &full_probs, count, &mut entry.steps)
                } else {
                    states_for_texts(
                        &full_texts,
                        &full_alts,
                        &full_probs,
                        count,
                        &mut entry.steps,
                    )
                };
                entry.remember(key, &states);
                states
            };
            // Live answers are recomputed from the readings either way:
            // they cost one exact evaluation per line and depend on the
            // alternatives, which the proof cache does not need to keep.
            let strip_flags = auto_flags(&full_texts, count, auto);
            let mut answers = crate::live::answers(&full_texts, &full_alts, &strip_flags);
            match premise {
                Some(_) if !texts.is_empty() => {
                    answers.drain(..1);
                    (strip_premise(states), texts, answers)
                }
                _ => {
                    let mut texts = texts;
                    if auto {
                        let segments = auto_segments(&texts, count);
                        strip_segment_heads(&mut texts, &segments);
                    }
                    (states, texts, answers)
                }
            }
        };
        self.stats.reads += reads;
        self.stats.proofs += proofs;
        let alternatives: Vec<Vec<String>> = texts.iter().map(|_| Vec::new()).collect();
        Outcome { states, texts, answers, alternatives }
    }

    fn entry(&mut self, key: CacheKey) -> &mut Entry {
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
/// through `count` lines when the prefix ends early. `alternatives` is
/// aligned with `texts`: each entry holds that line's plausible readings
/// after translation (`None` for one the declared format cannot translate,
/// a reading with no verdict). A line keeps the main verdict only when
/// every checked alternative reading gives it the same verdict; a line
/// whose readings disagree is grey (`AmbiguousReading`) instead of green, yellow or red.
/// Premise is its own verdict here: a premise that another reading would
/// leave unsupported is grey, and a later line judged differently under
/// an earlier line's alternative is grey too. `min_probs` is aligned with
/// `texts` as well: after the agreement check, [`apply_red_restrictions`]
/// greys every red whose own read, or the read of any line its verdict
/// depended on in the main derivation, does not clear [`RED_MIN_PROB`],
/// and every wrong line the next line recovers from. Green and yellow are
/// never restricted this way.
fn states_for_texts(
    texts: &[String],
    alternatives: &[Vec<Option<String>>],
    min_probs: &[Option<f64>],
    count: usize,
    cache: &mut CheckCache,
) -> Vec<LineState> {
    // The dependencies come from the main-reading derivation, taken now,
    // before any alternative reading greys a line: the lines a verdict
    // was actually judged against are the main reads, whatever an
    // alternative later does to those lines' displayed states.
    let (mut states, main_deps) = if texts.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
        let derivation = check_with_cache_and_deps(&refs, cache);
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
    // Count the whole comparison first. Checking only part of it would
    // let a line past the cut keep a verdict that an unchecked reading
    // contradicts, so a question that does not fit is grey throughout.
    let alts = |at: usize| alternatives.get(at).map_or(0, Vec::len);
    let needed: usize = (0..texts.len()).map(alts).sum::<usize>()
        + (1..texts.len()).map(|at| alts(at - 1) * alts(at)).sum::<usize>();
    if needed > MAX_VARIANT_DERIVATIONS {
        greyed.fill(true);
    }
    // One substituted line at a time, in line order. Each variant is a
    // whole derivation, so an alternative for an early line is judged
    // with the chain, scopes and context it would actually supply to
    // the lines after it, not only against its own line.
    let mut at = 0usize;
    while at < texts.len() && !greyed.iter().all(|g| *g) {
        for alt in alternatives.get(at).map(Vec::as_slice).unwrap_or(&[]) {
            if greyed.iter().all(|g| *g) {
                break;
            }
            let mut variant: Vec<&str> = texts.iter().map(String::as_str).collect();
            variant[at] = alt.as_deref().unwrap_or("");
            let variant_states = check_with_cache(&variant, cache).lines;
            for (line, state) in variant_states.iter().enumerate() {
                if verdict_of(state) != main[line] {
                    greyed[line] = true;
                }
            }
        }
        at += 1;
    }
    // Adjacent pairs together: a step is judged against the previous
    // line, so both readings of a step and its context can matter at
    // once even when neither alone changes the verdict.
    let mut at = 0usize;
    while at + 1 < texts.len() && !greyed.iter().all(|g| *g) {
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
                let mut variant: Vec<&str> = texts.iter().map(String::as_str).collect();
                variant[at] = first.as_deref().unwrap_or("");
                variant[at + 1] = second.as_deref().unwrap_or("");
                let variant_states = check_with_cache(&variant, cache).lines;
                for (line, state) in variant_states.iter().enumerate() {
                    if verdict_of(state) != main[line] {
                        greyed[line] = true;
                    }
                }
            }
        }
        at += 1;
    }
    for (line, state) in states[..texts.len()].iter_mut().enumerate() {
        if greyed[line] && verdict_of(state) != Verdict::Grey {
            *state = LineState::Unsupported(StepError::AmbiguousReading);
        }
    }
    apply_red_restrictions(&mut states, texts.len(), min_probs, &main_deps);
    states
}

/// The line ranges of one automatic question's derivations. A written
/// question number at a line's head ("1. 2x+6=14", "2) x=4") is not
/// mathematics: when it appears on a later line whose rest holds an '=',
/// that line starts a fresh derivation, so two numbered questions written
/// at ordinary spacing are never judged against each other. A line with
/// no confident transcript cannot start one; it stays grey in place.
fn auto_segments(texts: &[String], count: usize) -> Vec<(usize, usize)> {
    let mut starts = vec![0];
    for i in 1..count {
        if let Some(text) = texts.get(i) {
            if let Some(at) = crate::auto::number_prefix(text) {
                if text[at..].contains('=') {
                    starts.push(i);
                }
            }
        }
    }
    let mut ranges = Vec::new();
    for (k, &a) in starts.iter().enumerate() {
        let b = starts.get(k + 1).copied().unwrap_or(count);
        if a < b {
            ranges.push((a, b));
        }
    }
    ranges
}

/// Whether each line's written question number may be set aside for a
/// live answer: the first line of each automatic derivation only.
fn auto_flags(texts: &[String], count: usize, auto: bool) -> Vec<bool> {
    let mut flags = vec![false; texts.len()];
    if auto {
        for (a, _) in auto_segments(texts, count) {
            if a < flags.len() {
                flags[a] = true;
            }
        }
    }
    flags
}

/// Sets aside a written question number at each segment head, in place.
/// What the checker saw is what feedback later shows.
fn strip_segment_heads(texts: &mut [String], segments: &[(usize, usize)]) {
    for &(a, _) in segments {
        if let Some(text) = texts.get_mut(a) {
            if let Some(at) = crate::auto::number_prefix(text) {
                text.drain(..at);
            }
        }
    }
}

/// [`states_for_texts`] for loose handwriting: the same derivation, the
/// same confidence and ambiguity gates, run per numbered segment with
/// each segment's written question number set aside first. A number that
/// cannot be separated reliably (no blank after it, or a later line whose
/// rest holds no '=') is left in place, where the checker simply cannot
/// use the line and it stays grey.
fn derive_auto(
    texts: &[String],
    alternatives: &[Vec<Option<String>>],
    min_probs: &[Option<f64>],
    count: usize,
    cache: &mut CheckCache,
) -> Vec<LineState> {
    let mut out = Vec::new();
    for (a, b) in auto_segments(texts, count) {
        let end = b.min(texts.len());
        let mut seg_texts: Vec<String> = if a < end { texts[a..end].to_vec() } else { Vec::new() };
        if let Some(first) = seg_texts.first_mut() {
            if let Some(at) = crate::auto::number_prefix(first) {
                first.drain(..at);
            }
        }
        let seg_alts: Vec<Vec<Option<String>>> = (a..a + seg_texts.len())
            .map(|i| {
                let alts = alternatives.get(i).cloned().unwrap_or_default();
                if i == a {
                    alts.into_iter()
                        .map(|alt| {
                            alt.map(|t| match crate::auto::number_prefix(&t) {
                                Some(at) => t[at..].to_string(),
                                None => t,
                            })
                        })
                        .collect()
                } else {
                    alts
                }
            })
            .collect();
        let seg_probs: Vec<Option<f64>> = (a..a + seg_texts.len()).map(|i| min_probs.get(i).copied().flatten()).collect();
        out.extend(states_for_texts(&seg_texts, &seg_alts, &seg_probs, b - a, cache));
    }
    out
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

/// How a line may be shown, grouped for the agreement check. Every
/// right-proof variant is one verdict (green), `Wrong` and `Carried` are
/// red, a domain-only trig identity is yellow on its own, a premise is
/// context, and every unsupported line is grey. Two readings agree only
/// when they land in the same group, so a right reading never agrees with
/// an unsupported one, and a yellow reading never agrees with a green one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Right,
    Wrong,
    DomainOnly,
    Premise,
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
        | LineState::LongDivision => Verdict::Right,
        LineState::Wrong { .. } | LineState::Carried { .. } => Verdict::Wrong,
        LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => Verdict::DomainOnly,
        LineState::Premise => Verdict::Premise,
        LineState::Unsupported(_) => Verdict::Grey,
    }
}

/// One line's alternatives after translation under the declared format,
/// aligned with its main transcript. An alternative that translates to
/// the main text is formatting-only and drops out; duplicates drop out;
/// one that cannot be translated stays as `None`, a plausible reading
/// the checker cannot judge at all. At most
/// [`MAX_ALTERNATIVES_PER_LINE`] entries survive, in reader order.
fn translated_alternatives(raw: &[String], format: TextFormat, main: &str) -> Vec<Option<String>> {
    let mut kept: Vec<Option<String>> = Vec::new();
    for alt in raw.iter().take(MAX_ALTERNATIVES_PER_LINE) {
        let translated = canonical(format, alt);
        if translated.as_deref() == Some(main) {
            continue;
        }
        if !kept.contains(&translated) {
            kept.push(translated);
        }
    }
    kept
}

/// Alternatives worth offering the writer, aligned with `texts`:
/// translated, never the main text itself, in reader order.
fn chip_alternatives(reads: &[Read], format: TextFormat, texts: &[String]) -> Vec<Vec<String>> {
    reads
        .iter()
        .take(texts.len())
        .enumerate()
        .map(|(i, read)| {
            let mut kept: Vec<String> = Vec::new();
            for alt in read.alternatives.iter().take(MAX_ALTERNATIVES_PER_LINE) {
                let Some(done) = canonical(format, alt) else { continue };
                if done != texts[i] && !kept.contains(&done) {
                    kept.push(done);
                }
            }
            kept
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

/// [`outcome_from_reads_cached`] for loose handwriting grouped without a
/// box: the same derivation, per numbered segment, with written question
/// numbers set aside rather than fed to the checker as math.
pub fn outcome_auto_from_reads_cached(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
) -> Outcome {
    outcome_inner_auto(reads, format, cache, true)
}

/// [`outcome_from_reads_cached`] with the question's accepted printed
/// premise as the previous line. The premise is exact text-layer text:
/// it is translated in the reader's format like any other line, carries
/// probability 1.0 (it is read from the file, not recognised), and its
/// own state is stripped from the outcome. When no ink line was read, or
/// the premise cannot be translated, it takes no part and the ink stays
/// grey exactly as without one.
pub fn outcome_with_premise_cached(
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
    premise: Option<&str>,
) -> Outcome {
    let premise = premise.and_then(|t| canonical(format, t)).filter(|_| {
        reads
            .iter()
            .next()
            .is_some_and(|r| transcript(r, format).is_some())
    });
    let Some(premise) = premise else {
        return outcome_inner(reads, format, cache);
    };
    // Full path: premise (already canonical) first, then the ink reads.
    let mut texts = vec![premise];
    let mut alternatives: Vec<Vec<Option<String>>> = vec![Vec::new()];
    let mut min_probs: Vec<Option<f64>> = vec![Some(1.0)];
    for read in reads {
        let Some(text) = transcript(read, format) else {
            break;
        };
        let raw: Vec<String> = read
            .alternatives
            .iter()
            .take(MAX_ALTERNATIVES_PER_LINE)
            .cloned()
            .collect();
        alternatives.push(translated_alternatives(&raw, format, &text));
        texts.push(text);
        min_probs.push(read.min_prob);
    }
    let ink_texts: Vec<String> = texts[1..].to_vec();
    let states = states_for_texts(&texts, &alternatives, &min_probs, reads.len() + 1, cache);
    let mut answers = crate::live::answers(&texts, &alternatives, &vec![false; texts.len()]);
    answers.drain(..1);
    let chip_alts = chip_alternatives(reads, format, &ink_texts);
    Outcome {
        states: strip_premise(states),
        texts: ink_texts,
        answers,
        alternatives: chip_alts,
    }
}

fn outcome_inner(reads: &[Read], format: TextFormat, cache: &mut CheckCache) -> Outcome {
    outcome_inner_auto(reads, format, cache, false)
}

/// [`outcome_inner`] for loose handwriting: the same confident prefix,
/// derived per numbered segment through [`derive_auto`].
fn outcome_inner_auto(reads: &[Read], format: TextFormat, cache: &mut CheckCache, auto: bool) -> Outcome {
    let mut texts = Vec::new();
    let mut alternatives: Vec<Vec<Option<String>>> = Vec::new();
    let mut min_probs: Vec<Option<f64>> = Vec::new();
    for read in reads {
        let Some(text) = transcript(read, format) else { break };
        let raw: Vec<String> = read.alternatives.iter().take(MAX_ALTERNATIVES_PER_LINE).cloned().collect();
        alternatives.push(translated_alternatives(&raw, format, &text));
        texts.push(text);
        min_probs.push(read.min_prob);
    }
    let states = if auto {
        derive_auto(&texts, &alternatives, &min_probs, reads.len(), cache)
    } else {
        states_for_texts(&texts, &alternatives, &min_probs, reads.len(), cache)
    };
    let flags = auto_flags(&texts, reads.len(), auto);
    let answers = crate::live::answers(&texts, &alternatives, &flags);
    if auto {
        let segments = auto_segments(&texts, reads.len());
        strip_segment_heads(&mut texts, &segments);
    }
    let chip_alts = chip_alternatives(reads, format, &texts);
    Outcome { states, texts, answers, alternatives: chip_alts }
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

/// The reader inputs for one question, one per grouped line. A question
/// with no lines, or more than `limit` lines, has none: the cap is checked
/// before any line is rasterized.
pub(crate) fn inputs(note: &Note, q: usize, limit: usize) -> Option<Vec<Option<Input>>> {
    if let Some((cell_inputs, _)) = scaffold_batch(note, q) {
        return Some(cell_inputs);
    }
    let (strokes, groups) = question_lines(note, q);
    if groups.is_empty() || groups.len() > limit {
        return None;
    }
    Some(groups.iter().map(|g| build(&strokes, g).ok()).collect())
}

/// The reader inputs for one automatic question, one per grouped line.
pub(crate) fn auto_inputs(note: &Note, spec: &crate::auto::AutoSpec, limit: usize) -> Option<Vec<Option<Input>>> {
    let groups = spec.groups();
    if groups.is_empty() || groups.len() > limit {
        return None;
    }
    let strokes: Vec<&Item> = spec.strokes().iter().map(|&k| &note.items()[k]).collect();
    Some(groups.iter().map(|g| build(&strokes, g).ok()).collect())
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
        let group = Group {
            strokes: cell_strokes[c].clone(),
            left: rect.x,
            right: rect.x + rect.w,
            top: rect.y,
            bottom: rect.y + rect.h,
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
/// plausible alternatives must leave the whole record's verdicts
/// unchanged, or the affected cells stay grey.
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
    let texts_of = |reads: &[Read]| -> Vec<Option<String>> {
        reads.iter().map(|r| transcript(r, format)).collect()
    };
    let transcripts = texts_of(reads);
    let parsed = parsed_of(reads, format);
    let mut verdicts = judge(&parsed, batch.kind);
    // Alternative readings: a single cell read another way may change
    // the record (a divisor of 7 read as 1 changes every expectation),
    // so any cell whose alternatives move any verdict stays grey.
    let mut ambiguous = vec![false; reads.len()];
    for (i, read) in reads.iter().enumerate() {
        if read.alternatives.is_empty() {
            continue;
        }
        if read.alternatives.len() > 16 {
            ambiguous[i] = true;
            continue;
        }
        for alt in &read.alternatives {
            let mut variant = parsed.clone();
            variant[i] = canonical(format, alt).and_then(|t| parse_cell(&t));
            if judge(&variant, batch.kind) != verdicts {
                ambiguous[i] = true;
                break;
            }
        }
    }
    // Red's confidence bar, applied to the whole record: one weak cell
    // can change what every other cell should hold.
    let strong = reads.iter().zip(&batch.cell_ink).zip(&transcripts).all(|((r, ink), text)| {
        !ink || text.is_none() || r.min_prob.is_some_and(|prob| prob >= RED_MIN_PROB)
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
        if ambiguous[i] {
            StepError::AmbiguousReading
        } else if weak_red[i] {
            StepError::WeakReading
        } else if !batch.cell_ink[i] {
            StepError::LongDivisionForm
        } else if transcripts[i].is_none() || parsed[i].is_none() {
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
            .filter(|(_, lines)| lines.contains(&l))
            .map(|(i, _)| i)
            .collect();
        if touching.is_empty() {
            continue;
        }
        texts[l] = touching
            .iter()
            .filter_map(|&i| transcripts[i].clone())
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
    let answers = vec![None; states.len()];
    let n_texts = texts.len();
    Outcome { states, texts, answers, alternatives: vec![Vec::new(); n_texts] }
}

/// The checked outcome for one shell batch: a scaffold batch assembles
/// from its cell reads, every other batch goes through the line
/// derivation exactly as [`outcome_from_reads_cached`] does. Shells
/// decide nothing here; they hand core the batch and its reads.
pub fn outcome_from_batch_cached(
    batch: &Batch,
    reads: &[Read],
    format: TextFormat,
    cache: &mut CheckCache,
) -> Outcome {
    match &batch.scaffold {
        Some(scaffold) => scaffold_outcome(reads, format, scaffold),
        None if batch.auto => outcome_inner_auto(reads, format, cache, true),
        None => outcome_with_premise_cached(reads, format, cache, batch.premise.as_deref()),
    }
}

fn question_lines(note: &Note, q: usize) -> (Vec<&Item>, Vec<Group>) {
    if note.questions.get(q).is_none_or(|q| !q.alive) {
        return (Vec::new(), Vec::new());
    }
    let strokes: Vec<&Item> = note.in_question(q).collect();
    let groups = group(&strokes);
    (strokes, groups)
}

fn proof_key(
    reader: u32,
    format: TextFormat,
    texts: &[String],
    alternatives: &[Vec<String>],
    min_probs: &[Option<f64>],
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
        n.questions.push(Question { frame: rect(20.0, 20.0, 400.0, 300.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        n.questions.push(Question { frame: rect(450.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        n.questions.push(Question { frame: rect(450.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        let key = proof_key(1, TextFormat::Exact, &texts, &none, &probs);
        assert_eq!(key, proof_key(1, TextFormat::Exact, &texts, &none, &probs));
        // Any change to the texts, the alternatives, the reader, the
        // format or a declared strength is another key, compared in full
        // rather than by a bare hash.
        assert_ne!(
            key,
            proof_key(1, TextFormat::Exact, &["2x+6=14".to_string(), "2x=9".to_string()], &none, &probs)
        );
        let with_alt = vec![Vec::new(), vec!["x=4".to_string()]];
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &with_alt, &probs));
        assert_ne!(key, proof_key(2, TextFormat::Exact, &texts, &none, &probs));
        assert_ne!(key, proof_key(1, TextFormat::Latex, &texts, &none, &probs));
        let strong: Vec<Option<f64>> = vec![Some(0.99), Some(0.99)];
        assert_ne!(key, proof_key(1, TextFormat::Exact, &texts, &none, &strong));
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

    #[test]
    fn alternatives_are_sanitized_to_the_bound() {
        let read = Read::sure_with_alternatives(
            "x=4",
            vec!["x=4".into(), "x=5".into(), "x=5".into(), "x=6".into(), "x=7".into(), "x=8".into(), "x=9".into()],
        );
        assert_eq!(read.alternatives, ["x=5", "x=6", "x=7", "x=8"]);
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
        // pair must still be checked this far down. The filler lines
        // carry no alternatives: only the last pair is under test, and
        // readings on every filler line made this recheck the whole
        // question for each of hundreds of variants.
        let mut reads = vec![Read::sure_with_alternatives(
            "2x+6=14",
            vec!["14=2x+6".into(), "6+2x=14".into(), "2(x+3)=14".into(), "2x=14-6".into()],
        )];
        for _ in 1..38 {
            reads.push(Read::sure("2x=8"));
        }
        reads.push(Read::sure_with_alternatives("A = {1,2}", vec!["A = {1,2,3}".into(), "A = {2,1}".into()]));
        reads.push(Read::sure_with_alternatives("A ∪ {3} = {1,2,3}", vec!["A ∩ {2,3} = {2}".into()]));
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states.len(), 40);
        assert_eq!(outcome.states[39], LineState::Unsupported(StepError::AmbiguousReading), "{:?}", &outcome.states[37..]);
    }

    #[test]
    fn a_question_too_big_to_compare_is_grey_not_partly_checked() {
        // 120 lines with four readings each need more comparisons than
        // the cap allows, so no line may keep a green or red.
        let mut reads = vec![Read::sure("2x+6=14")];
        for _ in 1..120 {
            reads.push(Read::sure_with_alternatives(
                "2x=8",
                vec!["8=2x".into(), "2x-8=0".into(), "x+x=8".into(), "8=x+x".into()],
            ));
        }
        let outcome = outcome_from_reads(&reads, TextFormat::Exact);
        assert_eq!(outcome.states.len(), 120);
        assert!(
            outcome.states.iter().all(|s| matches!(s, LineState::Unsupported(_))),
            "{:?}",
            &outcome.states[..4]
        );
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
}
