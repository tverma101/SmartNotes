//! Saying what a line says, when the reader got it wrong or stayed grey.
//!
//! A correction is the writer's own statement about one line of ink. It
//! goes through the same checker as a reading, at full certainty, and
//! never reaches the page, a PDF or anyone else. It belongs to the
//! strokes it corrects: the key is a hash of those strokes alone, taken
//! relative to the line's own corner, so moving the ink, making room,
//! copying a page or editing the lines around it keeps the correction
//! on its line, while adding, erasing or splitting one of its strokes
//! leaves the key behind and the reader reads the line afresh. A
//! position is kept beside the key only to tell apart two lines written
//! stroke for stroke alike: it never decides on its own.
//!
//! Corrections are saved after the note's main payload, one small
//! record at a time. Code that does not know them opens the note and
//! ignores the records; a damaged record is dropped on its own and the
//! note still opens. Verdicts are never saved, as before.

use crate::draw::Rect;
use crate::model::{Body, Item, Note, Point, PAGE_W};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// The longest statement a correction may carry, in characters. A line
/// of working is never longer; this only bounds what a damaged record
/// or a stray edit can make the note carry.
pub const MAX_CORRECTION_CHARS: usize = 512;
/// How many reader alternatives a typed line may offer as chips.
pub const MAX_CHIPS: usize = 3;

fn put(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(FNV_PRIME);
}

fn quant(v: f32) -> u64 {
    (v * 16.0).round() as i64 as u64
}

/// What the writer says one line of ink says.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Correction {
    /// The strokes themselves, relative to the line's corner.
    pub key: u64,
    /// Where the line stood when the statement was made. Only tells
    /// apart lines whose strokes match exactly.
    pub anchor: [f32; 2],
    /// The line as typed, trimmed. Never a verdict.
    pub text: String,
}

impl Correction {
    fn sound(&self) -> bool {
        self.key != 0
            && self.anchor.iter().all(|v| v.is_finite())
            && !self.text.trim().is_empty()
            && self.text.chars().count() <= MAX_CORRECTION_CHARS
    }
}

/// The key of one line of ink: every stroke's points and widths,
/// relative to the line's top-left corner and in stroke order. The
/// same ink anywhere on the page has the same key; one point moved by
/// more than a sixteenth of a point, a stroke added or gone, or the
/// strokes split into two lines, has another.
pub fn line_key(strokes: &[&[Point]]) -> u64 {
    let (mut ox, mut oy) = (f32::MAX, f32::MAX);
    for stroke in strokes {
        for p in *stroke {
            ox = ox.min(p.x);
            oy = oy.min(p.y);
        }
    }
    if !ox.is_finite() {
        return 0;
    }
    let mut h = FNV_OFFSET;
    put(&mut h, strokes.len() as u64);
    for stroke in strokes {
        put(&mut h, stroke.len() as u64 + 1);
        for p in *stroke {
            put(&mut h, quant(p.x - ox));
            put(&mut h, quant(p.y - oy));
            put(&mut h, quant(p.r));
        }
    }
    h
}

fn ink_points(item: &Item) -> &[Point] {
    match &item.body {
        Body::Ink { points, .. } => points,
        _ => &[],
    }
}

/// The key of the line made of these items, in the order given.
pub fn key_of_items(note: &Note, ids: &[usize]) -> u64 {
    let strokes: Vec<&[Point]> = ids.iter().filter_map(|&k| note.items().get(k)).map(ink_points).filter(|p| !p.is_empty()).collect();
    line_key(&strokes)
}

/// The key of a line already grouped, from its strokes' points.
pub fn key_of_points(strokes: &[&[Point]]) -> u64 {
    line_key(strokes)
}

impl Note {
    /// The index of the correction for this line, if one plainly is
    /// the line's. With several statements on stroke-identical lines,
    /// the nearest anchor wins; an even tie belongs to none of them,
    /// so a statement never lands on the wrong line.
    fn correction_index(&self, key: u64, anchor: [f32; 2]) -> Option<usize> {
        let mut ranked: Vec<(usize, f32)> = self
            .corrections
            .iter()
            .enumerate()
            .filter(|(_, c)| c.key == key && !c.text.trim().is_empty())
            .map(|(i, c)| (i, (c.anchor[0] - anchor[0]).hypot(c.anchor[1] - anchor[1])))
            .collect();
        ranked.sort_by(|a, b| a.1.total_cmp(&b.1));
        match ranked.as_slice() {
            [] => None,
            [one] => Some(one.0),
            [first, second, ..] if second.1 - first.1 > 1.0 => Some(first.0),
            _ => None,
        }
    }

    /// The writer's statement for the line with this key at this
    /// anchor, if the ink still carries one.
    pub fn correction_for(&self, key: u64, anchor: [f32; 2]) -> Option<&Correction> {
        self.correction_index(key, anchor).map(|i| &self.corrections[i])
    }

    /// Resolves statements onto the given lines, in order. A
    /// statement binds to the nearest still-unclaimed line carrying
    /// its strokes, however far the line has travelled; a statement
    /// exactly between two matching lines binds to neither, so it
    /// never lands on the wrong line.
    pub fn resolve_corrections(&self, lines: &[(u64, [f32; 2])]) -> Vec<Option<String>> {
        let mut out: Vec<Option<String>> = vec![None; lines.len()];
        let mut pairs: Vec<(f32, usize, usize)> = Vec::new();
        for (ci, c) in self.corrections.iter().enumerate() {
            if c.key == 0 || c.text.trim().is_empty() {
                continue;
            }
            for (li, &(k, a)) in lines.iter().enumerate() {
                if k == c.key {
                    pairs.push(((c.anchor[0] - a[0]).hypot(c.anchor[1] - a[1]), ci, li));
                }
            }
        }
        pairs.sort_by(|x, y| x.0.total_cmp(&y.0));
        // A statement whose nearest lines tie exactly belongs to none.
        let mut tied = vec![false; self.corrections.len()];
        let mut seen: Vec<(usize, f32, usize)> = Vec::new();
        for &(d, ci, _) in &pairs {
            match seen.iter_mut().find(|e| e.0 == ci) {
                None => seen.push((ci, d, 1)),
                Some(e) if d == e.1 => e.2 += 1,
                Some(_) => {}
            }
        }
        for (ci, _, count) in seen {
            if count > 1 && ci < tied.len() {
                tied[ci] = true;
            }
        }
        let mut used_c = vec![false; self.corrections.len()];
        let mut used_l = vec![false; lines.len()];
        for &(_, ci, li) in &pairs {
            if ci >= tied.len() || tied[ci] || used_c[ci] || used_l[li] {
                continue;
            }
            used_c[ci] = true;
            used_l[li] = true;
            out[li] = Some(self.corrections[ci].text.clone());
        }
        out
    }

    /// Says what this line says, or takes the statement back when the
    /// text is blank. A second statement on stroke-identical ink is
    /// kept beside the first, told apart by where the line stands.
    pub fn set_correction(&mut self, key: u64, anchor: [f32; 2], text: &str) {
        let text = text.trim().to_string();
        if key == 0 {
            return;
        }
        if text.is_empty() {
            if let Some(i) = self.correction_index(key, anchor) {
                self.corrections.remove(i);
            }
            return;
        }
        if let Some(i) = self.correction_index(key, anchor) {
            let near = (self.corrections[i].anchor[0] - anchor[0]).hypot(self.corrections[i].anchor[1] - anchor[1]) <= 1.0;
            if near {
                self.corrections[i].text = text;
                self.corrections[i].anchor = anchor;
                return;
            }
        }
        self.corrections.push(Correction { key, anchor, text });
    }

    /// A stamp over the statements on these lines, in order, so a
    /// changed statement changes the identity of the ink it belongs
    /// to and a reply made under the old statement cannot land.
    pub fn corrections_stamp(&self, lines: &[(u64, [f32; 2])]) -> u64 {
        let mut h = FNV_OFFSET;
        for &(key, anchor) in lines {
            match self.correction_for(key, anchor) {
                Some(c) => {
                    put(&mut h, 1);
                    for b in c.text.as_bytes() {
                        put(&mut h, *b as u64 + 1);
                    }
                }
                None => put(&mut h, 0),
            }
        }
        h
    }
}

/// The keys of every line of writing on this note: boxed rows and
/// loose rows alike.
pub fn live_keys(note: &Note) -> HashSet<u64> {
    let mut keys = HashSet::new();
    for q in note.alive() {
        let rows = note.rows(q);
        for g in &rows.groups {
            let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
            let key = key_of_items(note, &ids);
            if key != 0 {
                keys.insert(key);
            }
        }
    }
    for spec in crate::auto::find(note) {
        for line in &spec.lines {
            let key = key_of_items(note, &line.strokes);
            if key != 0 {
                keys.insert(key);
            }
        }
    }
    keys
}

/// Drops statements whose ink is no longer on the note. Kept on the
/// live note while editing, so undoing the edit that changed the ink
/// brings the ink and its statement back together; dropped for good
/// when the note is saved or copied clean.
pub fn prune_orphans(note: &mut Note) {
    if note.corrections.is_empty() {
        return;
    }
    let keys = live_keys(note);
    note.corrections.retain(|c| c.sound() && keys.contains(&c.key));
}

/// The records to carry after a note's saved payload: each statement
/// on its own, length first, so one damaged record can be skipped
/// without losing the rest or the note.
pub fn trailer(corrections: &[Correction]) -> Vec<u8> {
    let mut out = Vec::new();
    for c in corrections {
        if !c.sound() {
            continue;
        }
        let Ok(bytes) = postcard::to_stdvec(c) else { continue };
        out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&bytes);
    }
    out
}

/// The statements in records written by [`trailer`]. Anything damaged
/// is dropped on its own; the note it follows is never at stake.
pub fn parse_trailer(bytes: &[u8]) -> Vec<Correction> {
    let mut out = Vec::new();
    let mut at = 0;
    while at + 4 <= bytes.len() {
        let len = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        at += 4;
        if len == 0 || len > MAX_CORRECTION_CHARS * 16 || at + len > bytes.len() {
            break;
        }
        if let Ok(c) = postcard::from_bytes::<Correction>(&bytes[at..at + len]) {
            if c.sound() {
                out.push(c);
            }
        }
        at += len;
    }
    out
}

/// Clamps a panel under `bounds` so it neither covers the line nor
/// runs off the page sideways.
pub fn panel_x(bounds: Rect, width: f32) -> f32 {
    bounds.x.clamp(8.0, (PAGE_W - width - 8.0).max(8.0))
}

use crate::app::{App, Ask, Field, Hit, Keys, LiveTip, Screen, Typing};
use crate::draw::Face;
use crate::model::Undo;
use crate::reader::{Outcome, Read, TextFormat};
use crate::theme::{alpha, seen, PAPER, PLUM, SOFT, TEXT};

/// The line being corrected, as it stands now. The key says which ink;
/// the rest only say where to check it and where to put the typed line.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ReadingTarget {
    pub key: u64,
    pub anchor: [f32; 2],
    pub q: Option<usize>,
    pub auto: Option<u64>,
    pub line: usize,
    pub bounds: Rect,
}

impl ReadingTarget {
    fn fresh(&self, key: u64, anchor: [f32; 2], bounds: Rect, line: usize) -> Self {
        ReadingTarget { key, anchor, bounds, line, ..self.clone() }
    }
}

impl App {
    fn open_note(&self) -> Option<usize> {
        match self.screen {
            Screen::Note(i) => Some(i),
            _ => None,
        }
    }

    /// A boxed line by its key: its row, its strokes and its bounds.
    fn boxed_line(&self, i: usize, q: usize, key: u64) -> Option<(usize, Vec<usize>, Rect)> {
        let note = &self.notes[i];
        let rows = note.rows(q);
        for (l, g) in rows.groups.iter().enumerate() {
            let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
            if key_of_items(note, &ids) == key {
                return Some((l, ids, Rect { x: g.left, y: g.top, w: g.right - g.left, h: g.bottom - g.top }));
            }
        }
        None
    }

    /// The line's key, anchor and bounds for a boxed row.
    fn boxed_key(&self, i: usize, q: usize, l: usize) -> Option<(u64, [f32; 2], Rect)> {
        let note = &self.notes[i];
        let rows = note.rows(q);
        let g = rows.groups.get(l)?;
        let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
        Some((key_of_items(note, &ids), [g.left, g.top], Rect { x: g.left, y: g.top, w: g.right - g.left, h: g.bottom - g.top }))
    }

    /// The same for one line of loose handwriting in a derived spec.
    fn auto_key(&self, i: usize, spec: &crate::auto::AutoSpec, l: usize) -> Option<(u64, [f32; 2], Rect)> {
        let line = spec.lines.get(l)?;
        Some((key_of_items(&self.notes[i], &line.strokes), [line.left, line.top], line.bounds()))
    }

    fn auto_spec(&self, i: usize, key: u64) -> Option<crate::auto::AutoSpec> {
        let id = self.notes[i].id;
        self.auto_now.as_ref().and_then(|(x, _, specs)| (*x == id).then(|| specs.iter().find(|s| s.key == key).cloned()).flatten())
    }

    /// The line a live card is about, ready to be corrected. Scripted
    /// lines and scaffold cells are not handwritten lines of work, so
    /// they cannot be corrected this way.
    pub(crate) fn tip_target(&self, t: &LiveTip) -> Option<ReadingTarget> {
        let i = self.open_note()?;
        let note = &self.notes[i];
        if let Some(key) = t.auto {
            let spec = self.auto_spec(i, key)?;
            let (k, anchor, bounds) = self.auto_key(i, &spec, t.line)?;
            return Some(ReadingTarget { key: k, anchor, q: None, auto: Some(key), line: t.line, bounds });
        }
        if note.questions.get(t.q).is_none_or(|q| !q.alive || q.script.is_some() || q.division.is_some()) {
            return None;
        }
        let (k, anchor, bounds) = self.boxed_key(i, t.q, t.line)?;
        Some(ReadingTarget { key: k, anchor, q: Some(t.q), auto: None, line: t.line, bounds })
    }

    /// The target as the ink stands now, following its key if the
    /// lines around it moved it in the list.
    fn resolve_target(&self, i: usize, target: &ReadingTarget) -> Option<ReadingTarget> {
        // The line the writer pointed at wins when its strokes still
        // match; stroke-identical twins must not steal the target.
        // Otherwise the nearest line carrying the strokes follows it.
        let near = |anchor: [f32; 2], other: [f32; 2]| (anchor[0] - other[0]).hypot(anchor[1] - other[1]);
        if let Some(key) = target.auto {
            let spec = self.auto_spec(i, key).or_else(|| crate::auto::find(&self.notes[i]).into_iter().find(|s| s.key == key))?;
            let mut best: Option<(usize, f32)> = None;
            for (l, line) in spec.lines.iter().enumerate() {
                let k = key_of_items(&self.notes[i], &line.strokes);
                if k != target.key {
                    continue;
                }
                if l == target.line {
                    return Some(target.fresh(k, [line.left, line.top], line.bounds(), l));
                }
                let d = near(target.anchor, [line.left, line.top]);
                if best.is_none_or(|(_, bd)| d < bd) {
                    best = Some((l, d));
                }
            }
            let (l, _) = best?;
            let line = &spec.lines[l];
            return Some(target.fresh(target.key, [line.left, line.top], line.bounds(), l));
        }
        let q = target.q?;
        let note = &self.notes[i];
        let rows = note.rows(q);
        let mut best: Option<(usize, Rect, f32)> = None;
        for (l, g) in rows.groups.iter().enumerate() {
            let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
            if key_of_items(note, &ids) != target.key {
                continue;
            }
            let bounds = Rect { x: g.left, y: g.top, w: g.right - g.left, h: g.bottom - g.top };
            if l == target.line {
                return Some(target.fresh(target.key, [bounds.x, bounds.y], bounds, l));
            }
            let d = near(target.anchor, [g.left, g.top]);
            if best.is_none_or(|(_, _, bd)| d < bd) {
                best = Some((l, bounds, d));
            }
        }
        let (l, bounds, _) = best?;
        Some(target.fresh(target.key, [bounds.x, bounds.y], bounds, l))
    }

    /// What is currently said about this line: the writer's statement
    /// if there is one, else the reader's confident reading.
    fn line_said(&self, i: usize, target: &ReadingTarget) -> (String, bool) {
        let note = &self.notes[i];
        // Resolved among the lines around this one, so a statement on
        // stroke-identical ink next door is never read as this line's.
        let keys: Vec<(u64, [f32; 2])> = if let Some(key) = target.auto {
            match self.auto_spec(i, key) {
                Some(spec) => spec.lines.iter().map(|line| (key_of_items(note, &line.strokes), [line.left, line.top])).collect(),
                None => Vec::new(),
            }
        } else if let Some(q) = target.q {
            if note.questions.get(q).is_some() {
                let rows = note.rows(q);
                rows.groups
                    .iter()
                    .map(|g| {
                        let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
                        (key_of_items(note, &ids), [g.left, g.top])
                    })
                    .collect()
            } else {
                Vec::new()
            }
        } else {
            Vec::new()
        };
        if let Some(Some(text)) = note.resolve_corrections(&keys).get(target.line) {
            return (text.clone(), true);
        }
        if keys.is_empty() {
            if let Some(c) = note.correction_for(target.key, target.anchor) {
                return (c.text.clone(), true);
            }
        }
        let text = if let Some(key) = target.auto {
            note.auto_texts.get(&key).and_then(|t| t.get(target.line)).cloned().unwrap_or_default()
        } else if let Some(q) = target.q {
            note.line_texts.get(&q).and_then(|t| t.get(target.line)).cloned().unwrap_or_default()
        } else {
            String::new()
        };
        (text, false)
    }

    /// The reader's alternatives for this line, at most [`MAX_CHIPS`].
    pub(crate) fn alternatives_for(&self, i: usize, target: &ReadingTarget) -> Vec<String> {
        let note = &self.notes[i];
        let alts = if let Some(key) = target.auto {
            note.auto_alternatives.get(&key).and_then(|t| t.get(target.line)).cloned()
        } else if let Some(q) = target.q {
            note.line_alternatives.get(&q).and_then(|t| t.get(target.line)).cloned()
        } else {
            None
        };
        alts.unwrap_or_default().into_iter().take(MAX_CHIPS).collect()
    }

    /// Opens the typed line for one handwritten line, prefilled with
    /// what is currently said about it. The live card goes away: the
    /// typed line takes its place under the ink.
    pub(crate) fn open_reading(&mut self, target: ReadingTarget) {
        if self.typing.is_some() || target.key == 0 {
            return;
        }
        let Some(i) = self.open_note() else { return };
        let Some(target) = self.resolve_target(i, &target).or(Some(target)) else { return };
        let (text, _) = self.line_said(i, &target);
        let caret = text.chars().count();
        self.live_tip = None;
        self.reading_target = Some(target);
        self.typing = Some(Typing { field: Field::ReadingCorrection, text, caret });
        self.asks.push(Ask::Keyboard(Keys::Text));
        self.dirty = true;
    }

    /// Finishes the typed line. Done keeps the statement; anything
    /// else changes nothing. An unchanged line, or a blank line with
    /// no statement to take back, is no edit at all, so nothing is
    /// pinned and nothing is queued for undo.
    pub(crate) fn finish_reading(&mut self, keep: bool, text: &str) {
        let Some(target) = self.reading_target.take() else { return };
        if !keep {
            return;
        }
        let Some(i) = self.open_note() else { return };
        let Some(target) = self.resolve_target(i, &target).or(Some(target.clone())) else { return };
        let (_, corrected) = self.line_said(i, &target);
        let said = text.trim();
        if corrected && said.is_empty() {
            // Taking the statement back.
        } else if said.is_empty() || said == self.line_said(i, &target).0.trim() {
            return;
        }
        let id = self.notes[i].id;
        let old_texts: Vec<String> = if let Some(key) = target.auto {
            self.notes[i].auto_texts.get(&key).cloned().unwrap_or_default()
        } else if let Some(q) = target.q {
            self.notes[i].line_texts.get(&q).cloned().unwrap_or_default()
        } else {
            Vec::new()
        };
        let before = self.notes[i].corrections.clone();
        self.notes[i].set_correction(target.key, target.anchor, said);
        if self.notes[i].corrections == before {
            return;
        }
        self.notes[i].record(Undo::Corrections(before));
        // A new revision, so settled loose groupings are rederived
        // under the new statement's stamp.
        let _ = self.notes[i].items_mut().len();
        self.touch(i);
        // Anything already asked for settles nothing now: the
        // statement wins over a reply still on its way.
        self.invalidate_reader(true);
        // The statement is judged on the spot below, and the reader is
        // asked again too, so its own reading (or its alternatives)
        // replaces the local answer when it lands; taking a statement
        // back likewise returns the line to the reader afresh.
        self.ink_changed();
        if let Some(key) = target.auto {
            self.read.invalidate_auto(id, key);
            let note = &mut self.notes[i];
            note.auto_states.remove(&key);
            note.auto_texts.remove(&key);
            note.auto_answers.remove(&key);
            note.auto_alternatives.remove(&key);
            note.auto_stamps.remove(&key);
            self.recheck_auto(i, key, &old_texts, Some(target.line), corrected);
        } else if let Some(q) = target.q {
            self.read.invalidate_question(id, q);
            let keep: Vec<usize> = self.notes[i].line_sigs.keys().copied().filter(|&x| x != q).collect();
            self.notes[i].retain_verdicts(&keep);
            self.recheck_boxed(i, q, &old_texts, Some(target.line), corrected);
        }
        self.dirty = true;
    }

    fn said_read(&self, text: &str, skip: bool) -> Read {
        if skip || text.trim().is_empty() {
            Read::unsure()
        } else {
            Read::sure(text.to_string()).with_min_prob(1.0)
        }
    }

    /// Checks a boxed question again on this thread, from the
    /// statements and the readings already trusted. This is the path
    /// with no reader at all; with one, its fresh read replaces this
    /// answer when it lands.
    fn recheck_boxed(&mut self, i: usize, q: usize, old_texts: &[String], skip: Option<usize>, was_corrected: bool) {
        let note = &self.notes[i];
        if note.questions.get(q).is_none_or(|x| !x.alive || x.script.is_some() || x.division.is_some()) {
            return;
        }
        let rows = note.rows(q);
        let keys: Vec<(u64, [f32; 2])> = rows
            .groups
            .iter()
            .map(|g| {
                let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
                (key_of_items(note, &ids), [g.left, g.top])
            })
            .collect();
        let resolved = note.resolve_corrections(&keys);
        let mut reads = Vec::with_capacity(rows.groups.len());
        for (l, text) in resolved.iter().enumerate() {
            let read = match text {
                Some(t) => Read::sure(t.clone()).with_min_prob(1.0),
                None => self.said_read(old_texts.get(l).map_or("", String::as_str), skip == Some(l) && was_corrected),
            };
            reads.push(read);
        }
        let premise = note.premise_text(q).map(str::to_owned);
        let outcome = crate::reader::outcome_with_premise_cached(&reads, TextFormat::Exact, &mut crate::check::CheckCache::new(), premise.as_deref());
        let lines = note.lines(q);
        let Some(first) = lines.first() else { return };
        let job = crate::read::Job {
            note: note.id,
            question: q,
            auto: None,
            top: first.top,
            bottom: first.bottom,
            left: first.left,
            right: first.right,
            fingerprint: first.fingerprint,
            stamp: crate::read::stamp(note, q),
        };
        let texts = outcome.texts.clone();
        let answers = outcome.answers.clone();
        if self.apply_read_full(&job, outcome.states, texts.clone(), answers.clone(), outcome.alternatives.clone()) {
            self.record_handwritten(i, q, &texts);
            self.notes[i].line_texts.insert(q, texts);
            self.notes[i].line_answers.insert(q, answers);
        }
    }

    /// The same again for loose handwriting, derived afresh so it
    /// also works when no reader ever grouped the ink.
    fn recheck_auto(&mut self, i: usize, key: u64, old_texts: &[String], skip: Option<usize>, was_corrected: bool) {
        let specs = crate::auto::find(&self.notes[i]);
        let Some(spec) = specs.iter().find(|s| s.key == key).cloned() else { return };
        let id = self.notes[i].id;
        let rev = self.notes[i].rev();
        self.auto_now = Some((id, rev, specs.clone()));
        self.read.set_auto_specs(id, specs);
        let note = &self.notes[i];
        let keys: Vec<(u64, [f32; 2])> = spec.lines.iter().map(|line| (key_of_items(note, &line.strokes), [line.left, line.top])).collect();
        let resolved = note.resolve_corrections(&keys);
        let mut reads = Vec::with_capacity(spec.lines.len());
        for (l, text) in resolved.iter().enumerate() {
            let read = match text {
                Some(t) => Read::sure(t.clone()).with_min_prob(1.0),
                None => self.said_read(old_texts.get(l).map_or("", String::as_str), skip == Some(l) && was_corrected),
            };
            reads.push(read);
        }
        let outcome = crate::reader::outcome_auto_from_reads_cached(&reads, TextFormat::Exact, &mut crate::check::CheckCache::new());
        let first = &spec.lines[0];
        let job = crate::read::Job {
            note: id,
            question: 0,
            auto: Some(key),
            top: first.top,
            bottom: first.bottom,
            left: first.left,
            right: first.right,
            fingerprint: first.fingerprint,
            stamp: spec.stamp,
        };
        self.apply_read_full(&job, outcome.states, outcome.texts, outcome.answers, outcome.alternatives);
    }

    /// Puts the writer's statements into the reads a finished batch is
    /// about to be checked from, at full certainty. The lines after a
    /// corrected one are then judged again in its light, and a reader
    /// reply that settles later cannot take the statement back.
    pub(crate) fn replace_reads(&mut self, job: &crate::read::Job, reads: &mut [Read]) {
        let Some(i) = self.open_note() else { return };
        if self.notes[i].id != job.note || self.notes[i].corrections.is_empty() {
            return;
        }
        if let Some(key) = job.auto {
            let Some(spec) = self.auto_spec(i, key) else { return };
            let keys: Vec<(u64, [f32; 2])> = spec.lines.iter().map(|line| (key_of_items(&self.notes[i], &line.strokes), [line.left, line.top])).collect();
            let resolved = self.notes[i].resolve_corrections(&keys);
            for (l, text) in resolved.iter().enumerate() {
                if let (Some(read), Some(t)) = (reads.get_mut(l), text) {
                    *read = Read::sure(t.clone()).with_min_prob(1.0);
                }
            }
            return;
        }
        let q = job.question;
        if self.notes[i].questions.get(q).is_none_or(|x| !x.alive || x.script.is_some() || x.division.is_some()) {
            return;
        }
        let rows = self.notes[i].rows(q);
        let keys: Vec<(u64, [f32; 2])> = rows
            .groups
            .iter()
            .map(|g| {
                let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
                (key_of_items(&self.notes[i], &ids), [g.left, g.top])
            })
            .collect();
        let resolved = self.notes[i].resolve_corrections(&keys);
        for (l, text) in resolved.iter().enumerate() {
            if let (Some(read), Some(t)) = (reads.get_mut(l), text) {
                *read = Read::sure(t.clone()).with_min_prob(1.0);
            }
        }
    }

    /// The statements in one job's scope, as (line, text) pairs.
    fn scope_corrections(&self, i: usize, job: &crate::read::Job) -> Vec<(usize, String)> {
        let note = &self.notes[i];
        let keys: Vec<(u64, [f32; 2])> = if let Some(key) = job.auto {
            let Some(spec) = self.auto_spec(i, key) else { return Vec::new() };
            spec.lines.iter().map(|line| (key_of_items(note, &line.strokes), [line.left, line.top])).collect()
        } else {
            let q = job.question;
            if note.questions.get(q).is_none_or(|x| !x.alive || x.script.is_some() || x.division.is_some()) {
                return Vec::new();
            }
            let rows = note.rows(q);
            rows.groups
                .iter()
                .map(|g| {
                    let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
                    (key_of_items(note, &ids), [g.left, g.top])
                })
                .collect()
        };
        note.resolve_corrections(&keys).into_iter().enumerate().filter_map(|(l, t)| t.map(|text| (l, text))).collect()
    }

    fn scope_lines(&self, i: usize, job: &crate::read::Job) -> usize {
        if let Some(key) = job.auto {
            self.auto_spec(i, key).map_or(0, |s| s.lines.len())
        } else {
            self.notes[i].lines(job.question).len()
        }
    }

    /// A checked reply made from reads taken before a statement was
    /// given says the old reading again. When it disagrees with a
    /// statement on its lines, check it again here from the texts it
    /// did trust, with the statement at full certainty.
    pub(crate) fn corrected_outcome(&mut self, job: &crate::read::Job, outcome: Outcome) -> Outcome {
        let Some(i) = self.open_note() else { return outcome };
        if self.notes[i].id != job.note {
            return outcome;
        }
        let said = self.scope_corrections(i, job);
        if said.is_empty() {
            return outcome;
        }
        if said.iter().all(|(l, text)| outcome.texts.get(*l).is_some_and(|t| t.trim() == text.trim())) {
            return outcome;
        }
        let n = self.scope_lines(i, job);
        if n == 0 {
            return outcome;
        }
        let reads: Vec<Read> = (0..n)
            .map(|l| match said.iter().find(|(x, _)| *x == l) {
                Some((_, text)) => Read::sure(text.clone()).with_min_prob(1.0),
                None => match outcome.texts.get(l).filter(|t| !t.trim().is_empty()) {
                    Some(text) => {
                        let mut read = Read::sure(text.clone()).with_min_prob(1.0);
                        read.alternatives = outcome.alternatives.get(l).cloned().unwrap_or_default();
                        read
                    }
                    None => Read::unsure(),
                },
            })
            .collect();
        if job.auto.is_some() {
            crate::reader::outcome_auto_from_reads_cached(&reads, TextFormat::Exact, &mut crate::check::CheckCache::new())
        } else {
            let premise = self.notes[i].premise_text(job.question).map(str::to_owned);
            crate::reader::outcome_with_premise_cached(&reads, TextFormat::Exact, &mut crate::check::CheckCache::new(), premise.as_deref())
        }
    }

    /// The loose line a selection is exactly one line of, ready to be
    /// typed over. Words, doodles and diagrams group into no line or
    /// several, and boxed ink already has its grey mark to tap, so
    /// neither is offered here.
    pub(crate) fn check_line_target(&self) -> Option<ReadingTarget> {
        let i = self.open_note()?;
        let note = &self.notes[i];
        let sel = self.selection.as_ref()?;
        if sel.ids.is_empty() {
            return None;
        }
        let mut items: Vec<&Item> = Vec::with_capacity(sel.ids.len());
        for &k in &sel.ids {
            let item = note.items().get(k)?;
            if !item.alive || !item.is_writing() || item.question.is_some() {
                return None;
            }
            items.push(item);
        }
        let groups = crate::lines::group(&items);
        if groups.len() != 1 || groups[0].strokes.len() != items.len() {
            return None;
        }
        let g = &groups[0];
        let points: Vec<&[Point]> = items.iter().map(|it| ink_points(it)).collect();
        let key = line_key(&points);
        if key == 0 {
            return None;
        }
        let bounds = Rect { x: g.left, y: g.top, w: g.right - g.left, h: g.bottom - g.top };
        let (auto, line) = crate::auto::find(note)
            .into_iter()
            .find_map(|spec| {
                spec.lines.iter().position(|l| key_of_items(note, &l.strokes) == key).map(|l| (Some(spec.key), l))
            })
            .unwrap_or((None, 0));
        Some(ReadingTarget { key, anchor: [g.left, g.top], q: None, auto, line, bounds })
    }

    /// The unread loose line two fingers at world `a` and `b` spread
    /// over, astride its bottom edge. A decided line is the step
    /// gesture's, and ink with no checker answer stays unmarked; this
    /// only offers the typed line on release. The caller has already
    /// kept graphs, overlays and presses out of the way.
    pub(crate) fn unread_loose_target(&self, a: [f32; 2], b: [f32; 2]) -> Option<ReadingTarget> {
        let i = self.open_note()?;
        let note = &self.notes[i];
        let cam = self.camera;
        let margin = 24.0 / cam.zoom.max(0.05);
        let (lo, hi) = (a[1].min(b[1]), a[1].max(b[1]));
        let mid_y = (a[1] + b[1]) / 2.0;
        let mut best: Option<(f32, ReadingTarget)> = None;
        for spec in crate::auto::find(note) {
            let frame = spec.bounds();
            let inside_x = |x: f32| x >= frame.x - margin && x <= frame.right() + margin;
            if !inside_x(a[0]) || !inside_x(b[0]) || lo < frame.y - margin {
                continue;
            }
            if note.alive().any(|q| note.questions[q].frame.has(a[0], a[1]) || note.questions[q].frame.has(b[0], b[1])) {
                continue;
            }
            for (l, line) in spec.lines.iter().enumerate() {
                let decided = note.auto_states.get(&spec.key).and_then(|s| s.get(l)).is_some_and(|s| crate::app::state_live_mark(s).is_some());
                if decided {
                    continue;
                }
                if !(lo < line.bottom && hi >= line.bottom) {
                    continue;
                }
                let (lx, lx1) = (line.left - 16.0 - margin, line.right + 32.0 + margin);
                if !(lx <= a[0] && a[0] <= lx1 && lx <= b[0] && b[0] <= lx1) || hi > frame.bottom() + 4.0 * margin {
                    continue;
                }
                let key = key_of_items(note, &line.strokes);
                if key == 0 || note.correction_for(key, [line.left, line.top]).is_some() {
                    continue;
                }
                let d = (mid_y - line.bottom).abs();
                let target = ReadingTarget { key, anchor: [line.left, line.top], q: None, auto: Some(spec.key), line: l, bounds: line.bounds() };
                if best.as_ref().is_none_or(|(bd, _)| d < *bd) {
                    best = Some((d, target));
                }
            }
        }
        best.map(|(_, t)| t)
    }

    /// Opens the typed line for the loose line with this key in the
    /// derived question `auto`, as the ink stands now.
    pub(crate) fn open_reading_for(&mut self, auto: Option<u64>, q: Option<usize>, key: u64) {
        let Some(i) = self.open_note() else { return };
        let target = if let Some(spec_key) = auto {
            let spec = self.auto_spec(i, spec_key).or_else(|| crate::auto::find(&self.notes[i]).into_iter().find(|s| s.key == spec_key));
            spec.and_then(|spec| {
                spec.lines.iter().enumerate().find_map(|(l, line)| {
                    (key_of_items(&self.notes[i], &line.strokes) == key)
                        .then(|| ReadingTarget { key, anchor: [line.left, line.top], q: None, auto: Some(spec_key), line: l, bounds: line.bounds() })
                })
            })
        } else {
            q.and_then(|q| self.boxed_line(i, q, key).map(|(l, _, bounds)| ReadingTarget { key, anchor: [bounds.x, bounds.y], q: Some(q), auto: None, line: l, bounds }))
        };
        if let Some(target) = target {
            self.open_reading(target);
        }
    }

    /// The reading row a live card carries under the hint and the
    /// answer: what was read from this line, quietly, with the way to
    /// say otherwise. Nothing here is the answer; the row only ever
    /// repeats the writer's own ink, read back.
    pub(crate) fn reading_row(&self, t: &LiveTip) -> Option<(String, String, &'static str)> {
        let i = self.open_note()?;
        let target = self.tip_target(t)?;
        let target = self.resolve_target(i, &target)?;
        let (text, corrected) = self.line_said(i, &target);
        let label = if corrected {
            "Your line"
        } else if text.trim().is_empty() {
            "Not read"
        } else {
            "Read as"
        };
        let action = if text.trim().is_empty() { "Type this line" } else { "Fix reading" };
        Some((label.to_string(), text, action))
    }

    /// The height the reading row needs, or none when the card has no
    /// handwritten line to read back. Narrow cards stack the control
    /// under the reading.
    pub(crate) fn reading_row_h(&self, t: &LiveTip, w: f32) -> f32 {
        if self.reading_row(t).is_none() {
            return 0.0;
        }
        let n = self.near();
        if w < 340.0 * n { 104.0 * n } else { 62.0 * n }
    }

    /// Draws the reading row at `foot`, returning nothing: the paper
    /// was already laid down for it by the caller.
    pub(crate) fn draw_reading_row(&mut self, t: &LiveTip, x: f32, foot: f32, w: f32, k: f32, inks: [crate::theme::Rgba; 5]) {
        let Some((label, text, action)) = self.reading_row(t) else { return };
        let [paper, plum, plain, soft, rule] = inks;
        let n = self.near();
        let stacked = w < 340.0 * n;
        let baseline = foot + 40.0 * n;
        let action_w = self.scene.text.width(Face::SemiBold, 16.0 * n, action) + 46.0 * n;
        let button = |app: &mut App, bx: f32, by: f32| {
            let r = Rect { x: bx, y: by, w: action_w, h: 36.0 * n };
            let l = &mut app.scene.over;
            l.round(r, 10.0 * n, 1.5, alpha(paper, k), alpha(plum, k));
            crate::icons::icon(l, crate::icons::PEN, bx + 19.0 * n, by + 18.0 * n, 0.72 * n, alpha(plum, k));
            l.text(&mut app.scene.text, Face::SemiBold, 16.0 * n, bx + 32.0 * n, by + 24.0 * n, alpha(plum, k), action);
            let scale = (app.camera.zoom * app.scene.density).max(0.05);
            let pad = ((40.0 / scale) - 36.0 * n).max(0.0) / 2.0;
            let hit = app.camera.to_screen(r.grow(pad));
            app.hit(hit, Hit::LiveFix);
        };
        self.scene.over.fill(Rect { x, y: foot + 5.0 * n, w, h: 1.0 }, alpha(rule, k));
        let label_w = self.scene.text.width(Face::SemiBold, 15.0 * n, &label);
        self.scene.over.text(&mut self.scene.text, Face::SemiBold, 15.0 * n, x, baseline, alpha(soft, k), &label);
        if !text.trim().is_empty() {
            let room = if stacked { w - label_w - 20.0 * n } else { w - label_w - action_w - 28.0 * n };
            let mx = x + label_w + 12.0 * n;
            match crate::mathtext::layout(&text, &self.scene.text) {
                Some(lay) => {
                    // A tall fraction stays between the rule and the card's edge.
                    let tall = (32.0 * n / lay.ascent.max(0.1)).min(24.0 * n / lay.descent.max(0.1));
                    let em = (room / lay.width.max(0.1)).min(tall).clamp(11.0, 25.0 * n);
                    crate::mathtext::draw(&mut self.scene.over, &mut self.scene.text, &lay, em, mx, baseline + 2.0, alpha(plain, k));
                }
                None => {
                    let size = if stacked { 19.0 * n } else { (19.0 * n).min(room.max(60.0) / text.chars().count().max(1) as f32 * 1.8) };
                    self.scene.over.text(&mut self.scene.text, Face::Regular, size.clamp(13.0, 19.0 * n), mx, baseline, alpha(plain, k), &text);
                }
            }
            if stacked {
                button(self, x + (w - action_w).max(0.0), foot + 60.0 * n);
            } else {
                button(self, x + w - action_w, baseline - 24.0 * n);
            }
        } else if stacked {
            button(self, x, foot + 60.0 * n);
        } else {
            button(self, x + label_w + 14.0 * n, baseline - 24.0 * n);
        }
    }

    /// The typed line for one correction, under its ink. Set as maths
    /// as it is typed, with the reader's other readings offered above
    /// it. It never covers the line it corrects and lifts clear of the
    /// tools at the foot of the screen when there is room to do both.
    pub(crate) fn draw_reading_panel(&mut self) {
        let Some(t) = &self.typing else { return };
        if !matches!(t.field, Field::ReadingCorrection) {
            return;
        }
        let text = t.text.clone();
        let caret = t.caret;
        let Some(stored) = self.reading_target.clone() else { return };
        let Some(i) = self.open_note() else { return };
        let target = self.resolve_target(i, &stored).unwrap_or(stored);
        let bounds = target.bounds;
        let (said, _) = self.line_said(i, &target);
        let chips: Vec<String> = self
            .alternatives_for(i, &target)
            .into_iter()
            .filter(|c| c.trim() != text.trim() && c.trim() != said.trim())
            .take(MAX_CHIPS)
            .collect();
        let paper = self.notes[i].paper_at(bounds.y + bounds.h / 2.0);
        let plain = seen(TEXT, paper);
        let soft = seen(SOFT, paper);
        let plum = seen(PLUM, paper);
        let scale = (self.camera.zoom * self.scene.density).max(0.05);
        let em_want = (bounds.h * 0.62).clamp(18.0, 30.0);
        let field_w = bounds.w.max(430.0).clamp(320.0, 560.0).min(PAGE_W - 16.0);
        let done_w = 92.0;
        let cancel_w = self.scene.text.width(Face::Regular, 17.0, "Cancel") + 24.0;
        let inner_w = field_w;
        let field_h = (em_want * 2.1).max(52.0);
        let chips_h = if chips.is_empty() { 0.0 } else { 52.0 };
        let panel_w = inner_w + 32.0;
        let panel_h = 16.0 + 26.0 + chips_h + field_h + 16.0;
        let mut px = panel_x(bounds, panel_w);
        let mut py = bounds.bottom() + 10.0;
        // Keep clear of the tools at the foot, without covering the line.
        let floor_s = self.floor();
        let bottom_s = py * scale + self.camera.y;
        // `to_screen` folds the camera in; use it rather than the scale.
        let probe = self.camera.to_screen(Rect { x: px, y: py + panel_h, w: 1.0, h: 1.0 });
        let _ = bottom_s;
        if probe.y > floor_s - 8.0 {
            let shift = (probe.y - (floor_s - 8.0)) / scale;
            py -= shift;
            if py < bounds.bottom() + 6.0 {
                py = bounds.bottom() + 6.0;
            }
        }
        let probe2 = self.camera.to_screen(Rect { x: px, y: py, w: panel_w, h: panel_h });
        if probe2.x < 8.0 {
            px += (8.0 - probe2.x) / scale;
        }
        if probe2.x + probe2.w > self.w - 8.0 {
            px -= (probe2.x + probe2.w - (self.w - 8.0)) / scale;
        }
        let panel = Rect { x: px, y: py, w: panel_w, h: panel_h };
        let label = if said.trim().is_empty() { "Type this line" } else { "Fix reading" };
        let label_w = self.scene.text.width(Face::SemiBold, 17.0, label);
        let hint_w = self.scene.text.width(Face::Regular, 15.0, "Done checks it");
        let mut pending: Vec<(Rect, Hit)> = Vec::new();
        let l = &mut self.scene.over;
        l.round(panel, 14.0, 1.5, alpha(paper, 0.98), alpha(plum, 0.55));
        let lx = px + 16.0;
        let ly = py + 16.0;
        l.text(&mut self.scene.text, Face::SemiBold, 17.0, lx, ly + 18.0, plain, label);
        if lx + label_w + 16.0 + hint_w < px + panel_w - 16.0 {
            l.text(&mut self.scene.text, Face::Regular, 15.0, lx + label_w + 16.0, ly + 18.0, soft, "Done checks it");
        }
        let mut cy = ly + 26.0;
        if !chips.is_empty() {
            cy += 8.0;
            let mut cx = px + 16.0;
            for (ci, chip) in chips.iter().enumerate() {
                let lay = crate::mathtext::layout(chip, &self.scene.text);
                let (cw, em_chip) = match &lay {
                    Some(lay) => ((lay.width * 17.0 + 28.0).min(panel_w - 32.0), 17.0f32.min((panel_w - 60.0) / lay.width.max(0.1))),
                    None => (self.scene.text.width(Face::Regular, 16.0, chip) + 28.0, 16.0),
                };
                let r = Rect { x: cx, y: cy, w: cw, h: 44.0 };
                l.round(r, 12.0, 1.5, alpha(paper, 0.6), alpha(soft, 0.7));
                match &lay {
                    Some(lay) => crate::mathtext::draw(l, &mut self.scene.text, lay, em_chip, cx + 14.0, cy + 30.0, plain),
                    None => {
                        l.text(&mut self.scene.text, Face::Regular, 16.0, cx + 14.0, cy + 29.0, plain, chip);
                    }
                }
                let pad = ((40.0 / scale) - 44.0).max(0.0) / 2.0;
                let hit = self.camera.to_screen(r.grow(pad));
                pending.push((hit, Hit::ReadingChip(ci)));
                cx += cw + 10.0;
                if cx > px + panel_w - 60.0 {
                    break;
                }
            }
            cy += 52.0;
        }
        let fy = cy + if chips.is_empty() { 8.0 } else { 0.0 };
        let field = Rect { x: px + 16.0, y: fy, w: panel_w - 32.0 - done_w - cancel_w - 20.0, h: field_h };
        l.round(field, 10.0, 1.5, alpha(paper, 0.6), alpha(soft, 0.8));
        let fx = field.x + 14.0;
        let room = (field.w - 28.0).max(40.0);
        match crate::mathtext::layout(&text, &self.scene.text) {
            Some(lay) if !text.trim().is_empty() => {
                let em = (room / lay.width.max(0.1)).clamp(10.0, em_want);
                let baseline = field.y + field_h / 2.0 + (lay.ascent - lay.descent) / 2.0 * em;
                crate::mathtext::draw(l, &mut self.scene.text, &lay, em, fx, baseline, plain);
                if let Some(cx) = caret_in(&lay, caret) {
                    let bx = fx + cx * em;
                    l.fill(Rect { x: bx, y: baseline - em * 0.85, w: 2.0, h: em * 1.05 }, plum);
                }
            }
            _ => {
                let size = 20.0f32.min(em_want);
                let baseline = field.y + field_h / 2.0 + size * 0.35;
                l.text(&mut self.scene.text, Face::Regular, size, fx, baseline, plain, &text);
                let shown: String = text.chars().take(caret).collect();
                let cx = fx + self.scene.text.width(Face::Regular, size, &shown);
                l.fill(Rect { x: cx, y: baseline - size * 0.85, w: 2.0, h: size }, plum);
            }
        }
        let done = Rect { x: field.right() + 10.0, y: fy, w: done_w, h: field_h.max(44.0) };
        l.round(done, 12.0, 0.0, PLUM, PLUM);
        l.text_mid(&mut self.scene.text, Face::SemiBold, 18.0, done.x + done.w / 2.0, done.y + done.h / 2.0 + 6.0, PAPER, "Done");
        let pad = ((40.0 / scale) - done.h).max(0.0) / 2.0;
        let hit = self.camera.to_screen(done.grow(pad));
        pending.push((hit, Hit::ReadingDone));
        let cancel = Rect { x: done.right() + 4.0, y: fy, w: cancel_w, h: field_h.max(44.0) };
        l.text(&mut self.scene.text, Face::Regular, 17.0, cancel.x + 12.0, fy + field_h / 2.0 + 6.0, soft, "Cancel");
        let pad = ((40.0 / scale) - cancel.h).max(0.0) / 2.0;
        let hit = self.camera.to_screen(cancel.grow(pad));
        pending.push((hit, Hit::ReadingCancel));
        for (r, h) in pending {
            self.hit(r, h);
        }
    }
}

/// Where, in em from a layout's left edge, character `ci` sits.
fn caret_in(lay: &crate::mathtext::Layout, ci: usize) -> Option<f32> {
    let mut prev: Option<(f32, f32)> = None;
    let mut next: Option<f32> = None;
    for g in &lay.glyphs {
        let Some(src) = g.src else { continue };
        if src < ci {
            prev = Some((g.x, g.scale));
        } else if src >= ci {
            next = Some(g.x);
            break;
        }
    }
    match (prev, next) {
        (Some((px, ps)), Some(nx)) => Some(((px + ps * 0.5) + nx) / 2.0),
        (Some((px, ps)), None) => Some(px + ps * 0.5),
        (None, Some(nx)) => Some(nx),
        (None, None) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Point;

    fn pt(x: f32, y: f32) -> Point {
        Point { x, y, r: 2.0 }
    }

    fn said(text: &str, key: u64) -> Correction {
        Correction { key, anchor: [10.0, 20.0], text: text.into() }
    }

    #[test]
    fn the_key_ignores_where_the_line_stands_but_not_its_strokes() {
        let strokes: Vec<Vec<Point>> = vec![vec![pt(10.0, 20.0), pt(30.0, 24.0), pt(52.0, 20.0)], vec![pt(60.0, 21.0), pt(80.0, 25.0)]];
        let refs: Vec<&[Point]> = strokes.iter().map(Vec::as_slice).collect();
        let key = line_key(&refs);
        assert_ne!(key, 0);
        // The same ink anywhere else on the page keeps its key.
        let moved: Vec<Vec<Point>> = strokes.iter().map(|s| s.iter().map(|p| pt(p.x + 500.0, p.y + 900.0)).collect()).collect();
        let mrefs: Vec<&[Point]> = moved.iter().map(Vec::as_slice).collect();
        assert_eq!(line_key(&mrefs), key, "moving the line keeps the key");
        // One point moved, one point added, one stroke split: new ink.
        let mut nudged = strokes.clone();
        nudged[0][1].y += 1.5;
        let nrefs: Vec<&[Point]> = nudged.iter().map(Vec::as_slice).collect();
        assert_ne!(line_key(&nrefs), key, "moved points are different ink");
        let mut grown = strokes.clone();
        grown[1].push(pt(90.0, 22.0));
        let grefs: Vec<&[Point]> = grown.iter().map(Vec::as_slice).collect();
        assert_ne!(line_key(&grefs), key, "an added point is different ink");
        let mut swapped = strokes.clone();
        swapped.swap(0, 1);
        let srefs: Vec<&[Point]> = swapped.iter().map(Vec::as_slice).collect();
        assert_ne!(line_key(&srefs), key, "stroke order is part of the ink");
    }

    #[test]
    fn the_trailer_round_trips_and_stops_at_damage() {
        let both = vec![said("x=4", 11), said("2x=8", 22)];
        let bytes = trailer(&both);
        let back = parse_trailer(&bytes);
        assert_eq!(back.len(), 2);
        assert_eq!(back[0].text, "x=4");
        assert_eq!(back[1].text, "2x=8");
        // An unsound statement is never written.
        let mut with_junk = both.clone();
        with_junk.push(said("", 33));
        assert_eq!(parse_trailer(&trailer(&with_junk)).len(), 2);
        // Damage ends the walk; what parsed before it stands.
        let mut damaged = bytes.clone();
        damaged.extend_from_slice(&999u32.to_le_bytes());
        damaged.extend_from_slice(b"junk");
        assert_eq!(parse_trailer(&damaged).len(), 2, "a torn tail drops alone");
        let cut = &bytes[..bytes.len() - 3];
        assert_eq!(parse_trailer(cut).len(), 1, "a record cut short is dropped, not guessed");
        assert!(parse_trailer(&[]).is_empty());
    }
}
