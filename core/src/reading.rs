//! Saying what a line says, when the reader got it wrong or stayed grey.
//!
//! A correction is the writer's own statement about one line of ink. It
//! goes through the same checker as a reading, at full certainty, and
//! never reaches the page, a PDF or anyone else. It belongs to the
//! strokes it corrects: the key is a hash of those strokes alone, taken
//! relative to the line's own corner, so moving the ink, making room,
//! copying a page or editing the lines around it keeps the correction
//! on its line, while adding, erasing or splitting one of its strokes
//! leaves the key behind and the reader reads the line afresh. Moving
//! ink rounds its points, which can change the hash, so the open note
//! also keeps the ink behind each key and knows a line by comparing the
//! two; a saved record carries the hash of the ink saved with it. A
//! position is kept beside the key only to tell apart two lines written
//! stroke for stroke alike: it never decides on its own.
//!
//! Corrections are saved after the note's main payload, one small
//! record at a time. Code that does not know them opens the note and
//! ignores the records; a damaged record is dropped on its own and the
//! note still opens. Verdicts are never saved, as before.

use crate::draw::Rect;
use crate::model::{Body, Item, Note, Point};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// The longest statement a correction may carry, in characters. A line
/// of working is never longer; this only bounds what a damaged record
/// or a stray edit can make the note carry.
pub const MAX_CORRECTION_CHARS: usize = 512;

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
    /// The strokes themselves, relative to the line's corner, as they
    /// were when the note was opened or the line first typed.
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

/// The top-left corner of these strokes.
fn corner(strokes: &[&[Point]]) -> (f32, f32) {
    strokes.iter().copied().flatten().fold((f32::MAX, f32::MAX), |(x, y), p| (x.min(p.x), y.min(p.y)))
}

/// The key of one line of ink: every stroke's points and widths,
/// relative to the line's top-left corner and in stroke order. One point
/// moved by more than a sixteenth of a point, a stroke added or gone, or
/// the strokes split into two lines, has another. The same ink moved has
/// the same key unless a point rounded the other way (see [`same_ink`]).
pub fn line_key(strokes: &[&[Point]]) -> u64 {
    let (ox, oy) = corner(strokes);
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

/// Whether two lines are the same strokes in two places: no point or
/// width differs by more than the sixteenth of a point a key counts in.
fn same_ink(a: &[&[Point]], b: &[&[Point]]) -> bool {
    let ((ax, ay), (bx, by)) = (corner(a), corner(b));
    let near = |p: &Point, q: &Point| {
        [(p.x - ax) - (q.x - bx), (p.y - ay) - (q.y - by), p.r - q.r].iter().all(|d| d.abs() <= 1.0 / 16.0)
    };
    a.len() == b.len() && a.iter().zip(b).all(|(s, t)| s.len() == t.len() && s.iter().zip(*t).all(|(p, q)| near(p, q)))
}

/// The ink behind each correction's key, kept while the note is open.
pub type KnownInk = HashMap<u64, Vec<Vec<Point>>>;

fn ink_points(item: &Item) -> &[Point] {
    match &item.body {
        Body::Ink { points, .. } => points,
        _ => &[],
    }
}

fn strokes_of<'a>(note: &'a Note, ids: &[usize]) -> Vec<&'a [Point]> {
    ids.iter().filter_map(|&k| note.items().get(k)).map(ink_points).filter(|p| !p.is_empty()).collect()
}

/// The key of the line made of these items, in the order given: the key a
/// correction already knows this ink by, else the ink's own.
pub fn key_of_items(note: &Note, ids: &[usize]) -> u64 {
    let strokes = strokes_of(note, ids);
    let key = line_key(&strokes);
    if note.known_ink.contains_key(&key) {
        return key;
    }
    let known = |ink: &Vec<Vec<Point>>| same_ink(&ink.iter().map(Vec::as_slice).collect::<Vec<_>>(), &strokes);
    let keys: Vec<u64> = note.known_ink.iter().filter(|(_, ink)| known(ink)).map(|(&k, _)| k).collect();
    match keys.iter().copied().min() {
        // Known by several, it is any of them only if they all say the same.
        Some(first) if keys.iter().all(|&k| says_the_same(note, first, k)) => first,
        _ => key,
    }
}

/// Whether going by one key would mix up nothing said under these two.
fn says_the_same(note: &Note, a: u64, b: u64) -> bool {
    let said = |key: u64| note.corrections.iter().filter(move |c| c.key == key).map(|c| &c.text);
    a == b || said(a).all(|x| said(b).all(|y| x == y))
}

/// The items of each handwritten line of question `q`, top to bottom.
fn line_items(note: &Note, q: usize) -> Vec<Vec<usize>> {
    let rows = note.rows(q);
    rows.groups.iter().map(|g| g.strokes.iter().map(|&k| rows.ids[k]).collect()).collect()
}

/// Every handwritten line of question `q`, as (key, anchor).
fn keyed_lines(note: &Note, q: usize) -> Vec<(u64, [f32; 2])> {
    let keys = line_items(note, q).into_iter().map(|ids| key_of_items(note, &ids));
    keys.zip(&note.rows(q).groups).map(|(key, g)| (key, [g.left, g.top])).collect()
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
        self.resolve_correction_indices(lines)
            .into_iter()
            .map(|index| index.map(|i| self.corrections[i].text.clone()))
            .collect()
    }

    /// What the writer says each line of question `q` says, in order.
    pub fn stated(&self, q: usize) -> Vec<Option<String>> {
        self.resolve_corrections(&keyed_lines(self, q))
    }

    fn resolve_correction_indices(&self, lines: &[(u64, [f32; 2])]) -> Vec<Option<usize>> {
        let mut out = vec![None; lines.len()];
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
        for &(_, ci, li) in &pairs {
            if ci >= tied.len() || tied[ci] || used_c[ci] || out[li].is_some() {
                continue;
            }
            used_c[ci] = true;
            out[li] = Some(ci);
        }
        out
    }

    /// Changes the assigned statement, or creates one for an unclaimed line.
    fn set_correction(&mut self, assigned: Option<usize>, key: u64, anchor: [f32; 2], text: &str) {
        match (assigned, text.is_empty()) {
            (Some(i), true) => { self.corrections.remove(i); }
            (None, true) => {}
            (index, false) => {
                let statement = Correction { key, anchor, text: text.to_owned() };
                if let Some(i) = index {
                    self.corrections[i] = statement;
                } else {
                    self.corrections.push(statement);
                }
            }
        }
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

/// The keys of every line of writing in this note's questions, freeform
/// pages included.
pub fn live_keys(note: &Note) -> HashSet<u64> {
    note.alive().flat_map(|q| keyed_lines(note, q)).map(|(key, _)| key).filter(|&key| key != 0).collect()
}

/// Remembers the ink behind every correction, so its lines are known
/// wherever they move. Called when a note is opened from its file and
/// when a line is typed over. Copies of one line may have been saved
/// under two keys; here they go by one again, unless each says its own.
pub(crate) fn know_ink(note: &mut Note) {
    if note.corrections.is_empty() {
        return;
    }
    for q in note.alive().collect::<Vec<_>>() {
        for ids in line_items(note, q) {
            let strokes = strokes_of(note, &ids);
            let (own, known) = (line_key(&strokes), key_of_items(note, &ids));
            let key = if says_the_same(note, own, known) { known } else { own };
            let ink = strokes.iter().map(|s| s.to_vec()).collect();
            note.corrections.iter_mut().filter(|c| c.key == own).for_each(|c| c.key = key);
            if note.corrections.iter().any(|c| c.key == key) {
                note.known_ink.entry(key).or_insert(ink);
            }
        }
    }
    let mut kept: Vec<Correction> = Vec::new();
    for c in std::mem::take(&mut note.corrections) {
        if !kept.contains(&c) {
            kept.push(c);
        }
    }
    note.corrections = kept;
}

/// The statements to save: those whose ink is still on this note, each
/// under the key its line has where it stands now, since that is the ink
/// the file holds. The live note keeps the rest for undo.
pub(crate) fn to_save(note: &Note) -> Vec<Correction> {
    if note.corrections.is_empty() {
        return Vec::new();
    }
    // Every line as (the correction it shows, its key here, its own key, anchor).
    let mut lines: Vec<(Option<usize>, u64, u64, [f32; 2])> = Vec::new();
    for q in note.alive() {
        let keyed = keyed_lines(note, q);
        let shows = note.resolve_correction_indices(&keyed);
        for ((ids, (key, anchor)), index) in line_items(note, q).iter().zip(keyed).zip(shows) {
            lines.push((index, key, line_key(&strokes_of(note, ids)), anchor));
        }
    }
    let mut out: Vec<Correction> = Vec::new();
    for (i, c) in note.corrections.iter().enumerate() {
        let mut own: Vec<u64> = lines.iter().filter(|l| l.0 == Some(i)).map(|l| l.2).collect();
        if own.is_empty() {
            // No line shows it, but its ink is here: a tie between two
            // lines written alike, or a line another statement took.
            let far = |a: [f32; 2]| (c.anchor[0] - a[0]).hypot(c.anchor[1] - a[1]);
            own.extend(lines.iter().filter(|l| l.1 == c.key).min_by(|a, b| far(a.3).total_cmp(&far(b.3))).map(|l| l.2));
        }
        for key in own {
            let saved = Correction { key, ..c.clone() };
            if !out.contains(&saved) {
                out.push(saved);
            }
        }
    }
    out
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

use crate::app::{App, Field, Screen};
use crate::model::Undo;
use crate::reader::{Outcome, Read, TextFormat};

/// A line as the writer typed it: nothing about it is in doubt.
fn typed(text: &str) -> Read {
    Read::sure(text).with_min_prob(1.0)
}

/// The line being corrected, as it stands now. The key says which ink;
/// the rest only say where to check it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ReadingTarget {
    pub key: u64,
    pub anchor: [f32; 2],
    pub q: usize,
    pub line: usize,
    pub bounds: Rect,
}

impl App {
    fn open_note(&self) -> Option<usize> {
        match self.screen {
            Screen::Note(i) => Some(i),
            _ => None,
        }
    }

    /// Whether question `q` holds handwritten lines of work that can be
    /// said another way: not a scripted demo line or a long-division grid.
    fn correctable(&self, i: usize, q: usize) -> bool {
        self.notes[i].questions.get(q).is_some_and(|x| x.alive && x.script.is_none() && x.division.is_none())
    }

    /// Every line of question `q`, as (key, anchor, bounds).
    fn question_keys(&self, i: usize, q: usize) -> Vec<(u64, [f32; 2], Rect)> {
        let note = &self.notes[i];
        let bounds = |g: &crate::lines::Group| Rect { x: g.left, y: g.top, w: g.right - g.left, h: g.bottom - g.top };
        keyed_lines(note, q).into_iter().zip(&note.rows(q).groups).map(|((key, anchor), g)| (key, anchor, bounds(g))).collect()
    }

    /// The line a live card is about, ready to be corrected.
    pub(crate) fn tip_target(&self, q: usize, line: usize) -> Option<ReadingTarget> {
        let i = self.open_note()?;
        if !self.correctable(i, q) {
            return None;
        }
        let (key, anchor, bounds) = self.question_keys(i, q).get(line).copied()?;
        (key != 0).then_some(ReadingTarget { key, anchor, q, line, bounds })
    }

    /// The target as the ink stands now, following its key if the lines
    /// around it moved it in the list. The line the writer pointed at wins
    /// while its strokes still match, so a stroke-identical twin never
    /// steals the target.
    fn resolve_target(&self, i: usize, target: &ReadingTarget) -> Option<ReadingTarget> {
        if !self.correctable(i, target.q) {
            return None;
        }
        let near = |a: [f32; 2], b: [f32; 2]| (a[0] - b[0]).hypot(a[1] - b[1]);
        let mut best: Option<(usize, [f32; 2], Rect, f32)> = None;
        for (l, (key, anchor, bounds)) in self.question_keys(i, target.q).into_iter().enumerate() {
            if key != target.key {
                continue;
            }
            if l == target.line {
                return Some(ReadingTarget { anchor, bounds, line: l, ..target.clone() });
            }
            let d = near(target.anchor, anchor);
            if best.is_none_or(|(.., bd)| d < bd) {
                best = Some((l, anchor, bounds, d));
            }
        }
        let (line, anchor, bounds, _) = best?;
        Some(ReadingTarget { anchor, bounds, line, ..target.clone() })
    }

    /// What is said about this line now: the writer's statement if there
    /// is one, else the reader's confident reading.
    fn line_said(&self, i: usize, target: &ReadingTarget) -> (String, Option<usize>) {
        let note = &self.notes[i];
        if let Some(&Some(index)) = note.resolve_correction_indices(&keyed_lines(note, target.q)).get(target.line) {
            return (note.corrections[index].text.clone(), Some(index));
        }
        let text = note.line_texts.get(&target.q).and_then(|t| t.get(target.line)).cloned().unwrap_or_default();
        (text, None)
    }

    /// Opens the typed line for one handwritten line, prefilled with what
    /// is said about it now. The live card goes away.
    pub(crate) fn open_reading(&mut self, target: ReadingTarget) {
        let Some(i) = self.open_note() else { return };
        let target = self.resolve_target(i, &target).unwrap_or(target);
        let (text, _) = self.line_said(i, &target);
        self.live_tip = None;
        self.reading_target = Some(target);
        self.type_into(Field::ReadingCorrection, text);
    }

    /// Finishes the typed line. Save keeps the statement; anything else
    /// changes nothing. An unchanged line, or a blank line with no
    /// statement to take back, is no edit at all.
    pub(crate) fn finish_reading(&mut self, keep: bool, text: &str) {
        let Some(target) = self.reading_target.take() else { return };
        if !keep {
            return;
        }
        let Some(i) = self.open_note() else { return };
        let Some(target) = self.resolve_target(i, &target) else { return };
        let (now, assigned) = self.line_said(i, &target);
        let said = text.trim();
        if said.is_empty() && assigned.is_none() || !said.is_empty() && said == now.trim() {
            return;
        }
        let before = self.notes[i].corrections.clone();
        self.notes[i].set_correction(assigned, target.key, target.anchor, said);
        if self.notes[i].corrections == before {
            return;
        }
        self.notes[i].record(Undo::Corrections(before));
        know_ink(&mut self.notes[i]);
        self.touch(i);
        // The statement is judged on the spot.
        self.recheck(i, target.q, if said.is_empty() { Some(target.line) } else { None });
        self.dirty = true;
    }

    /// Checks question `q` again on this thread, from the statements and
    /// what the reader last said, as sure of each line as it was then.
    /// `skip` is a line whose statement was just taken back. That line, and
    /// any other with nothing said about it, waits for the reader again.
    fn recheck(&mut self, i: usize, q: usize, skip: Option<usize>) {
        if !self.correctable(i, q) {
            return;
        }
        let note = &self.notes[i];
        let stamp = crate::read::stamp(note, q);
        let heard = self.heard.get(&(note.id, q)).filter(|h| h.stamp == stamp && note.line_texts.get(&q) == Some(&h.texts));
        let reads: Vec<Read> = note
            .stated(q)
            .iter()
            .enumerate()
            .map(|(l, said)| match said {
                Some(text) => typed(text),
                None => heard.filter(|_| skip != Some(l)).and_then(|h| h.reads.get(l)).cloned().unwrap_or_else(Read::unsure),
            })
            .collect();
        let Outcome { states, texts, answers, reads } = self.outcome_from(i, q, &reads);
        if self.notes[i].lines(q).len() != states.len() {
            return;
        }
        let sig = crate::read::signature(&self.notes[i], q);
        let note = &mut self.notes[i];
        note.line_sigs.insert(q, sig);
        note.set_line_states(q, states);
        if reads.iter().any(|read| read.text.is_none()) {
            self.read.invalidate_question(note.id, q);
            self.read.ink_changed(Some(note), self.now);
        }
        self.hear(i, q, texts, answers, reads);
        self.verdicts_changed(i, q);
    }

    fn outcome_from(&self, i: usize, q: usize, reads: &[Read]) -> Outcome {
        let note = &self.notes[i];
        let freeform = note.questions.get(q).is_some_and(|x| x.auto);
        let premise = if freeform { None } else { note.premise_text(q).map(str::to_owned) };
        let blocks = freeform.then(|| crate::lines::freeform_blocks(&note.rows(q).groups));
        crate::reader::outcome_with_options_and_blocks_cached(
            reads,
            TextFormat::Exact,
            &mut crate::check::CheckCache::new(),
            premise.as_deref(),
            freeform,
            blocks.as_deref(),
        )
    }

    /// The reader does not know what the writer typed, so its reply says the
    /// old reading again. Put each statement in its line's place and check
    /// the question again here. Every other line keeps the read it had.
    pub(crate) fn corrected_outcome(&self, note_id: crate::model::Id, q: usize, outcome: Outcome) -> Outcome {
        let Some(i) = self.open_note() else { return outcome };
        if self.notes[i].id != note_id || self.notes[i].corrections.is_empty() || !self.correctable(i, q) {
            return outcome;
        }
        let said = self.notes[i].stated(q);
        if said.iter().all(Option::is_none) || said.len() != outcome.reads.len() {
            return outcome;
        }
        let reads: Vec<Read> = said.iter().zip(&outcome.reads).map(|(said, read)| said.as_deref().map_or_else(|| read.clone(), typed)).collect();
        self.outcome_from(i, q, &reads)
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
    fn rounding_a_move_leaves_the_same_ink_and_a_nudge_does_not() {
        let line = [vec![pt(10.1, 20.3), pt(30.7, 24.9)], vec![pt(60.2, 21.6)]];
        let refs = |l: &[Vec<Point>]| -> bool {
            let (a, b): (Vec<&[Point]>, Vec<&[Point]>) = (line.iter().map(Vec::as_slice).collect(), l.iter().map(Vec::as_slice).collect());
            same_ink(&a, &b)
        };
        let moved = |dy: f32| line.clone().map(|s| s.iter().map(|p| pt(p.x, p.y + dy)).collect());
        assert!(refs(&moved(15_280.0)), "ten pages down");
        let mut nudged = moved(0.0);
        nudged[1][0].y += 0.1;
        assert!(!refs(&nudged), "a moved point is new ink");
        assert!(!refs(&line[..1]), "a missing stroke is new ink");
        let joined = vec![line.concat()];
        assert!(!refs(&joined), "joined strokes are new ink");
    }

    #[test]
    fn two_copies_said_differently_keep_what_each_says() {
        use crate::model::{Item, Question, STRIDE};
        // A line and its copy a page down, whose points rounded otherwise.
        // Both were typed over, then a page was put in front: the place the
        // first remembers is gone and the place the second remembers is
        // where the first now stands.
        let mut split = 0;
        for seed in 0..12u32 {
            let mut note = Note::blank(1, "copies", crate::theme::INK);
            for page in [1.0, 2.0] {
                let top = 100.0 + page * STRIDE;
                note.questions.push(Question { frame: Rect { x: 20.0, y: top - 80.0, w: 700.0, h: 500.0 }, alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
                for (_, strokes) in crate::hand::write("x=4", 40.37, 120.0 + seed as f32 * 7.123, 48.0, seed) {
                    for mut points in strokes.into_iter().filter(|p| !p.is_empty()) {
                        points.iter_mut().for_each(|p| p.y += page * STRIDE);
                        let mut item = Item::ink(points, crate::model::Nib::Ball, crate::theme::INK);
                        item.question = Some(page as usize - 1);
                        note.items_mut().push(item);
                    }
                }
            }
            let lines: Vec<_> = (0..2).map(|q| keyed_lines(&note, q)[0]).collect();
            if lines[0].0 == lines[1].0 {
                continue;
            }
            split += 1;
            for (text, (key, [x, y])) in ["x=4", "x=9"].into_iter().zip(lines) {
                note.corrections.push(Correction { key, anchor: [x, y - STRIDE], text: text.into() });
            }
            know_ink(&mut note);
            assert_eq!([note.stated(0), note.stated(1)], [[Some("x=4".into())], [Some("x=9".into())]], "seed {seed}");
            // Said the same, they open under one key.
            note.corrections[1].text = "x=4".into();
            note.known_ink.clear();
            know_ink(&mut note);
            assert_eq!(note.corrections[0].key, note.corrections[1].key, "seed {seed}");
        }
        assert!(split > 0, "some copy rounds the other way");
    }

    #[test]
    fn a_saved_key_still_finds_its_ink() {
        // Files already hold these hashes: another way of counting would
        // orphan every correction in them.
        let key = line_key(&[&[pt(10.0, 20.0), pt(30.0, 24.0), pt(52.0, 20.0)], &[pt(60.0, 21.0), pt(80.0, 25.0)]]);
        assert_eq!(key, 3_884_800_225_318_362_286);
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
