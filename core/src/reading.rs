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
use crate::model::{Body, Item, Note, Point};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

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

use crate::app::{App, Field, Screen};
use crate::model::Undo;
use crate::reader::{Outcome, Read, TextFormat};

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
        let rows = note.rows(q);
        rows.groups
            .iter()
            .map(|g| {
                let ids: Vec<usize> = g.strokes.iter().map(|&k| rows.ids[k]).collect();
                (key_of_items(note, &ids), [g.left, g.top], Rect { x: g.left, y: g.top, w: g.right - g.left, h: g.bottom - g.top })
            })
            .collect()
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
        let keys: Vec<(u64, [f32; 2])> = self.question_keys(i, target.q).into_iter().map(|(k, a, _)| (k, a)).collect();
        if let Some(&Some(index)) = note.resolve_correction_indices(&keys).get(target.line) {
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
        let old_texts = self.notes[i].line_texts.get(&target.q).cloned().unwrap_or_default();
        let before = self.notes[i].corrections.clone();
        self.notes[i].set_correction(assigned, target.key, target.anchor, said);
        if self.notes[i].corrections == before {
            return;
        }
        self.notes[i].record(Undo::Corrections(before));
        self.touch(i);
        // The statement is judged on the spot, and the question is read
        // again too, so a reply still on its way cannot take it back.
        self.recheck(i, target.q, &old_texts, if assigned.is_some() && said.is_empty() { Some(target.line) } else { None });
        self.dirty = true;
    }

    /// Checks question `q` again on this thread, from the statements and
    /// the readings already trusted. `skip` is a line whose statement was
    /// just taken back: it waits for the reader again.
    fn recheck(&mut self, i: usize, q: usize, old_texts: &[String], skip: Option<usize>) {
        if !self.correctable(i, q) {
            return;
        }
        let note = &self.notes[i];
        let keys: Vec<(u64, [f32; 2])> = self.question_keys(i, q).into_iter().map(|(k, a, _)| (k, a)).collect();
        let resolved = note.resolve_corrections(&keys);
        let reads: Vec<Read> = resolved
            .iter()
            .enumerate()
            .map(|(l, said)| match said {
                Some(t) => Read::sure(t.clone()).with_min_prob(1.0),
                None => match old_texts.get(l).filter(|t| !t.trim().is_empty() && skip != Some(l)) {
                    Some(t) => Read::sure(t.clone()).with_min_prob(1.0),
                    None => Read::unsure(),
                },
            })
            .collect();
        let Outcome { states, texts, mut answers } = self.outcome_from(i, q, &reads);
        // Only typed statements carry fresh certainty. For other lines,
        // keep the answer that was checked with the reader's alternatives.
        let prior = self.live_answers.get(&(note.id, q)).filter(|(texts, _)| texts == old_texts);
        for (l, answer) in answers.iter_mut().enumerate() {
            if resolved[l].is_none() {
                *answer = prior
                    .filter(|_| skip != Some(l) && texts[l] == old_texts.get(l).map_or("", String::as_str))
                    .and_then(|(_, answers)| answers.get(l).cloned().flatten());
            }
        }
        if self.notes[i].lines(q).len() != states.len() {
            return;
        }
        let sig = crate::read::signature(&self.notes[i], q);
        let note = &mut self.notes[i];
        note.line_sigs.insert(q, sig);
        note.set_line_states(q, states);
        self.live_answers.insert((note.id, q), (texts.clone(), answers));
        note.line_texts.insert(q, texts);
        self.live_tip = None;
        self.ink_stale = true;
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

    /// A reply made from reads taken before a statement was given says the
    /// old reading again. When it disagrees with a statement on its lines,
    /// check it again here from the texts it did trust, with the statement
    /// at full certainty.
    pub(crate) fn corrected_outcome(&self, note_id: crate::model::Id, q: usize, outcome: Outcome) -> Outcome {
        let Some(i) = self.open_note() else { return outcome };
        if self.notes[i].id != note_id || self.notes[i].corrections.is_empty() || !self.correctable(i, q) {
            return outcome;
        }
        let keys: Vec<(u64, [f32; 2])> = self.question_keys(i, q).into_iter().map(|(k, a, _)| (k, a)).collect();
        let said: Vec<(usize, String)> =
            self.notes[i].resolve_corrections(&keys).into_iter().enumerate().filter_map(|(l, t)| t.map(|t| (l, t))).collect();
        if said.is_empty() || said.iter().all(|(l, text)| outcome.texts.get(*l).is_some_and(|t| t.trim() == text.trim())) {
            return outcome;
        }
        let reads: Vec<Read> = (0..keys.len())
            .map(|l| match said.iter().find(|(x, _)| *x == l) {
                Some((_, text)) => Read::sure(text.clone()).with_min_prob(1.0),
                None => match outcome.texts.get(l).filter(|t| !t.trim().is_empty()) {
                    Some(text) => Read::sure(text.clone()).with_min_prob(1.0),
                    None => Read::unsure(),
                },
            })
            .collect();
        let mut corrected = self.outcome_from(i, q, &reads);
        for (l, answer) in corrected.answers.iter_mut().enumerate() {
            if !said.iter().any(|(line, _)| *line == l) {
                *answer = outcome.texts.get(l)
                    .filter(|text| *text == &corrected.texts[l])
                    .and_then(|_| outcome.answers.get(l).cloned().flatten());
            }
        }
        corrected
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
