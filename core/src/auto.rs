//! Automatic questions: loose handwriting grouped into questions with no
//! box drawn around it.
//!
//! The grouping is derived from the ink each time it settles and is never
//! saved in the note, so the on-disk format does not change. A new question
//! starts at a clear blank vertical gap or in a different column; lines
//! between are steps of the same question. Splitting decisions use only
//! the lines involved, in reading order, so writing below or beside lines
//! already grouped never regroups or renumbers them: a later line can only
//! join, start a new question, or be left past the caps. When two pieces
//! might not belong together they are kept apart, because a question that
//! should have been two can make the second one's first line look wrong,
//! while two questions that should have been one merely stay grey.
//!
//! Automatic questions are invisible until the checker decides a line.
//! Nothing here reserves room, counts, or joins the boxed-question flow:
//! the states and texts a check produces live in derived, unsaved maps on
//! the note, keyed by [`AutoSpec::key`], and are dropped as soon as the
//! ink they were read from changes.

use crate::draw::Rect;
use crate::lines::{group, Group};
use crate::model::{page_at, Body, Item, Note, Point};

/// The largest number of automatic questions found on one page.
pub const MAX_QUESTIONS_PER_PAGE: usize = 48;
/// The most lines one automatic question may hold.
pub const MAX_LINES_PER_QUESTION: usize = 16;
/// The most lines considered on one page, topmost first.
pub const MAX_LINES_PER_PAGE: usize = 256;

/// How blank the vertical gap between two lines must be, in line
/// heights, for the lower line to start a new question instead of joining
/// the one above. Normal steps sit closer than this; a fresh question
/// usually follows a clear blank line.
const GAP_FACTOR: f32 = 1.6;
const COLUMN_TOL: f32 = 0.5;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn put(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(FNV_PRIME);
}

/// One handwritten row of loose ink: the note item indexes it is made of,
/// the row's bounds, and its ink fingerprint in the lines' sense.
#[derive(Clone, Debug, PartialEq)]
pub struct AutoLine {
    pub strokes: Vec<usize>,
    pub top: f32,
    pub bottom: f32,
    pub left: f32,
    pub right: f32,
    pub fingerprint: u64,
    /// The median height of the row's strokes, the scale gaps on this
    /// page are judged against.
    pub height: f32,
}

/// One automatic question: the lines the checker would read, on one page.
/// `key` is stable while the first line stands, so writing below keeps the
/// question's identity (and its cached reads); `stamp` covers every line,
/// so any change inside the question changes it and stale verdicts drop.
#[derive(Clone, Debug, PartialEq)]
pub struct AutoSpec {
    pub key: u64,
    pub page: usize,
    pub stamp: u64,
    pub lines: Vec<AutoLine>,
}

impl AutoSpec {
    /// The room the question's lines cover.
    pub fn bounds(&self) -> Rect {
        let mut b = self.lines[0].bounds();
        for line in &self.lines[1..] {
            b = b.union(&line.bounds());
        }
        b
    }
}

impl AutoLine {
    pub fn bounds(&self) -> Rect {
        Rect { x: self.left, y: self.top, w: self.right - self.left, h: self.bottom - self.top }
    }
}

/// The loose writing on `note` as automatic questions, topmost pages in
/// order. Empty for a demo, locked or trashed note: those are never
/// checked automatically. Ink on a printed page, ink inside or overlapping
/// a drawn box, and ink overlapping a graph or a link is not loose writing
/// and never joins a question here.
pub fn find(note: &Note) -> Vec<AutoSpec> {
    if note.demo || note.locked || note.trashed.is_some() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for page in 0..note.pages.len() {
        if note.pages[page].back.is_some() {
            continue;
        }
        let mut eligible: Vec<usize> = Vec::new();
        for (k, item) in note.items().iter().enumerate() {
            if !item.alive || !item.is_writing() || item.question.is_some() {
                continue;
            }
            if page_at(item.bounds.y + item.bounds.h / 2.0) != page {
                continue;
            }
            if note.alive().any(|q| note.questions[q].frame.overlaps(&item.bounds)) {
                continue;
            }
            if note.live_items().any(|other| matches!(other.body, Body::Graph(_) | Body::Link { .. }) && other.bounds.overlaps(&item.bounds)) {
                continue;
            }
            eligible.push(k);
        }
        if eligible.is_empty() {
            continue;
        }
        let strokes: Vec<&Item> = eligible.iter().map(|&k| &note.items()[k]).collect();
        let mut lines: Vec<AutoLine> = Vec::new();
        for g in group(&strokes) {
            let items: Vec<usize> = g.strokes.iter().map(|&i| eligible[i]).collect();
            let height = median_height(items.iter().map(|&k| note.items()[k].bounds.h).collect());
            // A row far taller than its own strokes hold is a sketch or a
            // doodle spanning the page, not a line of writing.
            if height <= 0.0 || g.bottom - g.top > 8.0 * height {
                continue;
            }
            lines.push(AutoLine { strokes: items, top: g.top, bottom: g.bottom, left: g.left, right: g.right, fingerprint: g.fingerprint, height });
        }
        lines.truncate(MAX_LINES_PER_PAGE);
        out.extend(split_page(note, page, lines));
    }
    out
}

fn median_height(mut heights: Vec<f32>) -> f32 {
    heights.retain(|h| *h > 0.0 && h.is_finite());
    if heights.is_empty() {
        return 0.0;
    }
    heights.sort_by(f32::total_cmp);
    heights[heights.len() / 2]
}

/// Splits one page's rows into questions. Rows arrive topmost first (the
/// line grouping's reading order). Each row joins the open question whose
/// column it continues and whose last row it follows closely, preferring
/// the closest one above; otherwise it opens a new question. Only rows
/// already placed can be joined, so a row written later never moves a row
/// placed earlier.
fn split_page(note: &Note, page: usize, lines: Vec<AutoLine>) -> Vec<AutoSpec> {
    let mut specs: Vec<AutoSpec> = Vec::new();
    // (spec index, column left, column right, last row's bottom, scale)
    let mut open: Vec<(usize, f32, f32, f32, f32)> = Vec::new();
    for line in lines {
        let scale = (line.bottom - line.top).max(1.0);
        let mut best: Option<usize> = None;
        let mut best_bottom = f32::NEG_INFINITY;
        for (slot, &(si, left, right, bottom, last_scale)) in open.iter().enumerate() {
            if specs[si].lines.len() >= MAX_LINES_PER_QUESTION {
                continue;
            }
            let tol = COLUMN_TOL * scale.max(last_scale);
            let column = line.left < right + tol && line.right > left - tol;
            let gap = line.top - bottom;
            if column && gap >= -COLUMN_TOL * scale && gap <= GAP_FACTOR * scale.max(last_scale) && bottom > best_bottom {
                best = Some(slot);
                best_bottom = bottom;
            }
        }
        match best {
            Some(slot) => {
                let (si, left, right, _, _) = open[slot];
                let spec = &mut specs[si];
                spec.lines.push(line.clone());
                spec.stamp = stamp_lines(note, page, spec.key, &spec.lines);
                open[slot] = (si, left.min(line.left), right.max(line.right), line.bottom, (line.bottom - line.top).max(1.0));
            }
            None => {
                if specs.len() >= MAX_QUESTIONS_PER_PAGE {
                    continue;
                }
                let key = question_key(page, &line);
                let stamp = stamp_lines(note, page, key, std::slice::from_ref(&line));
                specs.push(AutoSpec { key, page, stamp, lines: vec![line.clone()] });
                open.push((specs.len() - 1, line.left, line.right, line.bottom, (line.bottom - line.top).max(1.0)));
            }
        }
    }
    specs
}

fn question_key(page: usize, first: &AutoLine) -> u64 {
    let mut h = FNV_OFFSET;
    put(&mut h, page as u64 + 1);
    put(&mut h, first.fingerprint);
    put(&mut h, first.left.round() as i64 as u64);
    put(&mut h, first.top.round() as i64 as u64);
    h
}

fn stamp_lines(note: &Note, page: usize, key: u64, lines: &[AutoLine]) -> u64 {
    // The same mix [`stamp_of`] makes, so a spec derived here stays
    // valid while the writer's statements about its lines stand.
    let mut h = FNV_OFFSET;
    put(&mut h, page as u64 + 1);
    put(&mut h, key);
    let mut keys = Vec::new();
    for line in lines {
        put(&mut h, line.fingerprint);
        if !note.corrections.is_empty() {
            let strokes: Vec<&[crate::model::Point]> = line.strokes.iter().map(|&k| note.items()[k].points()).collect();
            keys.push((crate::reading::key_of_points(&strokes), [line.left, line.top]));
        }
    }
    if !keys.is_empty() {
        h ^= note.corrections_stamp(&keys);
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

/// The stamp `spec` would have against the ink now in `note`: every line
/// regrouped and fingerprinted as it stands today. Equal to
/// [`AutoSpec::stamp`] only while the question's ink is exactly what the
/// spec was derived from.
pub fn stamp_of(note: &Note, spec: &AutoSpec) -> u64 {
    let mut h = FNV_OFFSET;
    put(&mut h, spec.page as u64 + 1);
    put(&mut h, spec.key);
    let refs: Vec<&Item> = spec.strokes().iter().map(|&k| &note.items()[k]).collect();
    let mut keys = Vec::new();
    for g in group(&refs) {
        put(&mut h, g.fingerprint);
        if !note.corrections.is_empty() {
            let strokes: Vec<&[Point]> = g.strokes.iter().map(|&k| match &refs[k].body { Body::Ink { points, .. } => points.as_slice(), _ => &[] }).collect();
            keys.push((crate::reading::key_of_points(&strokes), [g.left, g.top]));
        }
    }
    if !keys.is_empty() {
        h ^= note.corrections_stamp(&keys);
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

/// Whether every stroke of `spec` is still loose writing on an unprinted
/// page of `note`, with the ink the spec was derived from. A box drawn
/// over the ink (box wins), an erasure, a move, or a replaced sheet makes
/// it false, and its verdicts must not show.
pub fn valid(note: &Note, spec: &AutoSpec) -> bool {
    if note.demo || note.locked || note.trashed.is_some() || note.pages.get(spec.page).is_none_or(|p| p.back.is_some()) {
        return false;
    }
    if spec.lines.iter().any(|line| line.strokes.iter().any(|&k| {
        note.items().get(k).is_none_or(|item| {
            !item.alive || !item.is_writing() || item.question.is_some() || page_at(item.bounds.y + item.bounds.h / 2.0) != spec.page
        })
    })) {
        return false;
    }
    stamp_of(note, spec) == spec.stamp
}

/// The spec for `key`, if the ink still derives it.
pub fn at<'a>(note: &Note, specs: &'a [AutoSpec], key: u64) -> Option<&'a AutoSpec> {
    specs.iter().find(|s| s.key == key && valid(note, s))
}

/// The line groups `spec` reads as, with stroke indexes local to the
/// spec's own stroke list (see [`AutoSpec::strokes`]).
impl AutoSpec {
    /// Every stroke of the question, in line order.
    pub fn strokes(&self) -> Vec<usize> {
        self.lines.iter().flat_map(|l| l.strokes.iter().copied()).collect()
    }

    /// The grouped rows a reader sees for this question.
    pub fn groups(&self) -> Vec<Group> {
        let mut at = 0;
        self.lines
            .iter()
            .map(|line| {
                let g = Group { strokes: (at..at + line.strokes.len()).collect(), left: line.left, right: line.right, top: line.top, bottom: line.bottom, fingerprint: line.fingerprint };
                at += line.strokes.len();
                g
            })
            .collect()
    }
}

/// The byte index where the mathematics after a written question number
/// starts, if `text` opens with one: one or two digits, a dot or a closing
/// bracket, then a blank ("1. 2x+6=14", "2) x=4"). A point with no blank
/// after it belongs to the number it follows, so "1.5x=3" has no prefix.
/// The caller still decides whether the rest is separable enough to use:
/// a number that cannot be told from the mathematics stays grey there.
pub fn number_prefix(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut at = 0;
    while at < bytes.len() && bytes[at].is_ascii_digit() && at < 2 {
        at += 1;
    }
    if at == 0 || at >= bytes.len() || !matches!(bytes[at], b'.' | b')') {
        return None;
    }
    at += 1;
    let blank = at;
    while at < bytes.len() && (bytes[at] == b' ' || bytes[at] == b'\t') {
        at += 1;
    }
    if at == blank || at >= bytes.len() {
        return None;
    }
    Some(at)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::hand;
    use crate::model::{Item, Nib, Question};
    use crate::theme::INK;

    fn write_line(n: &mut Note, text: &str, x: f32, baseline: f32, seed: u32) {
        for (_, strokes) in hand::write(text, x, baseline, 48.0, seed) {
            for s in strokes {
                let points = s.iter().map(|p| crate::model::Point { x: p.x, y: p.y, r: p.r }).collect();
                n.items_mut().push(Item::ink(points, Nib::Ball, INK));
            }
        }
    }

    fn two_steps() -> Note {
        let mut n = Note::blank(1, "t", INK);
        write_line(&mut n, "2x+6=14", 100.0, 200.0, 7);
        write_line(&mut n, "2x=8", 100.0, 310.0, 11);
        n
    }

    #[test]
    fn close_steps_stay_one_question() {
        let n = two_steps();
        let specs = find(&n);
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].lines.len(), 2);
    }

    #[test]
    fn a_blank_gap_starts_a_new_question() {
        let mut n = two_steps();
        write_line(&mut n, "x+5=9", 100.0, 560.0, 13);
        let specs = find(&n);
        assert_eq!(specs.len(), 2, "{specs:?}");
        assert_eq!(specs[1].lines.len(), 1);
    }

    #[test]
    fn writing_below_never_regroups_or_renumbers_above() {
        let mut n = two_steps();
        let before = find(&n);
        write_line(&mut n, "x=4", 100.0, 420.0, 17);
        let after = find(&n);
        assert_eq!(after.len(), 1);
        assert_eq!(after[0].key, before[0].key, "the question above keeps its identity");
        assert_eq!(after[0].lines[..2], before[0].lines[..], "the lines above are untouched");
        write_line(&mut n, "y+1=3", 100.0, 720.0, 19);
        let later = find(&n);
        assert_eq!(later.len(), 2);
        assert_eq!(later[0].key, before[0].key);
        assert_eq!(later[0].lines.len(), 3);
        assert_ne!(later[0].stamp, before[0].stamp);
    }

    #[test]
    fn two_columns_stay_separate() {
        let mut n = Note::blank(1, "t", INK);
        write_line(&mut n, "2x+6=14", 80.0, 200.0, 7);
        write_line(&mut n, "x+5=9", 620.0, 206.0, 11);
        write_line(&mut n, "2x=8", 80.0, 310.0, 13);
        write_line(&mut n, "x=4", 620.0, 316.0, 17);
        let specs = find(&n);
        assert_eq!(specs.len(), 2, "{specs:?}");
        for spec in &specs {
            assert_eq!(spec.lines.len(), 2);
        }
        assert!(specs[0].lines[0].left < specs[1].lines[0].left);
    }

    #[test]
    fn boxed_and_printed_ink_is_never_loose() {
        let mut n = two_steps();
        n.questions.push(Question { frame: rect(60.0, 120.0, 500.0, 90.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        // The first line sits inside the box's frame without being adopted.
        let specs = find(&n);
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].lines.len(), 1, "only the line clear of the box is loose: {specs:?}");

        let mut printed = two_steps();
        printed.pages[0].back = Some(7);
        assert!(find(&printed).is_empty(), "nothing reads on an imported page");
    }

    #[test]
    fn a_moved_line_invalidates_the_spec() {
        let mut n = two_steps();
        let spec = find(&n)[0].clone();
        assert!(valid(&n, &spec));
        // Moving the ink with the lasso: same strokes, new place.
        let keys: Vec<usize> = spec.lines[0].strokes.clone();
        for &k in &keys {
            let item = &mut n.items_mut()[k];
            if let Body::Ink { points, .. } = &mut item.body {
                for p in points {
                    p.x += 130.0;
                }
            }
            item.bounds.x += 130.0;
        }
        assert!(!valid(&n, &spec), "moved ink is a different question until re-derived");
        let moved = find(&n);
        assert_eq!(moved.len(), 1);
        assert!(valid(&n, &moved[0]));
    }

    #[test]
    fn number_prefixes_are_found_only_past_a_blank() {
        assert_eq!(number_prefix("1. 2x+6=14"), Some(3));
        assert_eq!(number_prefix("12) x=4"), Some(4));
        assert_eq!(number_prefix("2x=8"), None);
        assert_eq!(number_prefix("1.5x=3"), None, "a decimal point is the number's own");
        assert_eq!(number_prefix("123. x=4"), None, "three digits is not a question number here");
        assert_eq!(number_prefix("1."), None);
    }
}
