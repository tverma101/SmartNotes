//! Groups pen strokes into stable lines.
//!
//! Grouping is geometric only: it never looks at the camera, the screen or a
//! reader. A line's fingerprint covers its ink, so moving the view cannot
//! change identity and editing a stroke cannot reuse an old result.

use crate::draw::Rect;
use crate::model::Item;
use std::cmp::Ordering;
use std::collections::BinaryHeap;

/// Bumped when grouping or the fingerprint changes meaning.
const VERSION: u64 = 3;

/// Second-pass tolerances, in units of a pair of parts' typical stroke
/// height. The closest pair joins first, so a dot claimed by the line
/// below cannot then bridge the two lines together.
const ROW_GAP: f32 = 3.5;
const STACK_GY: f32 = 0.65;
const STACK_OX: f32 = 0.75;
const DIAG: f32 = 2.5;
const SCALE_FLOOR: f32 = 8.0;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// One grouped line, and the input strokes that make it.
#[derive(Clone, Debug, PartialEq)]
pub struct Group {
    pub top: f32,
    pub bottom: f32,
    pub left: f32,
    pub right: f32,
    /// Indices into the input slice, in input order.
    pub strokes: Vec<usize>,
    /// Changes when this line's ink changes.
    pub fingerprint: u64,
}

impl Group {
    pub fn width(&self) -> f32 {
        self.right - self.left
    }

    pub fn height(&self) -> f32 {
        self.bottom - self.top
    }
}

/// Groups strokes that belong together. The result is top to bottom, then left
/// to right, so adding a lower line cannot reorder the lines above it.
///
/// Two passes: strokes join directly by [`together`], then whole parts join
/// by a typical-stroke-height scale taken from the two parts alone, so an
/// added lower line cannot change how the lines above it were grouped.
/// A fraction part, a limit's subscript or a script set wide of its base
/// can fail the first pass yet sit well within the second.
pub fn group(strokes: &[&Item]) -> Vec<Group> {
    let n = strokes.len();
    if n == 0 {
        return Vec::new();
    }
    // Visit pairs top to bottom, so a stroke only meets strokes near its row:
    // `together` needs vertical overlap or a gap under half the taller
    // stroke, which bounds how far down the sorted list can still join it.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| strokes[a].bounds.y.total_cmp(&strokes[b].bounds.y));
    let mut tallest_from = vec![0.0f32; n + 1];
    for pos in (0..n).rev() {
        tallest_from[pos] = tallest_from[pos + 1].max(strokes[order[pos]].bounds.h);
    }
    let mut parent: Vec<usize> = (0..n).collect();
    for (pi, &i) in order.iter().enumerate() {
        let a = strokes[i].bounds;
        for &j in &order[pi + 1..] {
            let b = strokes[j].bounds;
            if b.y - a.bottom() > 0.5 * a.h.max(tallest_from[pi + 1]).max(8.0) {
                break;
            }
            if together(a, b) {
                join(&mut parent, i, j);
            }
        }
    }
    let mut by_root: Vec<(usize, usize)> = (0..n).map(|i| (find(&mut parent, i), i)).collect();
    by_root.sort();
    let mut parts: Vec<Part> = Vec::new();
    let mut at = 0;
    while at < n {
        let mut end = at + 1;
        while end < n && by_root[end].0 == by_root[at].0 {
            end += 1;
        }
        let members: Vec<usize> = by_root[at..end].iter().map(|&(_, i)| i).collect();
        parts.push(Part::new(strokes, members));
        at = end;
    }
    settle(strokes, &mut parts);
    let mut out: Vec<Group> = Vec::new();
    for part in parts {
        let fingerprint = fingerprint(strokes, &part.members);
        out.push(Group { top: part.top, bottom: part.bottom, left: part.left, right: part.right, strokes: part.members, fingerprint });
    }
    out.sort_by(|a, b| a.top.total_cmp(&b.top).then(a.left.total_cmp(&b.left)));
    out
}

/// One part from the first pass, ready to settle with its neighbours.
struct Part {
    members: Vec<usize>,
    top: f32,
    bottom: f32,
    left: f32,
    right: f32,
    tallest: f32,
    median: f32,
}

impl Part {
    fn new(strokes: &[&Item], mut members: Vec<usize>) -> Part {
        members.sort_unstable();
        let mut b = strokes[members[0]].bounds;
        let mut tallest = 0.0f32;
        for &i in &members {
            b = b.union(&strokes[i].bounds);
            tallest = tallest.max(strokes[i].bounds.h);
        }
        let median = median_height(strokes, &members);
        Part { members, top: b.y, bottom: b.bottom(), left: b.x, right: b.right(), tallest, median }
    }

    fn bounds(&self) -> Rect {
        Rect { x: self.left, y: self.top, w: self.right - self.left, h: self.bottom - self.top }
    }

    fn join(&mut self, strokes: &[&Item], other: Part) {
        let mut members = std::mem::take(&mut self.members);
        members.extend(other.members);
        *self = Part::new(strokes, members);
    }

    /// The typical stroke height of both parts together.
    fn scale_with(&self, other: &Part) -> f32 {
        let n = (self.members.len() + other.members.len()) as f32;
        ((self.median * self.members.len() as f32 + other.median * other.members.len() as f32) / n).max(SCALE_FLOOR)
    }
}

fn median_height(strokes: &[&Item], members: &[usize]) -> f32 {
    let mut hs: Vec<f32> = members.iter().map(|&i| strokes[i].bounds.h).collect();
    hs.sort_by(|a, b| a.total_cmp(b));
    let n = hs.len();
    if n % 2 == 1 { hs[n / 2] } else { 0.5 * (hs[n / 2 - 1] + hs[n / 2]) }
}

/// One candidate merge between two active parts in [`settle`], ordered by
/// lowest cost first, then `(top_a, left_a, top_b, left_b)` matching the
/// top-to-bottom scan order.
#[derive(Clone, Copy)]
struct PairCand {
    cost: f32,
    key: (u32, u32, u32, u32),
    a: usize,
    b: usize,
}

impl PairCand {
    fn ord_key(&self) -> (u32, (u32, u32, u32, u32), usize, usize) {
        (f32_ord_key(self.cost), self.key, self.a, self.b)
    }
}

impl PartialEq for PairCand {
    fn eq(&self, other: &Self) -> bool {
        self.ord_key() == other.ord_key()
    }
}

impl Eq for PairCand {}

impl PartialOrd for PairCand {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PairCand {
    fn cmp(&self, other: &Self) -> Ordering {
        // Reverse order for BinaryHeap so the smallest (cost, key) pops first.
        other.ord_key().cmp(&self.ord_key())
    }
}

fn f32_ord_key(v: f32) -> u32 {
    let bits = v.to_bits();
    if bits & 0x8000_0000 != 0 {
        !bits
    } else {
        bits ^ 0x8000_0000
    }
}

fn pair_cost(strokes: &[&Item], pa: &Part, pb: &Part) -> Option<f32> {
    let s = pa.scale_with(pb);
    // Monotonic bounding-box pre-filter: every stroke pair has at least the
    // parts' bounding-box gap, so if the part bboxes cannot qualify, no
    // stroke pair inside them can either.
    beside(pa.bounds(), pb.bounds(), s)?;
    let mut cost: Option<f32> = None;
    for &a in &pa.members {
        for &b in &pb.members {
            if let Some(c) = beside(strokes[a].bounds, strokes[b].bounds, s) {
                if cost.is_none_or(|p| c < p) {
                    cost = Some(c);
                    if c == 0.0 {
                        return Some(0.0);
                    }
                }
            }
        }
    }
    cost
}

fn make_cand(strokes: &[&Item], parts: &[Option<Part>], i: usize, j: usize) -> Option<PairCand> {
    let pa = parts[i].as_ref()?;
    let pb = parts[j].as_ref()?;
    let cost = pair_cost(strokes, pa, pb)?;
    let (first, second) = match pa.top.total_cmp(&pb.top).then(pa.left.total_cmp(&pb.left)) {
        Ordering::Greater => (j, i),
        _ => (i, j),
    };
    let pf = parts[first].as_ref()?;
    let ps = parts[second].as_ref()?;
    Some(PairCand {
        cost,
        key: (f32_ord_key(pf.top), f32_ord_key(pf.left), f32_ord_key(ps.top), f32_ord_key(ps.left)),
        a: first,
        b: second,
    })
}

/// Joins parts that sit close at their shared scale, closest pair first.
/// Maintains a min-heap of qualifying pairs and only recomputes pairs
/// touching a newly merged part, avoiding O(N^3) rescans while preserving
/// exact closest-pair merge order.
fn settle(strokes: &[&Item], parts: &mut Vec<Part>) {
    if parts.len() < 2 {
        return;
    }
    parts.sort_by(|a, b| a.top.total_cmp(&b.top).then(a.left.total_cmp(&b.left)));
    let mut slots: Vec<Option<Part>> = parts.drain(..).map(Some).collect();
    let mut live: Vec<usize> = (0..slots.len()).collect();
    let mut heap: BinaryHeap<PairCand> = BinaryHeap::new();
    for pos_i in 0..live.len() {
        let i = live[pos_i];
        let pi = slots[i].as_ref().unwrap();
        for &j in &live[pos_i + 1..] {
            let pj = slots[j].as_ref().unwrap();
            let bound = pi.tallest.max(pj.tallest).max(SCALE_FLOOR);
            if pj.top - pi.bottom > STACK_GY * bound {
                continue;
            }
            if let Some(cand) = make_cand(strokes, &slots, i, j) {
                heap.push(cand);
            }
        }
    }
    while let Some(cand) = heap.pop() {
        if slots[cand.a].is_none() || slots[cand.b].is_none() {
            continue;
        }
        let mut merged = slots[cand.a].take().unwrap();
        let other = slots[cand.b].take().unwrap();
        merged.join(strokes, other);
        let new_id = slots.len();
        slots.push(Some(merged));
        live.retain(|&id| id != cand.a && id != cand.b);
        for &k in &live {
            if let Some(next) = make_cand(strokes, &slots, new_id, k) {
                heap.push(next);
            }
        }
        live.push(new_id);
    }
    for id in live {
        if let Some(part) = slots[id].take() {
            parts.push(part);
        }
    }
}

/// Whether two strokes of different parts sit close at scale `s`, and how
/// close, in units of `s`. The vertical tolerances stay under one typical
/// stroke height, so normally spaced lines, whose ink gap is taller than
/// that, cannot join this way.
fn beside(a: Rect, b: Rect, s: f32) -> Option<f32> {
    let ox = a.right().min(b.right()) - a.x.max(b.x);
    let oy = a.bottom().min(b.bottom()) - a.y.max(b.y);
    let gx = (a.x.max(b.x) - a.right().min(b.right())).max(0.0);
    let gy = (a.y.max(b.y) - a.bottom().min(b.bottom())).max(0.0);
    if oy >= 0.0 && gx <= ROW_GAP * s {
        return Some(gx / s);
    }
    if gy <= STACK_GY * s && ox >= -STACK_OX * s {
        return Some(gy / s);
    }
    let d = gx.hypot(gy);
    if gy <= STACK_GY * s && d <= DIAG * s {
        return Some(d / s);
    }
    None
}

/// Whether two strokes are part of the same line. A line is a run of strokes
/// that overlap vertically and sit close horizontally; a script or a fraction
/// may instead stack just above or below the stroke it belongs to.
fn together(a: Rect, b: Rect) -> bool {
    // A flat bar keeps the height of the taller stroke, so it can still join
    // the letters on its row. Otherwise thin strokes must not collapse the
    // proximity threshold. Require positive width so a zero-size tap dot
    // (`w == 0, h == 0`) is never misclassified as a flat fraction bar.
    let flat = (a.w > 0.0 && a.w >= 3.0 * a.h) || (b.w > 0.0 && b.w >= 3.0 * b.h);
    let h = if flat { a.h.max(b.h).max(8.0) } else { a.h.min(b.h).max(8.0) };
    let ox = a.right().min(b.right()) - a.x.max(b.x);
    let oy = a.bottom().min(b.bottom()) - a.y.max(b.y);
    let gx = (a.x.max(b.x) - a.right().min(b.right())).max(0.0);
    let gy = (a.y.max(b.y) - a.bottom().min(b.bottom())).max(0.0);
    // Same row: any vertical overlap, and no wide column gap.
    if oy >= 0.0 && gx <= 1.5 * h {
        return true;
    }
    // A dot or prime stacked on a taller stem it overlaps in x: an i/j dot
    // floats above its stem by a sizable fraction of the stem height, far
    // more than the stacked tolerance below (which scales with the smaller
    // stroke and so would orphan the dot). The dot must sit over the stem,
    // not somewhere else on the row above or below.
    let (small, big) = if a.h <= b.h { (a, b) } else { (b, a) };
    if small.h <= 0.3 * big.h && small.w <= 0.5 * big.w && ox >= 0.5 * small.w && gy <= 0.45 * big.h {
        return true;
    }
    // Stacked script or fraction: close above/below and not a separate column.
    if ox >= -0.75 * h && gy <= 0.4 * h {
        return true;
    }
    // A flat fraction bar spans the terms above and below it.
    flat && ox >= 0.0 && gy <= 0.5 * a.h.max(b.h)
}

fn find(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

fn join(parent: &mut [usize], a: usize, b: usize) {
    let (a, b) = (find(parent, a), find(parent, b));
    if a != b {
        parent[b] = a;
    }
}

fn fingerprint(strokes: &[&Item], members: &[usize]) -> u64 {
    let mut h = FNV_OFFSET;
    put(&mut h, VERSION);
    put(&mut h, members.len() as u64);
    for &i in members {
        let points = strokes[i].points();
        put(&mut h, points.len() as u64);
        for p in points {
            // Quantize to 1/16 page unit: far below a pixel, but stable.
            put(&mut h, (p.x * 16.0).round() as i64 as u64);
            put(&mut h, (p.y * 16.0).round() as i64 as u64);
            put(&mut h, (p.r * 16.0).round() as i64 as u64);
        }
    }
    h
}

fn put(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(FNV_PRIME);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::model::{Body, Nib, Point};
    use crate::theme::INK;

    fn stroke(x: f32, y: f32, w: f32, h: f32) -> Item {
        let points = vec![Point { x, y, r: 1.0 }, Point { x: x + w, y: y + h, r: 1.0 }];
        let mut item = Item::new(Body::Ink { points, nib: Nib::Ball, color: INK }, rect(x, y, w, h));
        item.bounds = rect(x, y, w, h);
        item
    }

    fn grouped(items: &[Item]) -> Vec<Group> {
        let refs: Vec<&Item> = items.iter().collect();
        group(&refs)
    }

    #[test]
    fn a_fraction_and_script_stay_with_the_line() {
        let items = [
            stroke(20.0, 20.0, 30.0, 18.0),  // numerator
            stroke(15.0, 42.0, 40.0, 4.0),   // bar
            stroke(20.0, 50.0, 30.0, 18.0),  // denominator
            stroke(70.0, 34.0, 30.0, 24.0),  // base
            stroke(102.0, 20.0, 14.0, 14.0), // superscript
            stroke(20.0, 100.0, 80.0, 24.0), // next row
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 2, "{groups:?}");
        assert_eq!(groups[0].strokes, [0, 1, 2, 3, 4]);
        assert_eq!(groups[1].strokes, [5]);
    }

    #[test]
    fn a_floating_dot_stays_with_its_stem() {
        // The dot floats about two fifths of the stem height above it, as a
        // hand-dotted i does; the line still groups as one.
        let items = [
            stroke(20.0, 40.0, 12.0, 26.0), // stem
            stroke(24.0, 28.0, 4.0, 2.0),   // dot, gap 10 under 0.45 * 26
            stroke(44.0, 40.0, 12.0, 26.0), // next letter
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 1, "{groups:?}");
        assert_eq!(groups[0].strokes.len(), 3);
    }

    #[test]
    fn a_distant_dot_does_not_join_the_line_above() {
        // A dot far above its stem belongs to no stem here; and a dot over
        // the lower line must not pull the two lines together.
        let items = [
            stroke(20.0, 20.0, 12.0, 26.0), // upper stem, bottom 46
            stroke(44.0, 20.0, 12.0, 26.0),
            stroke(24.0, 60.0, 4.0, 2.0), // dot of the lower line, gap 14 over 0.45 * 26 to the upper stem
            stroke(20.0, 68.0, 12.0, 26.0), // lower stem
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 2, "{groups:?}");
        assert!(groups.iter().any(|g| g.strokes.contains(&2)), "lower dot keeps its line");
    }

    #[test]
    fn side_by_side_work_splits_into_columns() {
        let items = [
            stroke(20.0, 40.0, 80.0, 24.0),
            stroke(200.0, 40.0, 80.0, 24.0),
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0].left, 20.0);
        assert_eq!(groups[1].left, 200.0);
    }

    #[test]
    fn an_appended_lower_line_keeps_the_identity_above() {
        let mut items = vec![
            stroke(20.0, 40.0, 80.0, 24.0),
            stroke(120.0, 40.0, 40.0, 24.0),
        ];
        let before = grouped(&items);
        items.push(stroke(20.0, 100.0, 80.0, 24.0));
        let after = grouped(&items);
        assert_eq!(after.len(), 2);
        assert_eq!(after[0].strokes, before[0].strokes);
        assert_eq!(after[0].fingerprint, before[0].fingerprint);
    }

    #[test]
    fn a_numerator_high_above_its_bar_stays_with_the_line() {
        // The numerator clears the bar by more than the first pass allows a
        // flat bar to reach, so only the second pass can claim it.
        let items = [
            stroke(0.0, 54.0, 20.0, 30.0),   // base left
            stroke(30.0, 8.0, 36.0, 26.0),   // numerator, gap 14 over the bar
            stroke(26.0, 48.0, 44.0, 4.0),   // bar
            stroke(30.0, 60.0, 36.0, 26.0),  // denominator
            stroke(78.0, 54.0, 20.0, 30.0),  // base right
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 1, "{groups:?}");
        assert_eq!(groups[0].strokes.len(), 5);
    }

    #[test]
    fn a_high_superscript_stays_with_its_base() {
        let items = [
            stroke(20.0, 40.0, 24.0, 28.0), // base
            stroke(60.0, 42.0, 24.0, 26.0), // next symbol
            stroke(48.0, 10.0, 16.0, 18.0), // superscript, gap 12 over the base
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 1, "{groups:?}");
        assert_eq!(groups[0].strokes.len(), 3);
    }

    #[test]
    fn a_superscript_at_the_end_stays_with_the_line() {
        // Set wide and high of the last symbol: no first-pass rule reaches
        // it, and it overlaps neither neighbour in x nor in y.
        let items = [
            stroke(20.0, 40.0, 24.0, 28.0),  // base
            stroke(60.0, 42.0, 24.0, 26.0),  // next symbol
            stroke(104.0, 10.0, 16.0, 18.0), // superscript at the end
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 1, "{groups:?}");
        assert_eq!(groups[0].strokes.len(), 3);
    }

    #[test]
    fn a_subscript_under_a_limit_stays_with_the_line() {
        let items = [
            stroke(20.0, 30.0, 14.0, 26.0), // l
            stroke(38.0, 30.0, 14.0, 26.0), // i, m strokes share the row
            stroke(70.0, 34.0, 40.0, 22.0), // what follows
            stroke(30.0, 64.0, 30.0, 14.0), // subscript under the limit word
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 1, "{groups:?}");
        assert_eq!(groups[0].strokes.len(), 4);
    }

    #[test]
    fn wide_gaps_around_an_equals_sign_stay_one_line() {
        let items = [
            stroke(10.0, 30.0, 16.0, 28.0),  // left part
            stroke(30.0, 32.0, 16.0, 26.0),
            stroke(92.0, 40.0, 26.0, 3.0),   // equals bars, wide of both sides
            stroke(92.0, 50.0, 26.0, 3.0),
            stroke(130.0, 30.0, 16.0, 28.0), // right part
            stroke(150.0, 32.0, 16.0, 26.0),
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 1, "{groups:?}");
        assert_eq!(groups[0].strokes.len(), 6);
    }

    #[test]
    fn two_lines_at_normal_spacing_stay_two_lines() {
        // The ink gap under the first line, 34, is taller than either line's
        // typical stroke, so the second pass must not join them.
        let items = [
            stroke(20.0, 30.0, 30.0, 28.0),
            stroke(56.0, 32.0, 26.0, 26.0),
            stroke(20.0, 92.0, 30.0, 28.0),
            stroke(56.0, 94.0, 26.0, 26.0),
        ];
        let groups = grouped(&items);
        assert_eq!(groups.len(), 2, "{groups:?}");
        assert_eq!(groups[0].strokes, [0, 1]);
        assert_eq!(groups[1].strokes, [2, 3]);
    }

    #[test]
    fn adding_a_lower_line_keeps_a_fraction_line_whole_and_unchanged() {
        let mut items = vec![
            stroke(0.0, 54.0, 20.0, 30.0),
            stroke(30.0, 8.0, 36.0, 26.0),
            stroke(26.0, 48.0, 44.0, 4.0),
            stroke(30.0, 60.0, 36.0, 26.0),
            stroke(78.0, 54.0, 20.0, 30.0),
        ];
        let before = grouped(&items);
        assert_eq!(before.len(), 1, "{before:?}");
        items.push(stroke(20.0, 120.0, 40.0, 26.0));
        items.push(stroke(70.0, 122.0, 34.0, 24.0));
        let after = grouped(&items);
        assert_eq!(after.len(), 2, "{after:?}");
        assert_eq!(after[0].strokes, before[0].strokes);
        assert_eq!(after[0].fingerprint, before[0].fingerprint);
    }

    #[test]
    fn fingerprints_follow_ink_not_repeated_views() {
        let items = [stroke(20.0, 40.0, 80.0, 24.0)];
        let a = grouped(&items)[0].fingerprint;
        let b = grouped(&items)[0].fingerprint;
        assert_eq!(a, b);
        let moved = [stroke(24.0, 40.0, 80.0, 24.0)];
        assert_ne!(grouped(&moved)[0].fingerprint, a);
    }

    #[test]
    fn a_single_point_tap_dot_is_not_treated_as_a_flat_fraction_bar() {
        // Two well-separated lines (h=40) with a zero-width/zero-height tap dot
        // centered 19px from each line (past the 0.45*40=18px dot-on-stem reach,
        // yet inside the 0.5*40=20px flat-fraction-bar reach). With `flat`
        // requiring `w > 0.0`, the tap dot cannot bridge the two lines.
        let top_line = stroke(20.0, 10.0, 40.0, 40.0); // bottom = 50
        let tap_dot = stroke(36.0, 69.0, 0.0, 0.0);    // 19px below top, 19px above bottom
        let bot_line = stroke(20.0, 88.0, 40.0, 40.0); // top = 88
        assert!(!together(top_line.bounds, tap_dot.bounds), "tap dot is not a flat bar");
        assert!(!together(tap_dot.bounds, bot_line.bounds), "tap dot is not a flat bar");
        let groups = grouped(&[top_line, tap_dot, bot_line]);
        let line_of = |idx: usize| groups.iter().position(|g| g.strokes.contains(&idx)).unwrap();
        assert_ne!(
            line_of(0),
            line_of(2),
            "a zero-extent tap dot must not fuse two separate lines: {groups:?}"
        );
    }

    #[test]
    fn settle_groups_many_rows_cleanly() {
        let mut items = Vec::new();
        for row in 0..8 {
            let y = 20.0 + row as f32 * 90.0;
            for col in 0..10 {
                let x = 20.0 + col as f32 * 30.0;
                items.push(stroke(x, y, 22.0, 26.0));
            }
        }
        let groups = grouped(&items);
        assert_eq!(groups.len(), 8, "each row stays its own group");
        for (row, g) in groups.iter().enumerate() {
            assert_eq!(g.strokes.len(), 10, "row {row} has all 10 strokes");
        }
    }
}
