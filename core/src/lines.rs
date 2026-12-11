//! Groups pen strokes into stable lines.
//!
//! Grouping is geometric only: it never looks at the camera, the screen or a
//! reader. A line's fingerprint covers its ink, so moving the view cannot
//! change identity and editing a stroke cannot reuse an old result.

use crate::draw::Rect;
use crate::model::Item;

/// Bumped when grouping or the fingerprint changes meaning.
const VERSION: u64 = 2;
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
    let mut out: Vec<Group> = Vec::new();
    let mut at = 0;
    while at < n {
        let mut end = at + 1;
        while end < n && by_root[end].0 == by_root[at].0 {
            end += 1;
        }
        let members: Vec<usize> = by_root[at..end].iter().map(|&(_, i)| i).collect();
        let mut b = strokes[members[0]].bounds;
        for &i in &members[1..] {
            b = b.union(&strokes[i].bounds);
        }
        let fingerprint = fingerprint(strokes, &members);
        out.push(Group { top: b.y, bottom: b.bottom(), left: b.x, right: b.right(), strokes: members, fingerprint });
        at = end;
    }
    out.sort_by(|a, b| a.top.total_cmp(&b.top).then(a.left.total_cmp(&b.left)));
    out
}

/// Whether two strokes are part of the same line. A line is a run of strokes
/// that overlap vertically and sit close horizontally; a script or a fraction
/// may instead stack just above or below the stroke it belongs to.
fn together(a: Rect, b: Rect) -> bool {
    // A flat bar keeps the height of the taller stroke, so it can still join
    // the letters on its row. Otherwise thin strokes must not collapse the
    // proximity threshold.
    let flat = a.w >= 3.0 * a.h || b.w >= 3.0 * b.h;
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
    fn fingerprints_follow_ink_not_repeated_views() {
        let items = [stroke(20.0, 40.0, 80.0, 24.0)];
        let a = grouped(&items)[0].fingerprint;
        let b = grouped(&items)[0].fingerprint;
        assert_eq!(a, b);
        let moved = [stroke(24.0, 40.0, 80.0, 24.0)];
        assert_ne!(grouped(&moved)[0].fingerprint, a);
    }
}
