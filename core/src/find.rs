//! Finds the questions printed on a worksheet page, so each one gets a box.
//! It only looks at where the print is, never at what it says.
use crate::draw::{rect, Rect};
use crate::model::{PAGE_H, PAGE_W};
use crate::store::Bitmap;

/// Page units in a grid cell: a pixel of a 1504 px page.
const CELL: f32 = PAGE_W / 1504.0;
/// Room left around print.
const EDGE: f32 = 14.0;

#[derive(Clone, Copy, Debug)]
struct Blob {
    x0: f32,
    y0: f32,
    x1: f32,
    y1: f32,
}

impl Blob {
    fn h(&self) -> f32 {
        self.y1 - self.y0
    }
    fn join(&mut self, o: &Blob) {
        (self.x0, self.y0, self.x1, self.y1) = (self.x0.min(o.x0), self.y0.min(o.y0), self.x1.max(o.x1), self.y1.max(o.y1));
    }
}

/// Print sitting on one line, with no wide gap in it.
#[derive(Clone, Copy, Debug)]
struct Run {
    b: Blob,
    /// How wide its first word is, and how many words it has.
    lead: f32,
    words: usize,
}

/// One pixel's luminance, with transparency read as paper showing through.
fn luminance(page: &Bitmap, i: usize) -> u32 {
    let p = &page.rgba[i * 4..i * 4 + 4];
    let (l, a) = ((p[0] as u32 * 3 + p[1] as u32 * 6 + p[2] as u32) / 10, p[3] as u32);
    l * a / 255 + 255 - a
}

/// The 90th percentile of a sampled luminance histogram: the level nine
/// samples in ten sit at or below.
fn percentile(seen: &[u32; 256]) -> u32 {
    let (total, mut sum) = (seen.iter().sum::<u32>(), 0);
    if total == 0 {
        return 255;
    }
    for (l, n) in seen.iter().enumerate() {
        sum += n;
        if sum * 10 >= total * 9 {
            return l as u32;
        }
    }
    255
}

/// The paper's own luminance: the level nine pixels in ten sit at or below.
fn paper_level(page: &Bitmap) -> u32 {
    let (w, h) = (page.w as usize, page.h as usize);
    let mut seen = [0u32; 256];
    (0..w * h).step_by(7).for_each(|i| seen[luminance(page, i) as usize] += 1);
    percentile(&seen)
}

/// Where the page is darker than `limit`, one cell at a time.
fn grid(page: &Bitmap, limit: u32) -> (Vec<bool>, usize, usize) {
    let (gw, gh) = ((PAGE_W / CELL).round() as usize, (PAGE_H / CELL).round() as usize);
    let (w, h) = (page.w as usize, page.h as usize);
    let mut out = vec![false; gw * gh];
    for y in 0..h {
        let gy = y * gh / h;
        for x in 0..w {
            if luminance(page, y * w + x) < limit {
                out[gy * gw + x * gw / w] = true;
            }
        }
    }
    (out, gw, gh)
}

/// Where the print is, one cell at a time. Photos are greyer than white, so
/// print is anything well below the paper.
fn ink(page: &Bitmap) -> (Vec<bool>, usize, usize) {
    grid(page, paper_level(page) * 6 / 10)
}

/// Tiles across and down the page for the strict test's local paper
/// level. A tile is well under a fifth of the page across, so paper that
/// darkens across a photographed page stays near its own tile's level,
/// while a figure smaller than a few tiles still stands out against the
/// paper in and around its tile.
const TILES_X: usize = 6;
const TILES_Y: usize = 8;

/// Where anything that is not near-paper sits, one cell at a time.
/// Cutting a picture needs this stricter test: a light figure the print
/// finder cannot see must still block a cut through it. "Near paper" is
/// judged locally, against a rolling tile estimate with the tiles around
/// it, not one level for the whole page: uneven light, a shadow or a
/// grey scan darkens blank paper in one place, and a single global level
/// would call that paper ink everywhere and stop every cut. A cell is
/// not near paper when it is well below its own tile's paper level, or
/// well below the brightest paper level in the tiles touching it (kept
/// looser, so a plain gradient, whose neighbouring tiles are only a
/// little brighter, cannot trip it, but a light figure filling its tile
/// still can). A figure larger than the whole neighbourhood reads as
/// paper, which is the limit of any local test.
fn strict(page: &Bitmap) -> (Vec<bool>, usize, usize) {
    let (gw, gh) = ((PAGE_W / CELL).round() as usize, (PAGE_H / CELL).round() as usize);
    let (w, h) = (page.w as usize, page.h as usize);
    if w == 0 || h == 0 {
        return (vec![false; gw * gh], gw, gh);
    }
    let tile = |x: usize, y: usize| (y * TILES_Y / h).min(TILES_Y - 1) * TILES_X + (x * TILES_X / w).min(TILES_X - 1);
    let global = paper_level(page);
    let mut hist = vec![[0u32; 256]; TILES_X * TILES_Y];
    for i in (0..w * h).step_by(7) {
        hist[tile(i % w, i / w)][luminance(page, i) as usize] += 1;
    }
    let levels: Vec<u32> = hist.iter().map(|seen| if seen.iter().sum::<u32>() == 0 { global } else { percentile(seen) }).collect();
    let mut limits = [0u32; TILES_X * TILES_Y];
    for ty in 0..TILES_Y {
        for tx in 0..TILES_X {
            let own = levels[ty * TILES_X + tx];
            let mut near = own;
            for y in ty.saturating_sub(1)..=(ty + 1).min(TILES_Y - 1) {
                for x in tx.saturating_sub(1)..=(tx + 1).min(TILES_X - 1) {
                    near = near.max(levels[y * TILES_X + x]);
                }
            }
            limits[ty * TILES_X + tx] = (own * 85 / 100).max(near * 78 / 100);
        }
    }
    let mut out = vec![false; gw * gh];
    for y in 0..h {
        let gy = y * gh / h;
        for x in 0..w {
            if luminance(page, y * w + x) < limits[tile(x, y)] {
                out[gy * gw + x * gw / w] = true;
            }
        }
    }
    (out, gw, gh)
}

/// Each patch of touching print.
fn blobs(grid: &[bool], gw: usize, gh: usize) -> Vec<Blob> {
    let mut seen = vec![false; grid.len()];
    let mut out = Vec::new();
    let mut stack = Vec::new();
    for start in 0..grid.len() {
        if !grid[start] || seen[start] {
            continue;
        }
        seen[start] = true;
        stack.push(start);
        let (mut x0, mut y0, mut x1, mut y1, mut cells) = (usize::MAX, usize::MAX, 0, 0, 0);
        while let Some(i) = stack.pop() {
            let (x, y) = (i % gw, i / gw);
            (x0, y0, x1, y1, cells) = (x0.min(x), y0.min(y), x1.max(x), y1.max(y), cells + 1);
            for dy in -1i32..=1 {
                for dx in -1i32..=1 {
                    let (nx, ny) = (x as i32 + dx, y as i32 + dy);
                    if nx < 0 || ny < 0 || nx >= gw as i32 || ny >= gh as i32 {
                        continue;
                    }
                    let j = ny as usize * gw + nx as usize;
                    if grid[j] && !seen[j] {
                        seen[j] = true;
                        stack.push(j);
                    }
                }
            }
        }
        let b = Blob { x0: x0 as f32 * CELL, y0: y0 as f32 * CELL, x1: (x1 + 1) as f32 * CELL, y1: (y1 + 1) as f32 * CELL };
        // Specks, lines to write on, and pictures aren't print to read.
        let (w, h) = (b.x1 - b.x0, b.h());
        if cells < 2 || (h <= 4.0 && w > 40.0) || h > 160.0 || w > 400.0 {
            continue;
        }
        out.push(b);
    }
    out
}

/// Joins letters into runs of print along a line.
fn runs(mut blobs: Vec<Blob>) -> Vec<Run> {
    blobs.sort_by(|a, b| a.x0.total_cmp(&b.x0));
    let n = blobs.len();
    let mut boss: Vec<usize> = (0..n).collect();
    fn top(boss: &mut [usize], mut i: usize) -> usize {
        while boss[i] != i {
            boss[i] = boss[boss[i]];
            i = boss[i];
        }
        i
    }
    for (i, a) in blobs.iter().enumerate() {
        for (j, b) in blobs.iter().enumerate().skip(i + 1) {
            // Sorted from the left, so nothing further on can be near.
            if b.x0 > a.x1 + 2.2 * 160.0 {
                break;
            }
            let over = a.y1.min(b.y1) - a.y0.max(b.y0);
            let gap = b.x0 - a.x1;
            if over >= 0.5 * a.h().min(b.h()) && gap <= 2.2 * a.h().max(b.h()) {
                let (p, q) = (top(&mut boss, i), top(&mut boss, j));
                boss[p] = q;
            }
        }
    }
    let mut groups: Vec<Vec<Blob>> = vec![Vec::new(); n];
    for (i, b) in blobs.iter().enumerate() {
        let t = top(&mut boss, i);
        groups[t].push(*b);
    }
    groups
        .into_iter()
        .filter(|g| !g.is_empty())
        .map(|g| {
            let mut b = g[0];
            g.iter().for_each(|o| b.join(o));
            let gap = (0.17 * b.h()).max(3.0);
            let (mut lead, mut words, mut end) = (None, 1, g[0].x1);
            for o in &g[1..] {
                if o.x0 - end >= gap {
                    lead.get_or_insert(end - b.x0);
                    words += 1;
                }
                end = end.max(o.x1);
            }
            Run { b, lead: lead.unwrap_or(b.x1 - b.x0), words }
        })
        .collect()
}

fn middle(mut v: Vec<f32>) -> f32 {
    v.sort_by(f32::total_cmp);
    v.get(v.len() / 2).copied().unwrap_or(30.0)
}

/// A question found on a page, with where its print actually sits inside
/// the box. The box also holds the blank below the print.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Found {
    pub frame: Rect,
    pub print: Rect,
}

/// The boxes for the questions on one page, in the page's own units.
/// `first` says it's the first page, where a title sits above the questions.
pub fn questions(page: &Bitmap, first: bool) -> Vec<Rect> {
    found(page, first).into_iter().map(|f| f.frame).collect()
}

/// The same questions, each with where its print sits inside its box.
pub fn found(page: &Bitmap, first: bool) -> Vec<Found> {
    survey(page, first).0
}

/// One pass over a page's print: the questions found there, each with
/// where its print sits, and whether each row across the whole width
/// holds anything that is not near-paper white. Laying a page out with
/// room reads both from this single pass instead of scanning the picture
/// twice; the row test is the strict one, because a cut may only pass
/// through blank paper, never through a light figure.
pub fn survey(page: &Bitmap, first: bool) -> (Vec<Found>, Vec<bool>) {
    let (grid, gw, gh) = ink(page);
    let (strict_grid, _, _) = strict(page);
    let occ: Vec<bool> = (0..gh).map(|r| strict_grid[r * gw..(r + 1) * gw].iter().any(|d| *d)).collect();
    let runs = runs(blobs(&grid, gw, gh));
    if runs.is_empty() {
        return (Vec::new(), occ);
    }
    // Dots over an i don't count on their own.
    let rough = middle(runs.iter().map(|r| r.b.h()).collect());
    let runs: Vec<Run> = runs.into_iter().filter(|r| r.b.h().max(r.b.x1 - r.b.x0) >= 0.4 * rough).collect();
    let tall = middle(runs.iter().map(|r| r.b.h()).collect());
    // Page numbers and the like along the bottom.
    let foot = runs.iter().filter(|r| r.b.y0 > PAGE_H * 0.9 && r.b.h() < tall * 1.2).map(|r| r.b.y0).fold(PAGE_H, f32::min);
    let body: Vec<Run> = runs.into_iter().filter(|r| r.b.y0 < foot).collect();
    let floor = (foot - EDGE).min(PAGE_H - 36.0);
    let right = (body.iter().map(|r| r.b.x1).fold(0.0, f32::max) + EDGE).clamp(PAGE_W - 48.0, PAGE_W - 24.0);

    let starts = numbered(&body, tall);
    if starts.is_empty() {
        return (with_print(blocks(&body, first, tall, right, floor), &grid, gw, gh), occ);
    }
    // Each question runs across to the next column, or to the edge, and down
    // to the next question below it.
    let cols: Vec<f32> = {
        let mut c: Vec<f32> = Vec::new();
        for s in &starts {
            if !c.contains(&s.0) {
                c.push(s.0);
            }
        }
        c.sort_by(f32::total_cmp);
        c
    };
    let below = |s: &(f32, Blob)| starts.iter().filter(|t| t.0 == s.0 && t.1.y0 > s.1.y0).map(|t| t.1.y0).fold(PAGE_H, f32::min);
    let leftmost = body.iter().filter(|r| r.b.y0 >= starts[0].1.y0).map(|r| r.b.x0).fold(cols[0], f32::min);
    let sides: Vec<(f32, f32)> = starts
        .iter()
        .map(|s| {
            let k = cols.iter().position(|&c| c == s.0).unwrap_or(0);
            let left = if k == 0 { leftmost } else { s.0 };
            let next = cols.get(k + 1).filter(|&&c| starts.iter().any(|t| t.0 == c && t.1.y0 > s.1.y0 - s.1.h() && t.1.y0 < below(s)));
            ((left - EDGE).max(12.0), next.map_or(right, |c| c - EDGE - 6.0))
        })
        .collect();
    let mut out = Vec::new();
    for (i, s) in starts.iter().enumerate() {
        let (l, r) = sides[i];
        let top = s.1.y0 - EDGE;
        let next = (0..starts.len())
            .filter(|&j| starts[j].1.y0 > s.1.y0 + s.1.h() * 0.5 && sides[j].0 < r && l < sides[j].1)
            .map(|j| starts[j].1.y0 - EDGE - 10.0)
            .fold(floor, f32::min);
        if r > l && next >= s.1.y1 {
            out.push(rect(l, top, r - l, next - top));
        }
    }
    (with_print(out, &grid, gw, gh), occ)
}

/// Where the print inside each box sits, read off the same grid the boxes
/// came from. A box holding no print keeps the box itself as its print.
fn with_print(frames: Vec<Rect>, grid: &[bool], gw: usize, gh: usize) -> Vec<Found> {
    frames
        .into_iter()
        .map(|frame| {
            let (c0, c1) = (cell(frame.x, gw), cell(frame.right(), gw));
            let (r0, r1) = (cell(frame.y, gh), cell(frame.bottom(), gh));
            let (mut lo_x, mut lo_y, mut hi_x, mut hi_y) = (usize::MAX, usize::MAX, 0usize, 0usize);
            for r in r0..r1 {
                for c in c0..c1 {
                    if grid[r * gw + c] {
                        (lo_x, lo_y, hi_x, hi_y) = (lo_x.min(c), lo_y.min(r), hi_x.max(c), hi_y.max(r));
                    }
                }
            }
            let print = if lo_x == usize::MAX {
                frame
            } else {
                rect(lo_x as f32 * CELL, lo_y as f32 * CELL, (hi_x + 1) as f32 * CELL - lo_x as f32 * CELL, (hi_y + 1) as f32 * CELL - lo_y as f32 * CELL)
            };
            Found { frame, print }
        })
        .collect()
}

fn cell(v: f32, n: usize) -> usize {
    ((v / CELL).floor() as i64).clamp(0, n as i64) as usize
}

/// Whether each row of grid cells, across the whole width, holds anything
/// that is not near-paper white. This strict test is the one cuts use.
pub fn occupancy(page: &Bitmap) -> Vec<bool> {
    let (grid, gw, gh) = strict(page);
    (0..gh).map(|r| grid[r * gw..(r + 1) * gw].iter().any(|d| *d)).collect()
}

/// The bottom of what is not near-paper white inside x0..x1, y0..y1 (page
/// units, page-relative), or None when that span holds only blank paper.
pub fn print_bottom_in(page: &Bitmap, x0: f32, x1: f32, y0: f32, y1: f32) -> Option<f32> {
    let (grid, gw, gh) = strict(page);
    let (c0, c1) = (cell(x0, gw), cell(x1, gw));
    let (r0, r1) = (cell(y0, gh), cell(y1, gh));
    (r0..r1)
        .rev()
        .find(|&r| grid[r * gw + c0..r * gw + c1].iter().any(|d| *d))
        .map(|r| (r + 1) as f32 * CELL)
}

/// Whether the paper just around `y` (page units) is blank across the
/// whole width, so a picture may be cut there without touching print.
pub fn blank_at(page: &Bitmap, y: f32) -> bool {
    blank_rows(&occupancy(page), y - 6.0, y + 6.0)
}

fn blank_rows(occ: &[bool], top: f32, bottom: f32) -> bool {
    let (a, b) = (cell(top, occ.len()), cell(bottom, occ.len()).max(cell(top, occ.len()) + 1));
    occ[a..b.min(occ.len())].iter().all(|d| !d)
}

/// The middle of the widest stretch of blank rows between `top` and
/// `bottom` (page units), when that stretch is at least 18 units tall.
/// `occ` is the strict `occupancy` for the page, so a cut there passes
/// only through near-paper blank, never through print or a light figure.
pub fn blank_cut(occ: &[bool], top: f32, bottom: f32) -> Option<f32> {
    let (a, b) = (cell(top, occ.len()), cell(bottom, occ.len()));
    let (mut best, mut run) = ((0usize, 0usize), 0usize);
    for (r, dark) in occ.iter().enumerate().take(b).skip(a) {
        run = if *dark { 0 } else { run + 1 };
        if run > best.1 {
            best = (r + 1 - run, run);
        }
    }
    (best.1 as f32 * CELL >= 18.0).then(|| (best.0 + best.1 / 2) as f32 * CELL)
}

/// The lines that start with a number, as (column, line). Numbers are narrow
/// first words that line up down the page, with room above them.
fn numbered(body: &[Run], tall: f32) -> Vec<(f32, Blob)> {
    // Titles are bigger than the questions.
    let mut maybe: Vec<&Run> = body.iter().filter(|r| r.words >= 2 && r.lead <= (1.6 * r.b.h()).min(100.0) && r.b.h() < 1.5 * tall).collect();
    maybe.sort_by(|a, b| a.b.x0.total_cmp(&b.b.x0));
    let mut lines: Vec<Vec<&Run>> = Vec::new();
    for r in maybe {
        match lines.last_mut() {
            Some(l) if r.b.x0 - l[0].b.x0 <= 20.0 => l.push(r),
            _ => lines.push(vec![r]),
        }
    }
    // A wrapped line sits just under the one before it; a new question has room above.
    let room = |r: &Run| {
        let near = body.iter().filter(|o| o.b.y1 <= r.b.y0 + 0.3 * r.b.h() && o.b.x1 > r.b.x0 - 10.0 && o.b.x0 < r.b.x0 + 300.0);
        near.map(|o| r.b.y0 - o.b.y1).fold(f32::MAX, f32::min) >= 0.9 * r.b.h()
    };
    let lines: Vec<Vec<&Run>> = lines
        .into_iter()
        .map(|l| {
            let roomy = l.iter().filter(|r| room(r)).count();
            if roomy * 2 > l.len() {
                l.into_iter().filter(|r| room(r)).collect()
            } else {
                l
            }
        })
        .filter(|l| l.len() >= 2)
        .collect();
    let Some(first) = lines.first() else { return Vec::new() };
    let x = first[0].b.x0;
    let mut out: Vec<(f32, Blob)> = first.iter().map(|r| (x, r.b)).collect();
    // More columns: far to the right, level with questions in the first.
    for l in &lines[1..] {
        let level = l.iter().any(|r| first.iter().any(|f| (f.b.y0 - r.b.y0).abs() < f.b.h()));
        if l[0].b.x0 >= x + PAGE_W * 0.25 && level {
            out.extend(l.iter().map(|r| (l[0].b.x0, r.b)));
        }
    }
    // In reading order: row by row, left to right.
    out.sort_by(|a, b| a.1.y0.total_cmp(&b.1.y0));
    let mut row = (0, f32::MIN);
    let mut keyed: Vec<(usize, (f32, Blob))> = out
        .into_iter()
        .map(|s| {
            if s.1.y0 > row.1 + 0.8 * s.1.h() {
                row = (row.0 + 1, s.1.y0);
            }
            (row.0, s)
        })
        .collect();
    keyed.sort_by(|a, b| a.0.cmp(&b.0).then(a.1 .0.total_cmp(&b.1 .0)));
    keyed.into_iter().map(|k| k.1).collect()
}

/// Without numbers, each patch of print with room around it is a question.
fn blocks(body: &[Run], first: bool, tall: f32, right: f32, floor: f32) -> Vec<Rect> {
    let mut rows: Vec<Blob> = Vec::new();
    let mut by: Vec<&Run> = body.iter().collect();
    by.sort_by(|a, b| a.b.y0.total_cmp(&b.b.y0));
    for r in by {
        match rows.last_mut() {
            Some(b) if r.b.y0 < b.y1 + 2.2 * tall => b.join(&r.b),
            _ => rows.push(r.b),
        }
    }
    if first && rows.len() >= 3 {
        rows.remove(0);
    }
    if !(2..=12).contains(&rows.len()) {
        return Vec::new();
    }
    let left = (rows.iter().map(|b| b.x0).fold(PAGE_W, f32::min) - EDGE).max(12.0);
    let mut out = Vec::new();
    for (i, b) in rows.iter().enumerate() {
        let top = b.y0 - EDGE;
        let bottom = rows.get(i + 1).map_or(floor, |n| n.y0 - EDGE - 10.0);
        if right > left && bottom >= b.y1 {
            out.push(rect(left, top, right - left, bottom - top));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first page may carry a title above its questions; a later page
    /// may not, so its top row must stay a question.
    #[test]
    fn a_later_page_keeps_the_row_a_first_page_drops() {
        let page = crate::print::page(
            &[
                crate::print::print(65., 200., 24., "Solve x + 2 = 3"),
                crate::print::print(65., 300., 24., "Solve x + 1 = 5"),
                crate::print::print(65., 400., 24., "Solve x - 2 = 6"),
            ],
            &[],
        );
        assert_eq!(questions(&page, true).len(), 2, "the first page's top row is a title");
        assert_eq!(questions(&page, false).len(), 3, "a later page keeps every row");
    }
}
