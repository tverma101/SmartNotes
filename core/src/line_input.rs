//! Deterministic input for a handwriting reader.
//!
//! Only the grouped editable pen strokes are used. Worksheet print, pictures,
//! typed text, frames and the camera never enter the bitmap. The format is
//! fixed and versioned so a changed pipeline invalidates old results.

use crate::lines::Group;
use crate::model::Item;

pub const FORMAT: u16 = 3;
pub const WIDTH: usize = 512;
pub const HEIGHT: usize = 256;
const PAD: usize = 8;
/// The pen radius in bitmap pixels, near-constant at the reader's native
/// resolution: the measured accuracy is flat across a wide radius range
/// there, while a radius scaled from the sampled pen pressure made small
/// features (exponents, limits, fractions) vanish at the old tiny size.
const PEN_RADIUS: f32 = 2.0;
const MAX_STROKES: usize = 256;
const MAX_POINTS: usize = 8192;
const MAX_SCALE: f32 = 8.0;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[derive(Clone, Debug, PartialEq)]
pub struct Stroke {
    pub points: Vec<[f32; 2]>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Input {
    pub format: u16,
    pub width: usize,
    pub height: usize,
    /// Black ink is 0, paper is 255, one byte per pixel.
    pub pixels: Vec<u8>,
    pub strokes: Vec<Stroke>,
    pub fingerprint: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Empty,
    BadGroup,
    NotInk,
    TooManyStrokes,
    TooManyPoints,
    NotFinite,
}

/// Builds one line from `strokes`, using `group` to choose and bound the ink.
pub fn build(strokes: &[&Item], group: &Group) -> Result<Input, Error> {
    if group.strokes.is_empty() || group.strokes.len() > MAX_STROKES {
        return Err(if group.strokes.is_empty() { Error::Empty } else { Error::TooManyStrokes });
    }
    let mut points = Vec::with_capacity(group.strokes.len());
    let mut total = 0usize;
    for &k in &group.strokes {
        let Some(item) = strokes.get(k) else { return Err(Error::BadGroup) };
        if !item.is_writing() {
            return Err(Error::NotInk);
        }
        let p = item.points();
        if p.is_empty() {
            return Err(Error::Empty);
        }
        if !p.iter().all(|p| p.x.is_finite() && p.y.is_finite() && p.r.is_finite()) {
            return Err(Error::NotFinite);
        }
        total = total.checked_add(p.len()).ok_or(Error::TooManyPoints)?;
        if total > MAX_POINTS {
            return Err(Error::TooManyPoints);
        }
        points.push(p);
    }
    if ![group.left, group.right, group.top, group.bottom].iter().all(|v| v.is_finite()) {
        return Err(Error::NotFinite);
    }
    let (w, h) = (group.right - group.left, group.bottom - group.top);
    if w <= 0.0 || h <= 0.0 {
        return Err(Error::Empty);
    }
    let room = (WIDTH - 2 * PAD) as f32;
    let tall = (HEIGHT - 2 * PAD) as f32;
    let scale = (room / w).min(tall / h).min(MAX_SCALE);
    if !scale.is_finite() || scale <= 0.0 {
        return Err(Error::Empty);
    }
    let ox = (WIDTH as f32 - w * scale) / 2.0 - group.left * scale;
    let oy = (HEIGHT as f32 - h * scale) / 2.0 - group.top * scale;
    let mut pixels = vec![255u8; WIDTH * HEIGHT];
    let mut out = Vec::with_capacity(points.len());
    for stroke in points {
        let mapped: Vec<([f32; 2], f32)> = stroke
            .iter()
            .map(|p| ([p.x * scale + ox, p.y * scale + oy], PEN_RADIUS))
            .collect();
        for (p, r) in &mapped {
            dot(&mut pixels, *p, *r);
        }
        for pair in mapped.windows(2) {
            segment(&mut pixels, pair[0], pair[1]);
        }
        out.push(Stroke { points: mapped.iter().map(|(p, _)| *p).collect() });
    }
    let mut fingerprint = FNV_OFFSET;
    put(&mut fingerprint, FORMAT as u64);
    put(&mut fingerprint, group.fingerprint);
    for b in &pixels {
        put(&mut fingerprint, *b as u64);
    }
    Ok(Input { format: FORMAT, width: WIDTH, height: HEIGHT, pixels, strokes: out, fingerprint })
}

fn dot(pixels: &mut [u8], p: [f32; 2], r: f32) {
    let (x0, x1) = span(p[0], r, WIDTH);
    let (y0, y1) = span(p[1], r, HEIGHT);
    let r2 = r * r;
    for y in y0..=y1 {
        for x in x0..=x1 {
            let (dx, dy) = (x as f32 + 0.5 - p[0], y as f32 + 0.5 - p[1]);
            if dx * dx + dy * dy <= r2 {
                pixels[y * WIDTH + x] = 0;
            }
        }
    }
}

fn segment(pixels: &mut [u8], a: ([f32; 2], f32), b: ([f32; 2], f32)) {
    let (p, q, r) = (a.0, b.0, a.1.max(b.1));
    let (dx, dy) = (q[0] - p[0], q[1] - p[1]);
    let length = (dx * dx + dy * dy).max(1e-6);
    // The scan box must cover both endpoints inflated by the radius. Scanning
    // only around the (min-x, min-y) corner would clip a long sparse segment (a
    // fraction bar drawn as two points, a fast stroke) to discs at its
    // ends, which is exactly how a bar could vanish and misread.
    let x0 = span_lo(p[0].min(q[0]), r, WIDTH);
    let x1 = span_hi(p[0].max(q[0]), r, WIDTH);
    let y0 = span_lo(p[1].min(q[1]), r, HEIGHT);
    let y1 = span_hi(p[1].max(q[1]), r, HEIGHT);
    let r2 = r * r;
    for y in y0..=y1 {
        for x in x0..=x1 {
            let (px, py) = (x as f32 + 0.5, y as f32 + 0.5);
            let t = (((px - p[0]) * dx + (py - p[1]) * dy) / length).clamp(0.0, 1.0);
            let (nx, ny) = (px - (p[0] + dx * t), py - (p[1] + dy * t));
            if nx * nx + ny * ny <= r2 {
                pixels[y * WIDTH + x] = 0;
            }
        }
    }
}

/// Pixel bounds of a shape, kept inside the bitmap.
fn span(v: f32, r: f32, limit: usize) -> (usize, usize) {
    (span_lo(v, r, limit), span_hi(v, r, limit))
}

fn span_lo(v: f32, r: f32, limit: usize) -> usize {
    ((v - r).floor().max(0.0) as usize).min(limit - 1)
}

fn span_hi(v: f32, r: f32, limit: usize) -> usize {
    ((v + r).ceil().min((limit - 1) as f32).max(0.0)) as usize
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
        let points = vec![Point { x, y, r: 2.0 }, Point { x: x + w, y: y + h, r: 2.0 }];
        let mut item = Item::new(Body::Ink { points, nib: Nib::Ball, color: INK }, rect(x, y, w, h));
        item.bounds = rect(x, y, w, h);
        item
    }

    fn one(items: &[Item]) -> Result<Input, Error> {
        let refs: Vec<&Item> = items.iter().collect();
        let groups = crate::lines::group(&refs);
        build(&refs, &groups[0])
    }

    #[test]
    fn one_line_is_deterministic_black_on_white() {
        let items = [stroke(20.0, 20.0, 60.0, 20.0), stroke(90.0, 20.0, 30.0, 20.0)];
        let a = one(&items).unwrap();
        let b = one(&items).unwrap();
        assert_eq!(a, b);
        assert_eq!((a.width, a.height), (WIDTH, HEIGHT));
        assert_eq!(a.pixels.len(), WIDTH * HEIGHT);
        assert!(a.pixels.iter().all(|p| *p == 0 || *p == 255));
        assert!(a.pixels.contains(&0));
        assert_eq!(a.format, FORMAT);
    }

    #[test]
    fn a_fraction_line_is_one_input() {
        let items = [
            stroke(20.0, 20.0, 30.0, 18.0),
            stroke(15.0, 42.0, 40.0, 4.0),
            stroke(20.0, 50.0, 30.0, 18.0),
            stroke(70.0, 34.0, 30.0, 24.0),
            stroke(102.0, 20.0, 14.0, 14.0),
        ];
        let input = one(&items).unwrap();
        assert_eq!(input.strokes.len(), 5);
        assert!(input.pixels.iter().filter(|p| **p == 0).count() > 40);
    }

    #[test]
    fn a_sparse_long_segment_is_a_continuous_bar() {
        // A fraction bar or a fast stroke may be sampled as two distant
        // points. The raster must join them, not leave endpoint discs.
        let items = [
            stroke(50.0, 8.0, 40.0, 14.0),
            stroke(20.0, 26.0, 100.0, 2.0),
            stroke(50.0, 32.0, 40.0, 14.0),
        ];
        let input = one(&items).unwrap();
        assert_eq!(input.strokes.len(), 3, "fraction must stay one line");
        let mid = WIDTH / 2;
        let bar_row = (0..HEIGHT)
            .filter(|&y| input.pixels[y * WIDTH + mid] == 0)
            .map(|y| (y, (0..WIDTH).filter(|&x| input.pixels[y * WIDTH + x] == 0).count()))
            .max_by_key(|&(_, n)| n)
            .expect("bar row");
        // The sampled bar slants a little, so its ink spreads over a few
        // rows: together they must cover nearly the whole width, which
        // two endpoint discs never could.
        let lo = bar_row.0.saturating_sub(8);
        let hi = (bar_row.0 + 8).min(HEIGHT - 1);
        let cols = (0..WIDTH).filter(|&x| (lo..=hi).any(|y| input.pixels[y * WIDTH + x] == 0)).count();
        assert!(cols > WIDTH - 40, "bar band inked {cols} columns near row {}", bar_row.0);
        assert_eq!(input.pixels[bar_row.0 * WIDTH + mid], 0, "bar middle must be ink");
    }

    #[test]
    fn a_sparse_diagonal_segment_is_continuous() {
        let items = [stroke(20.0, 10.0, 100.0, 44.0)];
        let input = one(&items).unwrap();
        // Every raster row between the ends carries ink near the diagonal.
        let inked: Vec<usize> = (0..HEIGHT)
            .filter(|&y| (0..WIDTH).any(|x| input.pixels[y * WIDTH + x] == 0))
            .collect();
        let (first, last) = (*inked.first().expect("ink"), *inked.last().expect("ink"));
        assert_eq!(inked.len(), last + 1 - first, "diagonal rows {}..={} must all carry ink", first, last);
    }

    #[test]
    fn the_bitmap_is_the_readers_native_size_with_a_paper_frame() {
        assert_eq!((WIDTH, HEIGHT), (512, 256));
        assert_eq!(FORMAT, 3);
        // A tall line fills the height: its ink centres sit PAD from the
        // edge, so the pen radius can reach in by PEN_RADIUS but no more.
        let items = [stroke(20.0, 10.0, 20.0, 100.0)];
        let input = one(&items).unwrap();
        let frame = PAD - PEN_RADIUS as usize;
        for y in 0..frame {
            assert!(input.pixels[y * WIDTH..(y + 1) * WIDTH].iter().all(|p| *p == 255), "row {y} of the frame is inked");
        }
        assert!(
            (frame..frame + 6).any(|y| input.pixels[y * WIDTH..(y + 1) * WIDTH].contains(&0)),
            "ink starts right inside the frame"
        );
    }

    #[test]
    fn the_pen_radius_does_not_follow_the_sampled_pressure() {
        // At the native size the raster uses a near-constant pen: the same
        // geometry sampled thin or thick draws the same pixels.
        fn with_radius(r: f32) -> Input {
            let points = vec![Point { x: 20.0, y: 20.0, r }, Point { x: 80.0, y: 40.0, r }];
            let mut item = Item::new(Body::Ink { points, nib: Nib::Ball, color: INK }, rect(20.0, 20.0, 60.0, 20.0));
            item.bounds = rect(20.0, 20.0, 60.0, 20.0);
            one(&[item]).unwrap()
        }
        assert_eq!(with_radius(0.5).pixels, with_radius(6.0).pixels);
    }

    #[test]
    fn only_the_grouped_ink_reaches_the_bitmap() {
        let items = [stroke(20.0, 20.0, 60.0, 20.0), stroke(90.0, 20.0, 30.0, 20.0)];
        let refs: Vec<&Item> = items.iter().collect();
        let groups = crate::lines::group(&refs);
        let alone = build(&refs, &groups[0]).unwrap();
        let mut with_print = items.to_vec();
        with_print.push(stroke(20.0, 200.0, 300.0, 4.0));
        let refs: Vec<&Item> = with_print.iter().collect();
        let groups = crate::lines::group(&refs);
        let same = build(&refs, &groups[0]).unwrap();
        assert_eq!(alone, same);
        // The fixed padding stays paper.
        for y in 0..PAD {
            for x in 0..WIDTH {
                assert_eq!(alone.pixels[y * WIDTH + x], 255);
            }
        }
    }

    #[test]
    fn a_meaningful_edit_changes_the_fingerprint() {
        let mut items = [stroke(20.0, 20.0, 60.0, 20.0), stroke(90.0, 20.0, 30.0, 20.0)];
        let before = one(&items).unwrap();
        let Body::Ink { points, .. } = &mut items[0].body else { panic!("ink") };
        points[1].x += 12.0;
        items[0].bounds.w += 12.0;
        let after = one(&items).unwrap();
        assert_ne!(before.fingerprint, after.fingerprint);
    }

    #[test]
    fn empty_huge_and_unsupported_input_is_rejected() {
        let empty = Group { top: 0.0, bottom: 1.0, left: 0.0, right: 1.0, strokes: vec![], fingerprint: 0 };
        assert_eq!(build(&[], &empty), Err(Error::Empty));
        let mut item = stroke(20.0, 20.0, 60.0, 20.0);
        let Body::Ink { points, .. } = &mut item.body else { panic!("ink") };
        points.resize(MAX_POINTS + 1, Point { x: 20.0, y: 20.0, r: 2.0 });
        let refs = [&item];
        let group = Group { top: 0.0, bottom: 40.0, left: 0.0, right: 100.0, strokes: vec![0], fingerprint: 1 };
        assert_eq!(build(&refs, &group), Err(Error::TooManyPoints));
        let mut marker = stroke(20.0, 20.0, 60.0, 20.0);
        if let Body::Ink { nib, .. } = &mut marker.body {
            *nib = Nib::Marker;
        }
        let refs = [&marker];
        assert_eq!(build(&refs, &group), Err(Error::NotInk));
        let group = Group { strokes: vec![9], ..group };
        assert_eq!(build(&[&marker], &group), Err(Error::BadGroup));
    }
}
