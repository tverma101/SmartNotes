//! Turns a rough drawing into the shape it was meant to be.
use crate::model::Point;
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Shape {
    /// Draw it roughly and it gets tidied.
    #[default]
    Any,
    Line,
    Arrow,
    Box,
    Ellipse,
    Triangle,
}

type P = [f32; 2];

fn dist(a: P, b: P) -> f32 {
    (a[0] - b[0]).hypot(a[1] - b[1])
}

/// Points along straight sides, close enough that corners stay sharp.
pub(crate) fn trace(corners: &[P], r: f32) -> Vec<Point> {
    let mut out = vec![Point { x: corners[0][0], y: corners[0][1], r }];
    for s in corners.windows(2) {
        let n = (dist(s[0], s[1]) / 4.0).ceil().max(1.0) as usize;
        for k in 1..=n {
            let t = k as f32 / n as f32;
            out.push(Point { x: s[0][0] + (s[1][0] - s[0][0]) * t, y: s[0][1] + (s[1][1] - s[0][1]) * t, r });
        }
    }
    out
}

fn ellipse(x0: f32, y0: f32, x1: f32, y1: f32, r: f32) -> Vec<Point> {
    let (cx, cy, rx, ry) = ((x0 + x1) / 2.0, (y0 + y1) / 2.0, (x1 - x0).abs() / 2.0, (y1 - y0).abs() / 2.0);
    let n = ((rx + ry) / 2.0).clamp(24.0, 160.0) as usize;
    (0..=n)
        .map(|i| {
            let a = i as f32 / n as f32 * std::f32::consts::TAU;
            Point { x: cx + rx * a.cos(), y: cy + ry * a.sin(), r }
        })
        .collect()
}

/// A chosen shape, dragged from one corner to the other.
pub fn stretch(kind: Shape, a: P, b: P, r: f32) -> Vec<Vec<Point>> {
    match kind {
        Shape::Arrow => {
            let l = dist(a, b).max(1.0);
            let (ux, uy) = ((b[0] - a[0]) / l, (b[1] - a[1]) / l);
            let h = (l * 0.3).clamp(10.0, 26.0);
            let wing = |s: f32| [b[0] - ux * h - uy * h * 0.6 * s, b[1] - uy * h + ux * h * 0.6 * s];
            vec![trace(&[a, b], r), trace(&[wing(1.0), b, wing(-1.0)], r)]
        }
        Shape::Box => vec![trace(&[a, [b[0], a[1]], b, [a[0], b[1]], a], r)],
        Shape::Ellipse => vec![ellipse(a[0], a[1], b[0], b[1], r)],
        Shape::Triangle => {
            let top = [(a[0] + b[0]) / 2.0, a[1]];
            vec![trace(&[top, b, [a[0], b[1]], top], r)]
        }
        Shape::Any | Shape::Line => vec![trace(&[a, b], r)],
    }
}

/// Keeps only the corners of a path.
fn corners(p: &[P], slack: f32) -> Vec<P> {
    if p.len() < 3 {
        return p.to_vec();
    }
    let (a, b) = (p[0], p[p.len() - 1]);
    let l = dist(a, b);
    let off = |q: P| if l < 1e-3 { dist(a, q) } else { ((b[0] - a[0]) * (q[1] - a[1]) - (b[1] - a[1]) * (q[0] - a[0])).abs() / l };
    let (far, d) = p.iter().enumerate().map(|(i, q)| (i, off(*q))).max_by(|a, b| a.1.total_cmp(&b.1)).unwrap();
    if d < slack {
        return vec![a, b];
    }
    let mut left = corners(&p[..=far], slack);
    left.pop();
    left.extend(corners(&p[far..], slack));
    left
}

/// None if it doesn't look like any shape.
pub fn tidy(points: &[Point]) -> Option<Vec<Point>> {
    let p: Vec<P> = points.iter().map(|p| [p.x, p.y]).collect();
    let r = points.iter().map(|p| p.r).sum::<f32>() / points.len().max(1) as f32;
    let length: f32 = p.windows(2).map(|s| dist(s[0], s[1])).sum();
    if length < 30.0 {
        return None;
    }
    let (first, last) = (p[0], p[p.len() - 1]);
    let gap = dist(first, last);
    if gap > length * 0.92 {
        // Nearly level or upright lines become exactly so.
        let (dx, dy) = ((last[0] - first[0]).abs(), (last[1] - first[1]).abs());
        let end = if dy < dx * 0.06 { [last[0], first[1]] } else if dx < dy * 0.06 { [first[0], last[1]] } else { last };
        return Some(trace(&[first, end], r));
    }
    if gap > length * 0.22 {
        return None;
    }
    let (mut x0, mut y0, mut x1, mut y1) = (f32::MAX, f32::MAX, f32::MIN, f32::MIN);
    for q in &p {
        (x0, y0, x1, y1) = (x0.min(q[0]), y0.min(q[1]), x1.max(q[0]), y1.max(q[1]));
    }
    let (w, h) = (x1 - x0, y1 - y0);
    // Start at the point furthest from the middle, which is a corner if there is one.
    let c = [(x0 + x1) / 2.0, (y0 + y1) / 2.0];
    let start = (0..p.len()).max_by(|&a, &b| dist(p[a], c).total_cmp(&dist(p[b], c))).unwrap();
    let mut ring: Vec<P> = p[start..].iter().chain(&p[..start]).copied().collect();
    ring.push(p[start]);
    let mut k = corners(&ring, w.hypot(h) * 0.085);
    k.pop();
    let area: f32 = ring.windows(2).map(|s| s[0][0] * s[1][1] - s[1][0] * s[0][1]).sum::<f32>().abs() / 2.0;
    let fill = area / (w * h).max(1.0);
    match k.len() {
        3 if fill < 0.68 => Some(trace(&[k[0], k[1], k[2], k[0]], r)),
        _ if fill > 0.87 => Some(trace(&[[x0, y0], [x1, y0], [x1, y1], [x0, y1], [x0, y0]], r)),
        4 if fill < 0.66 => Some(trace(&[k[0], k[1], k[2], k[3], k[0]], r)),
        _ if fill > 0.66 => Some(ellipse(x0, y0, x1, y1, r)),
        _ => None,
    }
}

/// What's left of a stroke after rubbing a spot out. None if it was missed.
pub fn rub(points: &[Point], x: f32, y: f32, reach: f32) -> Option<Vec<Vec<Point>>> {
    // A damaged note can hold a stroke with no points.
    let mut fine: Vec<Point> = vec![*points.first()?];
    for s in points.windows(2) {
        let n = ((s[0].x - s[1].x).hypot(s[0].y - s[1].y) / 3.0).ceil().max(1.0) as usize;
        for k in 1..=n {
            let t = k as f32 / n as f32;
            let m = |a: f32, b: f32| a + (b - a) * t;
            fine.push(Point { x: m(s[0].x, s[1].x), y: m(s[0].y, s[1].y), r: m(s[0].r, s[1].r) });
        }
    }
    let gone = |p: &Point| (p.x - x).hypot(p.y - y) < reach + p.r;
    if !fine.iter().any(gone) {
        return None;
    }
    Some(fine.split(gone).filter(|s| s.len() > 1).map(<[Point]>::to_vec).collect())
}
