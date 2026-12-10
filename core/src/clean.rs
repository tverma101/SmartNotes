//! Explicit, reversible tidying of handwritten lines.
//!
//! Only existing stroke points move, and only as far as a strict budget allows.
//! A line that is stacked, uneven in size, or too irregular to align is left
//! exactly as it is: unsure input never gets tidied by guesswork.

use crate::lines;
use crate::model::{Item, Point};

/// The largest a point may move, as a share of the line's height.
const SHARE: f32 = 0.12;
const LEAST: f32 = 1.5;
const MOST: f32 = 6.0;
/// A stroke this much taller or shorter than the rest is not the same line.
const EVEN: f32 = 2.5;
/// Below this, a shift is not worth an undo step.
const NOTICE: f32 = 0.35;

/// New points for the strokes that should move, in input order. Each line is
/// aligned to its own median baseline; strokes keep their point count, order,
/// width and pressure.
pub fn tidy(strokes: &[(usize, &Item)]) -> Vec<(usize, Vec<Point>)> {
    let ink: Vec<(usize, &Item)> = strokes.iter().copied().filter(|(_, i)| i.points().len() > 1).collect();
    if ink.len() < 3 {
        return Vec::new();
    }
    let ids: Vec<usize> = ink.iter().map(|(k, _)| *k).collect();
    let items: Vec<&Item> = ink.iter().map(|(_, i)| *i).collect();
    let mut out = Vec::new();
    for g in lines::group(&items) {
        if g.strokes.len() < 3 {
            continue;
        }
        let heights: Vec<f32> = g.strokes.iter().map(|&k| items[k].bounds.h).collect();
        let middle = median(&heights);
        if middle <= 0.0 || heights.iter().any(|h| *h > middle * EVEN || *h < middle / EVEN) {
            continue;
        }
        // A fraction or a script stacks twice as tall as one row. That is not
        // one baseline, so it is not ours to straighten.
        if g.height() > middle * 2.2 {
            continue;
        }
        let bottoms: Vec<f32> = g.strokes.iter().map(|&k| items[k].bounds.bottom()).collect();
        let base = median(&bottoms);
        let budget = (middle * SHARE).clamp(LEAST, MOST);
        let shifts: Vec<(usize, f32)> = g.strokes.iter().map(|&k| (k, base - items[k].bounds.bottom())).collect();
        // One obvious outlier means the grouping may be wrong: leave it all.
        if shifts.iter().any(|(_, dy)| dy.abs() > budget) {
            continue;
        }
        if shifts.iter().all(|(_, dy)| dy.abs() < NOTICE) {
            continue;
        }
        for (k, dy) in shifts {
            let points: Vec<Point> = items[k].points().iter().map(|p| Point { y: p.y + dy, ..*p }).collect();
            out.push((ids[k], points));
        }
    }
    out.sort_by_key(|(k, _)| *k);
    out
}

fn median(v: &[f32]) -> f32 {
    let mut v = v.to_vec();
    v.sort_by(f32::total_cmp);
    match v.len() {
        0 => 0.0,
        n if n % 2 == 1 => v[n / 2],
        n => (v[n / 2 - 1] + v[n / 2]) / 2.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Item;

    /// A short upright stroke whose bottom sits at `bottom`.
    fn stroke(x: f32, bottom: f32) -> Item {
        let points = (0..6).map(|i| Point { x, y: bottom - 20.0 + i as f32 * 4.0, r: 1.0 }).collect();
        Item::ink(points, crate::model::Nib::Ball, crate::theme::INK)
    }

    #[test]
    fn a_wobbly_row_meets_at_its_baseline() {
        let a = stroke(100.0, 200.0);
        let b = stroke(125.0, 202.0);
        let c = stroke(150.0, 199.0);
        let all = [(0, &a), (1, &b), (2, &c)];
        let moved = tidy(&all);
        assert_eq!(moved.len(), 3);
        let bottoms: Vec<f32> = moved.iter().map(|(_, p)| p.last().unwrap().y).collect();
        assert!(bottoms.iter().all(|y| (y - 200.0).abs() < 0.1), "{bottoms:?}");
        // Point count and order are untouched, and nothing moved sideways.
        for (k, points) in &moved {
            assert_eq!(points.len(), all[*k].1.points().len());
            assert!(points.iter().zip(all[*k].1.points()).all(|(new, old)| new.x == old.x && new.r == old.r));
        }
    }

    #[test]
    fn an_outlier_leaves_the_row_alone() {
        let a = stroke(100.0, 200.0);
        let b = stroke(125.0, 200.0);
        let c = stroke(150.0, 220.0);
        assert!(tidy(&[(0, &a), (1, &b), (2, &c)]).is_empty());
    }

    #[test]
    fn a_stack_is_not_a_line() {
        let low = stroke(100.0, 200.0);
        let high = stroke(100.0, 160.0);
        let bar = stroke(120.0, 180.0);
        assert!(tidy(&[(0, &low), (1, &high), (2, &bar)]).is_empty());
    }

    #[test]
    fn a_row_with_nothing_to_do_is_left_alone() {
        let a = stroke(100.0, 200.0);
        let b = stroke(125.0, 200.0);
        let c = stroke(150.0, 200.0);
        assert!(tidy(&[(0, &a), (1, &b), (2, &c)]).is_empty());
    }
}
