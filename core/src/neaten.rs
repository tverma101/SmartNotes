//! Neatening: a gentle smoothing pass over a pen stroke as the pen lifts.
//!
//! A hand shakes a little and a pen samples unevenly, so a written stroke
//! carries small wobbles its writer never meant. This pass walks the stroke
//! along its length, fits the smooth line through it, and moves each point
//! part of the way there. It is geometry only: no model, and no guess at what
//! was written.
//!
//! What never changes: the number of points, their order, their widths, and
//! the two ends. No point moves further than a small share of the stroke's
//! own size, and a sharp corner (the tip of a 4, the vee of a root) stays
//! sharp. A dot or a flick is left exactly as drawn.

use crate::model::Point;

/// Names for the levels in settings; 0 is off.
pub const NAMES: [&str; 4] = ["Off", "Light", "Medium", "Strong"];

/// The level a new install starts at.
pub const DEFAULT: u8 = 2;

/// Samples taken along a stroke, evenly spaced by length: at least this many,
/// and at least two for every point, so no wobble falls between samples.
const LEAST_SAMPLES: usize = 64;
const MOST_SAMPLES: usize = 512;
/// Half the smoothing window, as a share of the stroke's length.
const HALF: f32 = 1.0 / 9.0;
/// A stroke with fewer points than this is a dot or a flick.
const FEWEST: usize = 8;
/// So is one shorter than this, in page units.
const SHORTEST: f32 = 4.0;
/// A turn sharper than about 70 degrees over a few samples is a corner the
/// writer meant, not a wobble.
const CORNER_COS: f32 = 0.34;
/// How far either side of a sample its turn is measured, as a share of the
/// stroke's length.
const REACH: f32 = 1.0 / 21.0;

struct Level {
    /// How much of the way to the smooth line a point goes.
    pull: f32,
    /// The furthest a point moves, as a share of the stroke's diagonal,
    share: f32,
    /// and in page units, so a long stroke is not bent out of shape.
    most: f32,
    /// Smoothing passes; a second takes out broader wobbles.
    passes: usize,
}

const LEVELS: [Level; 3] = [
    Level { pull: 0.6, share: 0.03, most: 2.0, passes: 1 },
    Level { pull: 0.9, share: 0.045, most: 3.0, passes: 1 },
    Level { pull: 1.0, share: 0.06, most: 4.5, passes: 2 },
];

/// `points` neatened at `level`, 0 being off and 3 the strongest. The result
/// has the same length, ends and widths. At level 0, for a dot, or for
/// anything not finite, it is the very same points.
pub fn neaten(points: &[Point], level: u8) -> Vec<Point> {
    let mut out = points.to_vec();
    let Some(l) = (level as usize).checked_sub(1).and_then(|k| LEVELS.get(k)) else { return out };
    if points.len() < FEWEST || points.iter().any(|p| !p.x.is_finite() || !p.y.is_finite()) {
        return out;
    }
    let mut along = Vec::with_capacity(points.len());
    let mut total = 0.0f32;
    along.push(0.0);
    for w in points.windows(2) {
        total += (w[1].x - w[0].x).hypot(w[1].y - w[0].y);
        along.push(total);
    }
    let (lo, hi) = points.iter().fold(([f32::INFINITY; 2], [f32::NEG_INFINITY; 2]), |(lo, hi), p| {
        ([lo[0].min(p.x), lo[1].min(p.y)], [hi[0].max(p.x), hi[1].max(p.y)])
    });
    let diagonal = (hi[0] - lo[0]).hypot(hi[1] - lo[1]);
    if !total.is_finite() || total < SHORTEST || diagonal <= 0.0 {
        return out;
    }
    let n = (points.len() * 2).clamp(LEAST_SAMPLES, MOST_SAMPLES);
    let half = ((n - 1) as f32 * HALF).round() as usize;
    let even = resample(points, &along, total, n);
    let mut smooth = even.clone();
    for _ in 0..l.passes {
        smooth = savgol(&smooth, half);
    }
    let keep = corners(&even, half, ((n - 1) as f32 * REACH).round().max(1.0) as usize);
    let limit = (l.share * diagonal).min(l.most);
    let shift: Vec<[f32; 2]> = (0..n)
        .map(|i| {
            let k = l.pull * keep[i];
            let d = [(smooth[i][0] - even[i][0]) * k, (smooth[i][1] - even[i][1]) * k];
            let m = d[0].hypot(d[1]);
            if m > limit {
                [d[0] * limit / m, d[1] * limit / m]
            } else {
                d
            }
        })
        .collect();
    // Each point moves as the stretch of stroke it sits on moved, so points
    // keep their spacing along it.
    for (p, s) in out.iter_mut().zip(&along) {
        let t = s / total * (n - 1) as f32;
        let i = (t as usize).min(n - 2);
        let a = t - i as f32;
        p.x += shift[i][0] + (shift[i + 1][0] - shift[i][0]) * a;
        p.y += shift[i][1] + (shift[i + 1][1] - shift[i][1]) * a;
    }
    let last = out.len() - 1;
    out[0] = points[0];
    out[last] = points[last];
    out
}

/// `n` points evenly spaced along the stroke, first and last on its ends.
fn resample(points: &[Point], along: &[f32], total: f32, n: usize) -> Vec<[f32; 2]> {
    let mut j = 1;
    (0..n)
        .map(|i| {
            let want = total * i as f32 / (n - 1) as f32;
            while j < points.len() - 1 && along[j] < want {
                j += 1;
            }
            let (a, b) = (points[j - 1], points[j]);
            let span = along[j] - along[j - 1];
            let t = if span > 0.0 { ((want - along[j - 1]) / span).clamp(0.0, 1.0) } else { 0.0 };
            [a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t]
        })
        .collect()
}

/// A cubic least-squares fit over a window centred on each sample. The window
/// narrows towards the ends, so the ends themselves never move.
fn savgol(even: &[[f32; 2]], half: usize) -> Vec<[f32; 2]> {
    let n = even.len();
    (0..n)
        .map(|i| {
            let m = half.min(i).min(n - 1 - i);
            if m < 2 {
                return even[i];
            }
            // The centre weights of a cubic fit over 2m+1 evenly spaced points.
            let mf = m as f32;
            let norm = (2.0 * mf + 3.0) * (2.0 * mf + 1.0) * (2.0 * mf - 1.0);
            let mut out = [0.0f32; 2];
            for k in -(m as isize)..=m as isize {
                let w = 3.0 * (3.0 * mf * mf + 3.0 * mf - 1.0 - 5.0 * (k * k) as f32) / norm;
                let q = even[(i as isize + k) as usize];
                out[0] += w * q[0];
                out[1] += w * q[1];
            }
            out
        })
        .collect()
}

/// How much each sample may move, from 0 at a sharp corner up to 1 a full
/// window away from any.
fn corners(even: &[[f32; 2]], half: usize, reach: usize) -> Vec<f32> {
    let n = even.len();
    let sharp: Vec<usize> = (reach..n - reach)
        .filter(|&i| {
            let a = [even[i][0] - even[i - reach][0], even[i][1] - even[i - reach][1]];
            let b = [even[i + reach][0] - even[i][0], even[i + reach][1] - even[i][1]];
            let (la, lb) = (a[0].hypot(a[1]), b[0].hypot(b[1]));
            la > 0.0 && lb > 0.0 && (a[0] * b[0] + a[1] * b[1]) / (la * lb) < CORNER_COS
        })
        .collect();
    (0..n)
        .map(|i| sharp.iter().map(|&c| (i.abs_diff(c) as f32 / half as f32).min(1.0)).fold(1.0, f32::min))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pts(xy: &[[f32; 2]]) -> Vec<Point> {
        xy.iter().enumerate().map(|(i, p)| Point { x: p[0], y: p[1], r: 1.0 + i as f32 * 0.01 }).collect()
    }

    /// A smooth arc, and the same arc with a fixed, shaky wobble on it.
    fn arc(n: usize, shake: f32) -> (Vec<[f32; 2]>, Vec<[f32; 2]>) {
        let truth: Vec<[f32; 2]> = (0..n)
            .map(|i| {
                let t = i as f32 / (n - 1) as f32 * 2.6;
                [40.0 + 30.0 * t.cos(), 40.0 + 30.0 * t.sin()]
            })
            .collect();
        let shaky = truth
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let k = i as f32;
                let e = shake * ((k * 2.3).sin() * 0.7 + (k * 5.1 + 1.0).sin() * 0.5 + (k * 0.9).cos() * 0.3);
                // Off the line, the way a shake shows.
                let t = i as f32 / (n - 1) as f32 * 2.6;
                [p[0] + e * t.cos(), p[1] + e * t.sin()]
            })
            .collect();
        (truth, shaky)
    }

    fn rms(a: &[Point], b: &[[f32; 2]]) -> f32 {
        let s: f32 = a.iter().zip(b).map(|(p, q)| (p.x - q[0]).powi(2) + (p.y - q[1]).powi(2)).sum();
        (s / a.len() as f32).sqrt()
    }

    #[test]
    fn off_and_dots_stay_exactly_as_drawn() {
        let (_, shaky) = arc(40, 0.8);
        let p = pts(&shaky);
        assert_eq!(neaten(&p, 0), p);
        let dot = pts(&[[10.0, 10.0], [10.5, 10.2], [10.8, 10.1], [11.0, 10.4], [11.1, 10.2], [11.3, 10.6], [11.4, 10.3], [11.5, 10.5]]);
        assert_eq!(neaten(&dot, 3), dot, "a dot is too short to neaten");
        let flick = pts(&[[0.0, 0.0], [5.0, 3.0], [11.0, 4.0], [17.0, 9.0]]);
        assert_eq!(neaten(&flick, 3), flick, "too few points to tell a wobble from a shape");
        let mut bad = p.clone();
        bad[5].x = f32::NAN;
        assert_eq!(neaten(&bad, 2)[6], bad[6], "nothing moves when a point is not finite");
    }

    #[test]
    fn a_shaky_stroke_comes_closer_to_the_line_it_meant() {
        let (truth, shaky) = arc(90, 0.9);
        let p = pts(&shaky);
        let before = rms(&p, &truth);
        let mut last = before;
        for level in 1..=3 {
            let after = rms(&neaten(&p, level), &truth);
            assert!(after < last, "level {level}: {after} is not below {last}");
            last = after;
        }
        assert!(last < before * 0.6, "strongest leaves {last} of {before}");
    }

    #[test]
    fn ends_widths_and_count_never_change_and_nothing_moves_far() {
        let (_, shaky) = arc(70, 1.5);
        let p = pts(&shaky);
        let diagonal = 60.0f32.hypot(60.0);
        for level in 1..=3 {
            let q = neaten(&p, level);
            assert_eq!(q.len(), p.len());
            assert_eq!(q[0], p[0]);
            assert_eq!(q[q.len() - 1], p[p.len() - 1]);
            assert!(q.iter().zip(&p).all(|(a, b)| a.r == b.r));
            let most = q.iter().zip(&p).map(|(a, b)| (a.x - b.x).hypot(a.y - b.y)).fold(0.0, f32::max);
            assert!(most <= (LEVELS[level as usize - 1].share * diagonal).min(LEVELS[level as usize - 1].most) + 1e-3, "level {level} moved {most}");
        }
    }

    #[test]
    fn a_straight_line_stays_straight() {
        let line: Vec<[f32; 2]> = (0..30).map(|i| [10.0 + i as f32 * 3.0, 50.0 + i as f32 * 0.5]).collect();
        let p = pts(&line);
        let q = neaten(&p, 3);
        assert!(q.iter().zip(&p).all(|(a, b)| (a.x - b.x).abs() < 1e-3 && (a.y - b.y).abs() < 1e-3));
    }

    #[test]
    fn a_sharp_corner_keeps_its_point() {
        // A root's vee: down, then up and away.
        let mut v: Vec<[f32; 2]> = (0..20).map(|i| [10.0 + i as f32, 10.0 + i as f32 * 2.0]).collect();
        v.extend((1..30).map(|i| [29.0 + i as f32 * 0.8, 48.0 - i as f32 * 2.6]));
        let p = pts(&v);
        let q = neaten(&p, 3);
        let tip = 19;
        assert!((q[tip].x - p[tip].x).hypot(q[tip].y - p[tip].y) < 0.05, "the tip moved to {:?}", q[tip]);
    }

    #[test]
    fn a_long_stroke_moves_no_more_than_a_few_units() {
        // A wavy underline as long as a page is wide.
        let line: Vec<[f32; 2]> = (0..200).map(|i| [i as f32 * 4.0, 300.0 + (i as f32 * 0.4).sin() * 6.0]).collect();
        let p = pts(&line);
        for level in 1..=3 {
            let q = neaten(&p, level);
            let most = q.iter().zip(&p).map(|(a, b)| (a.x - b.x).hypot(a.y - b.y)).fold(0.0, f32::max);
            assert!(most <= LEVELS[level as usize - 1].most + 1e-3);
        }
    }

    #[test]
    fn the_names_match_the_levels() {
        assert_eq!(NAMES.len(), LEVELS.len() + 1);
        assert!((DEFAULT as usize) < NAMES.len());
    }
}
