//! Reads a graph drawn by hand: its axes, its curves, how far off they are.
use crate::draw::{rect, Rect};
use crate::formula::{Formula, View};
use crate::hand;
use crate::model::{around, Point, State};
use crate::shapes::trace;
use std::f32::consts::{FRAC_PI_2, PI};

type P = [f32; 2];
/// Which item it is, and its points.
pub type Stroke<'a> = (usize, &'a [Point]);

/// Axes with something drawn on them.
#[derive(Clone, Debug)]
pub struct Sketch {
    pub across: usize,
    pub up: usize,
    pub origin: P,
    pub area: Rect,
    pub curves: Vec<usize>,
}

fn dist(a: P, b: P) -> f32 {
    (a[0] - b[0]).hypot(a[1] - b[1])
}

fn at(p: &Point) -> P {
    [p.x, p.y]
}

/// Evenly spaced points along a stroke, both ends included.
fn even(p: &[P], step: f32) -> Vec<P> {
    let long: f32 = p.windows(2).map(|s| dist(s[0], s[1])).sum();
    let n = (long / step).round().max(1.0);
    let step = long / n;
    let (mut out, mut next, mut gone) = (vec![p[0]], step, 0.0);
    for s in p.windows(2) {
        let d = dist(s[0], s[1]);
        while d > 0.0 && next <= gone + d + step * 1e-3 && out.len() < n as usize {
            let t = ((next - gone) / d).min(1.0);
            out.push([s[0][0] + (s[1][0] - s[0][0]) * t, s[0][1] + (s[1][1] - s[0][1]) * t]);
            next += step;
        }
        gone += d;
    }
    out.push(p[p.len() - 1]);
    out
}

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Level,
    Upright,
}

/// Which way a straight stroke runs, if it's close to level or upright.
fn way(p: &[Point]) -> Option<Way> {
    let (a, b) = (at(p.first()?), at(p.last()?));
    let long = dist(a, b);
    let off = |q: &Point| ((b[0] - a[0]) * (q.y - a[1]) - (b[1] - a[1]) * (q.x - a[0])).abs() / long.max(1e-3);
    if long < 110.0 || p.iter().any(|q| off(q) > long * 0.06) {
        return None;
    }
    let (dx, dy) = ((a[0] - b[0]).abs(), (a[1] - b[1]).abs());
    match () {
        _ if dy < dx * 0.21 => Some(Way::Level),
        _ if dx < dy * 0.21 => Some(Way::Upright),
        _ => None,
    }
}

fn mean(p: &[Point], f: impl Fn(&Point) -> f32) -> f32 {
    p.iter().map(f).sum::<f32>() / p.len().max(1) as f32
}

/// How much of a stroke is in there.
fn share(p: &[Point], r: &Rect) -> f32 {
    p.iter().filter(|p| r.has(p.x, p.y)).count() as f32 / p.len().max(1) as f32
}

/// Big and plain enough to be a curve on axes this size, not writing.
fn is_curve(p: &[Point], least: f32) -> bool {
    let b = around(p);
    if p.len() < 4 || b.w.max(b.h) < least * 0.3 {
        return false;
    }
    let q = even(&p.iter().map(at).collect::<Vec<_>>(), (b.w.max(b.h) / 40.0).max(2.0));
    // It may wander a little, but not double back both ways.
    let sum = |k: usize| q.windows(2).map(|s| (s[1][k] - s[0][k]).abs()).sum::<f32>();
    if sum(0) > b.w * 1.2 + 4.0 && sum(1) > b.h * 1.2 + 4.0 {
        return false;
    }
    let k = if sum(0) <= b.w * 1.2 + 4.0 { 1 } else { 0 };
    let slack = (b.w.max(b.h) * 0.03).max(3.0);
    let (mut turns, mut up, mut far) = (0, 0.0f32, q[0][k]);
    for s in &q {
        let d = s[k] - far;
        if up == 0.0 && d.abs() > slack || d * up > 0.0 {
            (up, far) = (d.signum(), s[k]);
        } else if d * up < 0.0 && d.abs() > slack {
            (turns, up, far) = (turns + 1, -up, s[k]);
        }
    }
    turns <= 10
}

/// The graphs among these strokes.
pub fn find(all: &[Stroke]) -> Vec<Sketch> {
    let straight: Vec<(usize, Way, Rect)> = all.iter().filter_map(|(k, p)| Some((*k, way(p)?, around(p)))).collect();
    let mut out: Vec<Sketch> = Vec::new();
    for (across, _, h) in straight.iter().filter(|s| s.1 == Way::Level) {
        for (up, _, v) in straight.iter().filter(|s| s.1 == Way::Upright) {
            let (w, t) = (h.w, v.h);
            let pts = |id: usize| all.iter().find(|s| s.0 == id).map_or(&[][..], |s| s.1);
            let (ox, oy) = (mean(pts(*up), |p| p.x), mean(pts(*across), |p| p.y));
            let cross = ox > h.x - w * 0.08 && ox < h.right() + w * 0.08 && oy > v.y - t * 0.08 && oy < v.bottom() + t * 0.08;
            if !cross || w / t > 3.3 || t / w > 3.3 {
                continue;
            }
            let area = rect(h.x, v.y, w, t);
            let around_it = area.grow(w.min(t) * 0.05);
            let rest = || all.iter().filter(|s| s.0 != *across && s.0 != *up && share(s.1, &around_it) >= 0.6);
            // Boxes and tables have more long lines than that.
            let rails = rest().filter(|s| straight.iter().any(|o| o.0 == s.0 && if o.1 == Way::Level { o.2.w > w * 0.6 } else { o.2.h > t * 0.6 })).count();
            let curves: Vec<usize> = rest().filter(|s| is_curve(s.1, w.min(t))).map(|s| s.0).collect();
            if rails < 2 && !curves.is_empty() {
                out.push(Sketch { across: *across, up: *up, origin: [ox, oy], area, curves });
            }
        }
    }
    // The longest lines are the axes. Level and upright ones on them are curves.
    out.sort_by(|a, b| (b.area.w * b.area.h).total_cmp(&(a.area.w * a.area.h)));
    let mut kept: Vec<Sketch> = Vec::new();
    for s in out {
        if !kept.iter().any(|k| [s.across, s.up].iter().any(|a| *a == k.across || *a == k.up || k.curves.contains(a))) {
            kept.push(s);
        }
    }
    kept
}

// ---- tidying ----

/// A graph drawn again, properly.
pub struct Tidied {
    /// What each stroke becomes.
    pub lines: Vec<(usize, Vec<Point>)>,
    /// New strokes, each to match one that's there.
    pub labels: Vec<(usize, Vec<Point>)>,
}

/// Tidies the graphs that `fresh` strokes are part of. Nothing else moves.
pub fn tidy(all: &[Stroke], fresh: &dyn Fn(usize) -> bool) -> Option<Tidied> {
    let mut out = Tidied { lines: Vec::new(), labels: Vec::new() };
    for s in find(all) {
        let curves: Vec<usize> = s.curves.iter().copied().filter(|&k| fresh(k)).collect();
        if curves.is_empty() {
            continue;
        }
        let pts = |id: usize| all.iter().find(|s| s.0 == id).map_or(&[][..], |s| s.1);
        let free = |r: Rect| all.iter().all(|o| !o.1.iter().any(|p| r.has(p.x, p.y)));
        for (id, level) in [(s.across, true), (s.up, false)].into_iter().filter(|a| fresh(a.0)) {
            let p = pts(id);
            let (b, r) = (around(p), mean(p, |p| p.r));
            let (from, to) = if level { ([b.x, s.origin[1]], [b.right(), s.origin[1]]) } else { ([s.origin[0], b.bottom()], [s.origin[0], b.y]) };
            // An arrow and a name, unless they're there already.
            let near = all.iter().any(|o| {
                let b = around(o.1);
                o.0 != id && b.w.max(b.h) < 60.0 && b.grow(14.0).has(to[0], to[1])
            });
            let mut corners = vec![from, to];
            if !near {
                let h = (b.w.max(b.h) * 0.045).clamp(9.0, 16.0);
                let (one, two) = if level { ([to[0] - h, to[1] - h * 0.6], [to[0] - h, to[1] + h * 0.6]) } else { ([to[0] - h * 0.6, to[1] + h], [to[0] + h * 0.6, to[1] + h]) };
                corners.extend([one, to, two]);
            }
            let size = (b.w.max(b.h) * 0.07).clamp(18.0, 28.0);
            let spot = if level { rect(to[0] - size * 0.4, to[1] + 13.0, size, size * 1.2) } else { rect(to[0] - 12.0 - size * 0.8, to[1] - 4.0, size * 0.8, size * 1.3) };
            if free(spot.grow(3.0)) {
                let name = if level { "x" } else { "y" };
                for (_, strokes) in hand::write(name, spot.x, spot.y + if level { size * 0.75 } else { size * 0.8 }, size, 5) {
                    out.labels.extend(strokes.into_iter().map(|s| (id, s.into_iter().map(|p| Point { r, ..p }).collect())));
                }
            }
            out.lines.push((id, trace(&corners, r)));
        }
        for id in curves {
            out.lines.push((id, smooth(pts(id))));
        }
    }
    (!out.lines.is_empty()).then_some(out)
}

/// The curve a shaky stroke was meant to be.
pub fn smooth(p: &[Point]) -> Vec<Point> {
    let r = mean(p, |p| p.r);
    let raw: Vec<P> = p.iter().map(at).collect();
    let long: f32 = raw.windows(2).map(|s| dist(s[0], s[1])).sum();
    let q = even(&raw, (long / 240.0).max(3.0));
    let b = around(p);
    let big = b.w.hypot(b.h).max(1.0);
    // Corners stay corners, as in |x|.
    let n = q.len();
    let k = (n / 20).max(2);
    let bend = |i: usize, k: usize| {
        let (a, b, c) = (q[i - k], q[i], q[i + k]);
        let d = (c[1] - b[1]).atan2(c[0] - b[0]) - (b[1] - a[1]).atan2(b[0] - a[0]);
        (d + PI).rem_euclid(2.0 * PI) - PI
    };
    let turn = |i: usize| bend(i, k);
    let mut cuts = vec![0];
    for i in 2 * k..n.saturating_sub(2 * k) {
        let t = turn(i).abs();
        // A bend that goes on and on is a curve.
        let wide = (3 * k).min(i).min(n - 1 - i);
        let sharp = t > 0.9 && t > bend(i, wide).abs() * 0.7;
        if sharp && (i - k..=i + k).all(|j| turn(j).abs() <= t) && i - cuts[cuts.len() - 1] > 2 * k {
            cuts.push(i);
        }
    }
    cuts.push(n - 1);
    let mut out: Vec<P> = Vec::new();
    for (c, w) in cuts.windows(2).enumerate() {
        let (from, to) = (w[0], w[1]);
        let piece = &q[from..=to];
        let mut s = settle(piece, big);
        // Pieces still meet where they met.
        let m = s.len() - 1;
        let (start, end) = (s[0], s[m]);
        for (i, p) in s.iter_mut().enumerate() {
            let t = i as f32 / m.max(1) as f32;
            for k in 0..2 {
                if c > 0 {
                    p[k] += (q[from][k] - start[k]) * (1.0 - t);
                }
                if c + 2 < cuts.len() {
                    p[k] += (q[to][k] - end[k]) * t;
                }
            }
        }
        out.extend(s.into_iter().skip((c > 0) as usize));
    }
    out.into_iter().map(|p| Point { x: p[0], y: p[1], r }).collect()
}

/// The plainest curve that stays close to these points.
fn settle(p: &[P], big: f32) -> Vec<P> {
    let n = p.len();
    let along: Vec<f64> = (0..n).map(|i| i as f64 / (n - 1).max(1) as f64 * 2.0 - 1.0).collect();
    // Most curves have one height for each x, so go by x where that works.
    let (lo, hi) = p.iter().fold((f32::MAX, f32::MIN), |(l, h), p| (l.min(p[0]), h.max(p[0])));
    let wide = (hi - lo).max(1e-3);
    let right = p[n - 1][0] > p[0][0];
    let back: f32 = p.windows(2).map(|s| (if right { s[0][0] - s[1][0] } else { s[1][0] - s[0][0] }).max(0.0)).sum();
    let by_x: Vec<f64> = p.iter().map(|p| ((p[0] - lo) / wide * 2.0 - 1.0) as f64).collect();
    let k = (n / 24).max(1);
    let flat: Vec<f64> = (0..n)
        .map(|i| {
            let (a, b) = (p[i.saturating_sub(k)], p[(i + k).min(n - 1)]);
            let d = dist(a, b).max(1e-3);
            (((b[0] - a[0]) / d) as f64).powi(2).max(1e-3)
        })
        .collect();
    let mut tries = Vec::new();
    if back < wide * 0.15 && wide > big * 0.1 {
        let mut sorted = by_x.clone();
        sorted.sort_by(|a, b| if right { a.total_cmp(b) } else { b.total_cmp(a) });
        tries.push((by_x, flat, sorted));
    }
    tries.push((along.clone(), vec![1.0; n], along));
    for (d, (t, w, s)) in (1..=9usize.min(n.saturating_sub(2) / 2)).flat_map(|d| tries.iter().map(move |t| (d, t))) {
        let Some(of) = fit(p, t, w, d) else { continue };
        let f: Vec<P> = s.iter().map(|t| of(*t)).collect();
        let off: Vec<f32> = p.iter().enumerate().map(|(i, a)| f[i.saturating_sub(n / 8)..(i + n / 8 + 1).min(n)].iter().map(|b| dist(*a, *b)).fold(f32::MAX, f32::min)).collect();
        let most = off.iter().fold(0.0f32, |m, o| m.max(*o));
        let usual = (off.iter().map(|o| o * o).sum::<f32>() / off.len() as f32).sqrt();
        let (far, close) = if d == 1 { (0.016, 0.007) } else { (0.022, 0.007) };
        if most < big * far && usual < big * close {
            return f;
        }
    }
    // Wavier than that: rub out the wobble and keep the ends.
    let mut q = p.to_vec();
    for _ in 0..3 {
        let w = (p.len() / 40).max(1);
        let old = q.clone();
        for i in 1..old.len().saturating_sub(1) {
            let k = w.min(i).min(old.len() - 1 - i);
            let s = old[i - k..=i + k].iter().fold([0.0; 2], |s, p| [s[0] + p[0], s[1] + p[1]]);
            let n = (2 * k + 1) as f32;
            q[i] = [s[0] / n, s[1] / n];
        }
    }
    q
}

/// The best polynomials of this degree for x and y, given how far along each
/// point is, from -1 to 1, and how much it counts.
fn fit(p: &[P], t: &[f64], w: &[f64], d: usize) -> Option<impl Fn(f64) -> P> {
    let basis = move |s: f64| {
        let mut b = vec![1.0, s];
        for k in 1..d {
            b.push(((2 * k + 1) as f64 * s * b[k] - k as f64 * b[k - 1]) / (k + 1) as f64);
        }
        b.truncate(d + 1);
        b
    };
    let m = d + 1;
    // Both sides of the normal equations, x and y together.
    let mut a = vec![vec![0.0f64; m + 2]; m];
    for (i, q) in p.iter().enumerate() {
        let (b, w) = (basis(t[i]), w[i]);
        for r in 0..m {
            for c in 0..m {
                a[r][c] += w * b[r] * b[c];
            }
            a[r][m] += w * b[r] * q[0] as f64;
            a[r][m + 1] += w * b[r] * q[1] as f64;
        }
    }
    for c in 0..m {
        let top = (c..m).max_by(|&i, &j| a[i][c].abs().total_cmp(&a[j][c].abs()))?;
        if a[top][c].abs() < 1e-9 {
            return None;
        }
        a.swap(c, top);
        let pivot = a[c].clone();
        for (r, row) in a.iter_mut().enumerate().filter(|(r, _)| *r != c) {
            let _ = r;
            let k = row[c] / pivot[c];
            row.iter_mut().zip(&pivot).for_each(|(v, p)| *v -= k * p);
        }
    }
    Some(move |s: f64| {
        let b = basis(s);
        [0, 1].map(|side| b.iter().enumerate().map(|(k, b)| b * a[k][m + side] / a[k][k]).sum::<f64>() as f32)
    })
}

// ---- checking ----

/// What each tick might be worth.
pub const WORTHS: [f32; 7] = [1.0, 2.0, 5.0, 10.0, 0.5, FRAC_PI_2, PI];

/// What each tick up the y axis might be worth when it isn't what they're
/// worth along the x axis: 1, 2 or 5 of anything from tenths to thousands.
fn worths_up() -> impl Iterator<Item = f32> {
    [1.0, 10.0, 100.0, 1000.0, 0.1].into_iter().flat_map(|ten| [ten, 2.0 * ten, 5.0 * ten])
}

pub fn worth_name(w: f32) -> String {
    match w {
        _ if w == FRAC_PI_2 => "π/2".into(),
        _ if w == PI => "π".into(),
        _ => crate::formula::number(w as f64),
    }
}

/// How a drawn curve compares with its equation.
#[derive(Clone, Debug)]
pub struct Check {
    pub area: Rect,
    pub state: State,
    pub said: String,
    /// The stretches that are off.
    pub wrong: Vec<Vec<P>>,
    /// Where it should have gone.
    pub right: Vec<Vec<P>>,
}

/// How far apart the ticks on an axis are.
fn ticks(all: &[Stroke], s: &Sketch, level: bool) -> Option<f32> {
    let (o, low) = if level { (s.origin[0], s.origin[1]) } else { (s.origin[1], s.origin[0]) };
    let (from, to) = if level { (s.area.x, s.area.right()) } else { (s.area.y, s.area.bottom()) };
    let mut found: Vec<f32> = vec![o];
    for (id, p) in all {
        if *id == s.across || *id == s.up || p.len() < 2 {
            continue;
        }
        let b = around(p);
        let (long, wide, a0, a1) = if level { (b.h, b.w, b.y, b.bottom()) } else { (b.w, b.h, b.x, b.right()) };
        let mid = if level { b.x + b.w / 2.0 } else { b.y + b.h / 2.0 };
        let is = (5.0..60.0).contains(&long) && wide < (long * 0.5).max(5.0) && a0 < low + 4.0 && a1 > low - 4.0;
        if is && mid > from - 4.0 && mid < to + 4.0 && found.iter().all(|f| (f - mid).abs() > 7.0) {
            found.push(mid);
        }
    }
    found.sort_by(f32::total_cmp);
    let mut gaps: Vec<f32> = found.windows(2).map(|w| w[1] - w[0]).collect();
    gaps.sort_by(f32::total_cmp);
    gaps.get(gaps.len() / 2).copied()
}

/// The curve nearest to `drop`, with whatever carries on from it.
fn curve_at<'a>(all: &[Stroke<'a>], s: &Sketch, drop: P) -> Vec<Stroke<'a>> {
    let near = |p: &[Point], to: P| p.iter().map(|p| dist(at(p), to)).fold(f32::MAX, f32::min);
    let inside = s.area.grow(12.0);
    let Some(first) = all.iter().filter(|o| s.curves.contains(&o.0)).min_by(|a, b| near(a.1, drop).total_cmp(&near(b.1, drop))) else { return Vec::new() };
    let mut out = vec![*first];
    loop {
        let ends: Vec<P> = out.iter().flat_map(|(_, p)| [at(&p[0]), at(&p[p.len() - 1])]).collect();
        let more = all.iter().find(|(id, p)| {
            let joins = p.len() > 2 && [p[0], p[p.len() - 1]].iter().any(|q| ends.iter().any(|e| dist(*e, at(q)) < 24.0));
            let b = around(p);
            // Ticks and letters can end near a curve too.
            joins && out.iter().all(|o| o.0 != *id) && *id != s.across && *id != s.up && share(p, &inside) > 0.6 && b.w.max(b.h) > 24.0 && is_curve(p, b.w.max(b.h))
        });
        let Some(m) = more else { return out };
        out.push(*m);
    }
}

/// How far a stroke goes from left to right.
fn span(p: &[P]) -> P {
    p.iter().fold([f32::MAX, f32::MIN], |s, p| [s[0].min(p[0]), s[1].max(p[0])])
}

/// Compares the curve drawn at `drop` with its equation. `square` is how big
/// the paper's own squares are.
pub fn check(all: &[Stroke], s: &Sketch, f: &Formula, drop: P, worth: f32, square: Option<f32>) -> Check {
    let mut c = Check { area: s.area, state: State::Unread, said: "Not sure".into(), wrong: Vec::new(), right: Vec::new() };
    let (tx, ty) = (ticks(all, s, true), ticks(all, s, false));
    let Some(gap) = tx.or(ty).or(square).map(|g| [tx.unwrap_or(g), ty.unwrap_or(g)]) else {
        c.said = "Add tick marks".into();
        return c;
    };
    let view = |w: f32| {
        let up = if w == PI || w == FRAC_PI_2 { 1.0 } else { w };
        View { at: s.origin, one: [gap[0] / w, gap[1] / up] }
    };
    let points = |p: &[Point]| even(&p.iter().map(at).collect::<Vec<_>>(), 4.0);
    let found = curve_at(all, s, drop);
    let drawn: Vec<Vec<P>> = found.iter().map(|o| points(o.1)).collect();
    let tick = gap[0].min(gap[1]);
    let (bad, good) = ((tick * 0.4).max(14.0), (tick * 0.25).max(9.0));
    let truth = |drawn: &[Vec<P>], v: View| {
        let wide = drawn.iter().flatten().fold(s.area, |b, p| b.union(&rect(p[0], p[1], 0.0, 0.0))).grow(2.0 * tick);
        f.curve(v, wide)
    };
    let off = |p: &P, true_: &[Vec<P>]| {
        let mut best = f32::MAX;
        for l in true_ {
            for s in l.windows(2) {
                let (dx, dy) = (s[1][0] - s[0][0], s[1][1] - s[0][1]);
                let t = (((p[0] - s[0][0]) * dx + (p[1] - s[0][1]) * dy) / (dx * dx + dy * dy).max(1e-6)).clamp(0.0, 1.0);
                best = best.min(dist(*p, [s[0][0] + dx * t, s[0][1] + dy * t]));
            }
        }
        best
    };
    let fits = |drawn: &[Vec<P>], v: View| {
        let true_ = truth(drawn, v);
        drawn.iter().flatten().all(|p| off(p, &true_) < good)
    };
    c.right = f.curve(view(worth), s.area);
    let long = 4 * drawn.iter().map(|l| l.len()).sum::<usize>();
    if (long as f32) < 2.0 * tick {
        return c;
    }
    if fits(&drawn, view(worth)) {
        // Off to one side of it, another curve ought to be more of the same
        // graph, like the other half of 1/x. Over or under it is some other
        // graph, and an upright line is an asymptote.
        let beside = |p: &[P]| {
            let [a, b] = span(p);
            drawn.iter().map(|d| span(d)).all(|[from, to]| b.min(to) - a.max(from) < 0.2 * (b - a).min(to - from))
        };
        let others = all.iter().filter(|o| s.curves.contains(&o.0) && found.iter().all(|f| f.0 != o.0) && way(o.1) != Some(Way::Upright));
        let mut others = others.map(|o| points(o.1));
        if others.any(|p| beside(&p) && !fits(&[p], view(worth))) {
            c.said = "Only part of it matches".into();
            return c;
        }
        (c.state, c.said) = (State::Right, "Matches".into());
        return c;
    }
    // Perhaps it's only the scale that's been misread.
    if let Some(w) = WORTHS.into_iter().find(|w| *w != worth && fits(&drawn, view(*w))) {
        c.said = format!("Right if it's {} per tick", worth_name(w));
        return c;
    }
    // Or the y axis has a scale of its own. Squashed flat enough, anything
    // looks right along the x axis, so that doesn't count.
    let clear = drawn.iter().flatten().any(|p| (p[1] - s.origin[1]).abs() > 2.0 * good);
    // The x axis counts as it's set to, or else as people do: waves in
    // radians, and the rest in whole numbers with bigger ones up the side.
    let round = |x: f32| x == PI || x == FRAC_PI_2;
    let likely = |x: f32, y: f32| x == worth || if f.waves() { x == 1.0 || round(x) } else { x >= 1.0 && !round(x) && y != x };
    let along = std::iter::once(worth).chain(WORTHS.into_iter().filter(|w| *w != worth));
    let mut pairs = along.flat_map(|x| worths_up().map(move |y| (x, y))).filter(|(x, y)| likely(*x, *y));
    let own = |(x, y): &(f32, f32)| clear && fits(&drawn, View { at: s.origin, one: [gap[0] / x, gap[1] / y] });
    if let Some((x, y)) = pairs.find(own) {
        let x = if x == worth { String::new() } else { format!("x is {} and ", worth_name(x)) };
        c.said = format!("Right if {x}y is {} per tick", worth_name(y));
        return c;
    }
    let true_ = truth(&drawn, view(worth));
    for l in &drawn {
        let o: Vec<f32> = l.iter().map(|p| off(p, &true_)).collect();
        let mut i = 0;
        while i < l.len() {
            let mut j = i;
            while j < l.len() && o[j] >= good {
                j += 1;
            }
            let long = 4.0 * (j - i) as f32;
            if j > i && o[i..j].iter().any(|d| *d > bad) && long > tick * 0.6 {
                c.wrong.push(l[i..j].to_vec());
            }
            i = j.max(i + 1);
        }
    }
    if !c.wrong.is_empty() {
        (c.state, c.said) = (State::Wrong, "This part is off".into());
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    fn line(a: P, b: P) -> Vec<Point> {
        shaky(&|t| [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t])
    }
    fn shaky(f: &dyn Fn(f32) -> P) -> Vec<Point> {
        (0..=80).map(|i| f(i as f32 / 80.0)).enumerate().map(|(i, p)| Point { x: p[0] + (i as f32 * 1.7).sin(), y: p[1] + (i as f32 * 1.3).cos() * 1.5, r: 1.5 }).collect()
    }
    /// Axes 400 long crossing at (200, 200), ticks 40 apart, and a curve.
    fn graph(f: &dyn Fn(f32) -> f32, from: f32, to: f32) -> Vec<Vec<Point>> {
        let mut v = vec![line([0.0, 206.0], [400.0, 194.0]), line([206.0, 400.0], [194.0, 0.0])];
        v.push(shaky(&|t| {
            let x = from + (to - from) * t;
            [200.0 + 40.0 * x, 200.0 - 40.0 * f(x)]
        }));
        for k in [-2, -1, 1, 2, 3] {
            let x = 200.0 + 40.0 * k as f32;
            v.push(vec![Point { x, y: 192.0, r: 1.0 }, Point { x: x + 1.0, y: 208.0, r: 1.0 }]);
        }
        v
    }
    fn of(v: &[Vec<Point>]) -> Vec<Stroke<'_>> {
        v.iter().enumerate().map(|(i, p)| (i, &p[..])).collect()
    }

    #[test]
    fn finds_a_graph_and_straightens_it() {
        let v = graph(&|x| x * x - 2.0, -2.2, 2.2);
        let all = of(&v);
        let s = find(&all);
        assert_eq!((s.len(), s[0].across, s[0].up, s[0].curves.clone()), (1, 0, 1, vec![2]));
        let t = tidy(&all, &|_| true).unwrap();
        assert_eq!(t.lines.iter().map(|l| l.0).collect::<Vec<_>>(), [0, 1, 2]);
        // The level axis is level, but for its arrow.
        let y = t.lines[0].1[0].y;
        assert!(t.lines[0].1.iter().all(|p| (p.y - y).abs() < 12.0) && t.lines[0].1.iter().filter(|p| p.y == y).count() > 60);
        // The curve is close to what was drawn, and smoother.
        for p in &t.lines[2].1 {
            let want = 200.0 - 40.0 * (((p.x - 200.0) / 40.0).powi(2) - 2.0);
            assert!((p.y - want).abs() < 9.0, "{p:?} {want}");
        }
        assert!(tidy(&all, &|k| k != 2).is_none());
    }

    #[test]
    fn leaves_boxes_and_letters_alone() {
        let boxed = [line([0.0, 0.0], [300.0, 0.0]), line([300.0, 0.0], [300.0, 300.0]), line([0.0, 300.0], [300.0, 300.0]), line([0.0, 0.0], [0.0, 300.0]), line([0.0, 0.0], [300.0, 300.0])];
        assert!(find(&of(&boxed)).is_empty());
        let plus = [line([0.0, 100.0], [200.0, 100.0]), line([100.0, 0.0], [100.0, 200.0])];
        assert!(find(&of(&plus)).is_empty());
    }

    #[test]
    fn the_y_axis_may_have_its_own_scale() {
        let see = |f: &str, drawn: &dyn Fn(f32) -> f32, to: f32| {
            let v = graph(drawn, -to, to);
            let all = of(&v);
            let c = check(&all, &find(&all)[0], &Formula::read(f).unwrap(), [200.0, 200.0], 1.0, None);
            (c.state, c.said)
        };
        let unread = |said: &str| (State::Unread, said.to_string());
        assert_eq!(see("y = 10x", &|x| x, 3.5), unread("Right if y is 10 per tick"));
        assert_eq!(see("y = x^2", &|x| x * x / 5.0, 4.0), unread("Right if y is 5 per tick"));
        // Twos along, tens up.
        assert_eq!(see("y = x^2 - 5", &|x| (4.0 * x * x - 5.0) / 10.0, 3.0), unread("Right if x is 2 and y is 10 per tick"));
        // Compressed up: tens along, ones up, stays grey rather than wrong.
        let compressed = see("y = 0.01x^2", &|x| x * x, 2.2);
        assert_eq!(compressed.0, State::Unread, "{}", compressed.1);
        assert!(compressed.1.starts_with("Right if "), "{}", compressed.1);
        // No scale makes these right.
        assert_eq!(see("y = 10x", &|x| 1.0 - x, 3.0).0, State::Wrong);
        assert_eq!(see("y = x^2 - 5", &|x| (5.0 - x * x) / 5.0, 4.0).0, State::Wrong);
        assert_eq!(see("y = 2x + 1", &|x| x + 1.0, 3.0).0, State::Wrong);
        assert_eq!(see("y = sin(x)", &f32::cos, 4.0).0, State::Wrong);
        assert_eq!(see("y = x^2", &|_| 0.15, 4.0).0, State::Wrong);
    }

    #[test]
    fn half_a_graph_that_is_wrong_is_no_match() {
        let see = |more: Vec<Point>| {
            let mut v = graph(&|x| 1.0 / x, 0.25, 4.5);
            v.push(more);
            let all = of(&v);
            check(&all, &find(&all)[0], &Formula::read("y = 1/x").unwrap(), [240.0, 160.0], 1.0, None).state
        };
        let curve = |f: &dyn Fn(f32) -> f32, from: f32, to: f32| graph(f, from, to).swap_remove(2);
        assert_eq!(see(curve(&|x| 1.0 / x, -4.5, -0.5)), State::Right);
        assert_eq!(see(curve(&|x| -1.0 / x, -4.5, -0.5)), State::Unread);
        // Another equation's graph and an asymptote are no part of it.
        assert_eq!(see(curve(&|x| x - 3.0, -1.5, 4.5)), State::Right);
        assert_eq!(see(line([120.0, 30.0], [120.0, 370.0])), State::Right);
    }

    #[test]
    fn keeps_a_corner() {
        let p = shaky(&|t| [400.0 * t, (400.0 * t - 200.0).abs()]);
        let low = smooth(&p).iter().map(|p| p.y).fold(f32::MAX, f32::min);
        assert!(low < 8.0, "{low}");
    }

    #[test]
    fn checks_a_curve() {
        let f = Formula::read("y = x^2 - 2").unwrap();
        let see = |v: &[Vec<Point>], worth: f32| {
            let all = of(v);
            let s = find(&all);
            check(&all, &s[0], &f, [200.0, 280.0], worth, None)
        };
        let ok = see(&graph(&|x| x * x - 2.0, -2.2, 2.2), 1.0);
        assert_eq!(ok.state, State::Right);
        // The right half goes the wrong way.
        let half = see(&graph(&|x| if x < 0.8 { x * x - 2.0 } else { 0.8 * 0.8 - 2.0 + (x - 0.8) * 0.3 }, -2.2, 2.2), 1.0);
        assert_eq!(half.state, State::Wrong);
        assert!(half.wrong.iter().flatten().all(|p| p[0] > 200.0), "{:?}", half.wrong);
        // No ticks, no verdict.
        let bare: Vec<_> = graph(&|x| x * x - 2.0, -2.2, 2.2).into_iter().take(3).collect();
        assert_eq!((see(&bare, 1.0).state, see(&bare, 1.0).wrong.len()), (State::Unread, 0));
        // Drawn to another scale: not called wrong.
        let wide = see(&graph(&|x| ((x * 2.0).powi(2) - 2.0) / 2.0, -1.5, 1.5), 1.0);
        assert_eq!((wide.state, wide.said.as_str()), (State::Unread, "Right if it's 2 per tick"));
    }
}
