//! Help with graphs: tidying ones drawn by hand, drawing them from typed
//! equations, and checking one against the other.
use crate::app::*;
use crate::chrome::CELL;
use crate::draw::{rect, Face, Layer, Rect, Text, EDGE};
use crate::formula::{in_pi, nice, number, Formula, View};
use crate::icons::*;
use crate::model::{page_at, page_rect, Body, Graph, Id, Item, Nib, Note, Point, State, Template, Undo, PAGE_GAP, PAGE_W};
use crate::paper::RULE;
use crate::sketch::{self, worth_name, Check, Sketch, Stroke, WORTHS};
use crate::theme::*;
use crate::tools::Live;
use crate::words;
use std::f64::consts::PI;

/// How long after the pen lifts a graph gets tidied, and how long that takes.
const PAUSE: f64 = 0.7;
const MORPH: f64 = 0.32;
/// How long the offer to undo it stays.
const OFFER: f64 = 4.0;
/// How long to hold an equation before it lifts off the page.
const LIFT: f64 = 0.8;
const SIZE: [f32; 2] = [420.0, 340.0];

type P = [f32; 2];
type Morph = (f64, Vec<(usize, Vec<Point>)>);

/// An equation being carried to a graph.
struct Carry {
    id: i32,
    k: usize,
    at: P,
    onto: Vec<Sketch>,
}

#[derive(Default)]
pub(crate) struct Aid {
    /// Strokes drawn lately, which may yet be tidied.
    fresh: Vec<usize>,
    tidy_at: Option<f64>,
    /// Strokes being tidied, as they were. New ones weren't anything.
    morph: Option<Morph>,
    /// Until when to offer to undo it.
    offer: Option<f64>,
    /// The graph that's open, and where along it is being read.
    open: Option<usize>,
    probe: Option<f64>,
    fingers: Vec<(i32, f32, f32)>,
    moved: f32,
    was: Option<Item>,
    /// An equation being held: who by, which, where, and since when.
    lift: Option<(i32, usize, f32, f32, f64)>,
    carry: Option<Carry>,
    checks: Vec<(usize, Check)>,
    checked: Option<(Id, u32, Template)>,
    /// Cached per-page sketch presence for `offer_graph` while typing equations.
    sketch_present: Option<(Id, u32, usize, bool)>,
    /// Cached graph geometry for unchanged plots, avoiding 600-sample root
    /// finding and label collision sweeps on every frame.
    plot_cache: std::collections::HashMap<PlotKey, std::rc::Rc<Vec<Drawn>>>,
    /// What's being typed is to be graphed.
    pub equation: bool,
}

type PlotKey = (String, [u32; 2], u32, u32, Rgba, [u32; 4], Rgba);

impl Aid {
    pub fn moving(&self) -> bool {
        self.morph.is_some()
    }
    pub fn wake(&self) -> Option<f64> {
        [self.tidy_at, self.offer, self.lift.map(|l| l.4 + LIFT)].into_iter().flatten().reduce(f64::min)
    }
    /// After an undo, nothing drawn so far gets tidied again.
    pub fn forget(&mut self) {
        self.fresh.clear();
        (self.tidy_at, self.morph, self.offer) = (None, None, None);
    }
    /// The pen is down again.
    pub fn starting(&mut self) {
        (self.tidy_at, self.offer) = (None, None);
    }
    /// Fingers are moving the open graph.
    pub(crate) fn holding(&self) -> bool {
        !self.fingers.is_empty()
    }
    pub(crate) fn draw_graph_cached(&mut self, l: &mut Layer, t: &mut Text, g: &Graph, b: Rect, paper: Rgba) {
        let key: PlotKey = (
            g.text.clone(),
            [g.mid[0].to_bits(), g.mid[1].to_bits()],
            g.half.to_bits(),
            g.tall.to_bits(),
            g.color,
            [b.x.to_bits(), b.y.to_bits(), b.w.to_bits(), b.h.to_bits()],
            paper,
        );
        let marks = if let Some(hit) = self.plot_cache.get(&key) {
            std::rc::Rc::clone(hit)
        } else {
            let built = std::rc::Rc::new(g.marks(t, b, paper));
            if self.plot_cache.len() >= 32 {
                self.plot_cache.clear();
            }
            self.plot_cache.insert(key, std::rc::Rc::clone(&built));
            built
        };
        Graph::draw_marks(&marks, l, t);
    }

    /// A graph is open, for moving about in it.
    pub(crate) fn plot_open(&self) -> bool {
        self.open.is_some()
    }

    pub fn lifting(&self) -> bool {
        self.lift.is_some()
    }
    /// Offering something down by the tools.
    pub fn said(&self) -> bool {
        self.offer.is_some()
    }
    /// How this stroke was, and how far it has come, if it's being tidied.
    pub fn morphing(&self, i: usize, now: f64) -> Option<(&[Point], f32)> {
        let (start, all) = self.morph.as_ref()?;
        let (_, from) = all.iter().find(|m| m.0 == i)?;
        let k = ((now - start) / MORPH).clamp(0.0, 1.0) as f32;
        Some((from, 1.0 - (1.0 - k).powi(3)))
    }
}

/// Part of the way from one stroke to another.
pub(crate) fn between(from: &[Point], to: &[Point], k: f32) -> Vec<Point> {
    let (n, m) = (from.len() - 1, to.len() - 1);
    to.iter()
        .enumerate()
        .map(|(i, b)| {
            let f = i as f32 / m.max(1) as f32 * n as f32;
            let (a, c) = (from[f as usize], from[(f as usize + 1).min(n)]);
            let t = f.fract();
            let mix = |a: f32, c: f32, b: f32| (a + (c - a) * t) * (1.0 - k) + b * k;
            Point { x: mix(a.x, c.x, b.x), y: mix(a.y, c.y, b.y), r: mix(a.r, c.r, b.r) }
        })
        .collect()
}

// ---- a graph on the page ----

/// What a graph is made of, for the screen and for a PDF.
#[derive(Clone)]
pub(crate) enum Drawn {
    /// Filled, and outlined.
    Box(Rect, Rgba, Rgba),
    Path(Vec<P>, f32, Rgba),
    /// Filled, and outlined.
    Dot(P, f32, Rgba, Rgba),
    Word(P, f32, Rgba, String),
}

impl Graph {
    /// Shows the parts worth seeing.
    pub fn of(text: &str, color: Rgba, b: Rect) -> Option<Graph> {
        let f = Formula::read(text)?;
        let (waves, wide) = (f.waves(), if f.waves() { 2.0 * PI } else { 10.0 });
        let mut marks = f.marks(-wide, wide);
        let start = f.at(0.0);
        if start.is_finite() {
            marks.push([0.0, start]);
        }
        let least = if waves { 2.1 * PI } else { 5.0 };
        let pad = 1.22;
        if waves {
            // As much of it on one side as the other.
            marks.retain(|m| m[0].abs() < wide * 0.9);
        }
        let lo = marks.iter().map(|m| m[0] * pad).fold(-least, f64::min);
        let hi = marks.iter().map(|m| m[0] * pad).fold(least, f64::max);
        let half = (hi - lo) / 2.0;
        // The same scale both ways if that shows everything, else squashed.
        let reach = half * (b.h / b.w) as f64;
        let (low, high) = marks.iter().fold((0.0f64, 0.0f64), |(l, h), m| (l.min(m[1]), h.max(m[1])));
        let more = (high - low) * (pad - 1.0);
        let (low, high) = (if low < 0.0 { low - more } else { 0.0 }, if high > 0.0 { high + more } else { 0.0 });
        let (mut y, mut tall) = (0.0, 1.0);
        if low < -reach || high > reach {
            let need = (high - low) / 2.0 + more * 0.5;
            y = (low + high) / 2.0;
            tall = if need > reach { nice(need / reach) } else { 1.0 };
        } else if waves && low.abs().max(high.abs()) > 1e-3 {
            tall = nice(marks.iter().fold(0.0, |m, p| p[1].abs().max(m)) * 1.1 / reach).min(1.0);
        }
        Some(Graph { text: text.trim().into(), mid: [((lo + hi) / 2.0) as f32, y as f32], half: half as f32, tall: tall as f32, color })
    }

    /// Its equation changed. Keeps looking where it was, if you'd moved it.
    pub fn retitle(&mut self, text: &str, b: Rect) {
        let auto = Graph::of(&self.text, self.color, b);
        if auto.as_ref() == Some(self) {
            if let Some(g) = Graph::of(text, self.color, b) {
                *self = g;
            }
        }
        self.text = text.into();
    }

    pub fn view(&self, b: Rect) -> View {
        let one = b.w / (2.0 * self.half);
        let one = [one, one / self.tall];
        View { at: [b.x + b.w / 2.0 - self.mid[0] * one[0], b.y + b.h / 2.0 + self.mid[1] * one[1]], one }
    }

    /// Zooms about a point on the page.
    pub fn zoom(&mut self, b: Rect, at: P, by: f32) {
        if !by.is_finite() || by <= 0.0 {
            return;
        }
        let [x, y] = self.view(b).read(at);
        let half = (self.half / by).clamp(0.05, 2000.0);
        let k = half / self.half;
        self.half = half;
        self.mid = [x as f32 + (self.mid[0] - x as f32) * k, y as f32 + (self.mid[1] - y as f32) * k];
    }

    /// How far it is from one grid line to the next, each way.
    fn steps(&self, f: &Formula, b: Rect) -> ([f64; 2], bool) {
        let reach = (self.half * b.h / b.w * self.tall) as f64;
        let in_pi = f.waves() && (2.0..24.0).contains(&self.half);
        let across = if in_pi { PI / 2.0 * if self.half > 10.0 { 2.0 } else { 1.0 } } else { nice(self.half as f64 / 5.5) };
        ([across, nice(reach / 4.5)], in_pi)
    }

    pub(crate) fn marks(&self, t: &Text, b: Rect, paper: Rgba) -> Vec<Drawn> {
        let ink = seen(INK, paper);
        let u = b.w / SIZE[0];
        let mut out = vec![Drawn::Box(b, paper, mix(paper, ink, 0.35))];
        let Some(f) = Formula::read(&self.text) else { return out };
        let v = self.view(b);
        let c = seen(self.color, paper);
        let (steps, pi) = self.steps(&f, b);
        let [x0, y1] = v.read([b.x, b.y]);
        let [x1, y0] = v.read([b.right(), b.bottom()]);
        let size = 13.0 * u;
        let soft = mix(paper, ink, 0.6);
        // Labels stay on the edge when their axis is out of sight.
        let o = [v.at[0].clamp(b.x, b.right()), v.at[1].clamp(b.y, b.bottom())];
        let curve = f.curve(v, b);
        let dots: Vec<P> = f.marks(x0, x1).into_iter().map(|m| v.put(m[0], m[1])).filter(|p| b.grow(-5.0).has(p[0], p[1])).take(24).collect();
        // Numbers go wherever the curve doesn't.
        let clear = |r: &Rect| {
            let hit = |s: &[P]| {
                if s[0][0].max(s[1][0]) < r.x
                    || s[0][0].min(s[1][0]) > r.right()
                    || s[0][1].max(s[1][1]) < r.y
                    || s[0][1].min(s[1][1]) > r.bottom()
                {
                    return false;
                }
                let n = ((s[1][0] - s[0][0]).hypot(s[1][1] - s[0][1]) / 3.0).ceil() as i32;
                (0..=n).any(|i| {
                    let t = i as f32 / n.max(1) as f32;
                    r.has(s[0][0] + (s[1][0] - s[0][0]) * t, s[0][1] + (s[1][1] - s[0][1]) * t)
                })
            };
            !dots.iter().any(|d| r.grow(4.0 * u).has(d[0], d[1])) && !curve.iter().any(|c| c.windows(2).any(hit))
        };
        let (mut lines, mut names) = (Vec::new(), Vec::new());
        for (k, lo, hi) in [(0, x0, x1), (1, y0, y1)] {
            let (from, to) = ((lo / steps[k]).ceil() as i64, (hi / steps[k]).floor() as i64);
            for i in (from..=to).take(60) {
                let at = i as f64 * steps[k];
                let p = v.put(at, at)[k];
                let (near, far) = if k == 0 { (p - b.x, b.right() - p) } else { (p - b.y, b.bottom() - p) };
                if near.min(far) > 1.0 {
                    let ends = if k == 0 { vec![[p, b.y], [p, b.bottom()]] } else { vec![[b.x, p], [b.right(), p]] };
                    lines.push(Drawn::Path(ends, 1.0, mix(paper, ink, 0.12)));
                }
                if i == 0 || near.min(far) < size * 1.1 {
                    continue;
                }
                let s = if k == 0 && pi { in_pi(at) } else { number(at) };
                let w = t.width(Face::Regular, size, &s);
                let gap = size * 0.45;
                let (low, high, mid) = (o[1] + size * 1.25, o[1] - gap, p + size * 0.36);
                let spots = if k == 0 {
                    vec![[p - w / 2.0, low], [p - w / 2.0, high], [p + gap, low], [p + gap, high]]
                } else {
                    vec![[o[0] - w - gap, mid], [o[0] + gap, mid]]
                };
                let fits = |q: &&P| {
                    let r = rect(q[0] - 2.0, q[1] - size * 0.8, w + 4.0, size * 0.9);
                    b.has(r.x, r.y) && b.has(r.right(), r.bottom()) && clear(&r)
                };
                if let Some(q) = spots.iter().find(fits) {
                    names.push(Drawn::Word(*q, size, soft, s));
                }
            }
        }
        out.extend(lines);
        if o[1] == v.at[1] {
            out.push(Drawn::Path(vec![[b.x, o[1]], [b.right(), o[1]]], 1.6, mix(paper, ink, 0.7)));
        }
        if o[0] == v.at[0] {
            out.push(Drawn::Path(vec![[o[0], b.y], [o[0], b.bottom()]], 1.6, mix(paper, ink, 0.7)));
        }
        out.extend(names);
        out.extend(curve.into_iter().map(|p| Drawn::Path(p, 3.2 * u.sqrt(), c)));
        out.extend(dots.into_iter().map(|p| Drawn::Dot(p, 4.6 * u.sqrt(), paper, c)));
        out
    }

    pub(crate) fn draw_marks(marks: &[Drawn], l: &mut Layer, t: &mut Text) {
        for m in marks {
            match m {
                Drawn::Box(r, c, e) => l.round(*r, 6.0, 1.5, *c, *e),
                Drawn::Path(p, w, c) => l.path(p, *w, *c),
                Drawn::Dot(p, r, c, e) => l.round(rect(p[0] - r, p[1] - r, 2.0 * r, 2.0 * r), *r, r * 0.45, *c, *e),
                Drawn::Word(p, size, c, s) => {
                    l.text(t, Face::Regular, *size, p[0], p[1], *c, s);
                }
            }
        }
    }

    pub fn draw(&self, l: &mut Layer, t: &mut Text, b: Rect, paper: Rgba) {
        let marks = self.marks(t, b, paper);
        Self::draw_marks(&marks, l, t);
    }
}

// ---- in the app ----

/// Pen strokes on a page.
fn strokes(n: &Note, page: usize) -> Vec<Stroke<'_>> {
    let here = |i: &Item| i.alive && matches!(i.body, Body::Ink { nib, .. } if nib != Nib::Marker) && page_at(i.middle()[1]) == page;
    n.items().iter().enumerate().filter(|(_, i)| here(i)).map(|(k, i)| (k, i.points())).collect()
}

fn dashes(l: &mut Layer, p: &[P], w: f32, dash: f32, c: Rgba) {
    let mut gone = 0.0f32;
    for s in p.windows(2) {
        let long = (s[1][0] - s[0][0]).hypot(s[1][1] - s[0][1]);
        let at = |d: f32| [s[0][0] + (s[1][0] - s[0][0]) * d / long, s[0][1] + (s[1][1] - s[0][1]) * d / long];
        let mut d = 0.0;
        while d < long {
            let phase = (gone + d).rem_euclid(dash * 2.0);
            let left = (if phase < dash { dash - phase } else { 2.0 * dash - phase }).max(0.01);
            let end = (d + left).min(long);
            if phase < dash {
                l.capsule(at(d), at(end), w / 2.0, w / 2.0, c);
            }
            d = end;
        }
        gone += long;
    }
}

fn outline(r: Rect) -> [P; 5] {
    [[r.x, r.y], [r.right(), r.y], [r.right(), r.bottom()], [r.x, r.bottom()], [r.x, r.y]]
}

impl App {
    /// What text box `k` says, if it's an equation.
    pub(crate) fn equation(&self, k: usize) -> Option<(String, Formula)> {
        let i = self.note()?.items().get(k).filter(|i| i.alive)?;
        let Body::Words { text, .. } = &i.body else { return None };
        Some((text.trim().into(), Formula::read(text)?))
    }

    /// Where its writing is. The box itself is much wider.
    fn written(&self, i: &Item) -> Rect {
        let Body::Words { text, size, look, ticks, .. } = &i.body else { return i.bounds };
        let b = i.bounds;
        let runs = words::runs(&self.scene.text, text, *size, look, *ticks, b.w, false);
        let x = runs.iter().map(|r| r.x).fold(f32::MAX, f32::min).min(b.w);
        let w = runs.iter().map(|r| r.x + r.w).fold(0.0, f32::max);
        rect(b.x + x, b.y, (w - x).max(size * 1.0), b.h)
    }

    fn equation_at(&self, x: f32, y: f32) -> Option<usize> {
        let n = self.note()?;
        (0..n.items().len()).rev().find(|&k| n.items()[k].alive && matches!(n.items()[k].body, Body::Words { .. }) && self.written(&n.items()[k]).grow(10.0).has(x, y)).filter(|&k| self.equation(k).is_some())
    }

    // ---- tidying ----

    /// A pen stroke was just drawn.
    pub(crate) fn drew(&mut self, id: usize) {
        if self.shelf.prefs.graphs {
            self.aid.fresh.push(id);
            self.aid.tidy_at = Some(self.now + PAUSE);
        }
    }

    pub(crate) fn aid_frame(&mut self) {
        let now = self.now;
        if self.aid.tidy_at.is_some_and(|t| now >= t) {
            self.aid.tidy_at = None;
            if self.live.is_none() {
                self.tidy_graphs();
            }
        }
        if let Some((start, _)) = &self.aid.morph {
            if now >= start + MORPH {
                self.aid.morph = None;
            }
            self.ink_stale = true;
        }
        if self.aid.offer.is_some_and(|t| now >= t) {
            self.aid.offer = None;
        }
        if let Some((id, k, x, y, _)) = self.aid.lift.filter(|l| now >= l.4 + LIFT) {
            self.aid.lift = None;
            let Some(n) = self.note() else { return };
            let Some(item) = n.items().get(k).filter(|i| i.alive) else { return };
            let onto = sketch::find(&strokes(n, page_at(item.bounds.y)));
            self.cancel();
            self.forget_touches();
            self.aid.carry = Some(Carry { id, k, at: [x, y], onto });
            self.dirty = true;
        }
    }

    /// Aborts any active graph drag, equation lift/carry, or tidy offer so
    /// undo/redo/leave/back never index stale items or commit corrupted swaps.
    pub(crate) fn cancel_aid(&mut self) {
        if let (Some(k), Some(was)) = (self.aid.open, self.aid.was.take()) {
            if let Some(n) = self.note_mut() {
                if let Some(slot) = n.items_mut().get_mut(k) {
                    *slot = was;
                }
            }
        }
        self.aid.fingers.clear();
        self.aid.lift = None;
        self.aid.carry = None;
        self.aid.forget();
    }

    fn tidy_graphs(&mut self) {
        let now = self.now;
        let fresh = std::mem::take(&mut self.aid.fresh);
        let Some(n) = self.note_mut() else { return };
        let fresh: Vec<usize> = fresh.into_iter().filter(|&k| n.items().get(k).is_some_and(|i| i.alive)).collect();
        let mut pages: Vec<usize> = fresh.iter().map(|&k| page_at(n.items()[k].middle()[1])).collect();
        pages.sort_unstable();
        pages.dedup();
        let (mut swap, mut morph) = (Vec::new(), Vec::new());
        for page in pages {
            let Some(t) = sketch::tidy(&strokes(n, page), &|k| fresh.contains(&k)) else { continue };
            let items = n.items_mut();
            for (k, points) in t.lines {
                let was = items[k].clone();
                morph.push((k, was.points().to_vec()));
                swap.push((k, was));
                items[k].retrace(points);
            }
            for (like, points) in t.labels {
                let mut i = Item { reading: None, ..items[like].clone() };
                i.retrace(points);
                let k = items.len();
                swap.push((k, Item { alive: false, ..i.clone() }));
                morph.push((k, Vec::new()));
                items.push(i);
            }
        }
        let kept = fresh.into_iter().filter(|k| swap.iter().all(|s| s.0 != *k)).collect();
        if !swap.is_empty() {
            n.record(Undo::Swap(swap));
            self.selection = None;
            self.ink_changed();
            self.aid.morph = Some((now, morph));
            self.aid.offer = Some(now + OFFER);
        }
        self.aid.fresh = kept;
    }

    // ---- graphs of equations ----

    /// Somewhere free for something this big, next to `by` if there's room.
    fn free_spot(&self, n: &Note, by: Rect, w: f32, h: f32) -> Rect {
        let page = page_at(by.y);
        let taken: Vec<Rect> = n.live_items().filter(|i| !matches!(i.body, Body::Link { .. })).map(|i| self.written(i)).collect();
        let frames: Vec<Rect> = n
            .alive()
            .filter(|&q| !n.questions[q].auto)
            .map(|q| n.questions[q].frame)
            .collect();
        let free = |r: &Rect| {
            let room = page_rect(page_at(r.y)).grow(-16.0);
            let on = r.x >= room.x && r.right() <= room.right() && r.y >= room.y && r.bottom() <= room.bottom();
            // All in a question, or all out of it.
            let cut = |f: &Rect| f.overlaps(r) && !(f.has(r.x, r.y) && f.has(r.right() - 1.0, r.bottom() - 1.0) && f.has(by.x + 1.0, by.y + 1.0));
            on && !taken.iter().any(|t| t.grow(8.0).overlaps(r)) && !frames.iter().any(cut)
        };
        let near = [[by.right() + 28.0, by.y], [by.x, by.bottom() + 20.0], [by.x - 28.0 - w, by.y], [by.x, by.y - 20.0 - h]];
        let columns = [by.right() + 28.0, by.x, 60.0, (PAGE_W - w) / 2.0, PAGE_W - 60.0 - w];
        let down = (0..).map(|i| by.y + i as f32 * 24.0).take_while(|y| page_at(*y) <= page + 1).flat_map(|y| columns.map(|x| [x, y]));
        near.into_iter().chain(down).map(|p| rect(p[0], p[1], w, h)).find(free).unwrap_or_else(|| rect((PAGE_W - w) / 2.0, n.bottom() + PAGE_GAP + 60.0, w, h))
    }

    fn graph_of(&self, k: usize) -> Option<usize> {
        let n = self.note()?;
        let (text, _) = self.equation(k)?;
        let page = page_at(n.items()[k].bounds.y);
        (0..n.items().len()).find(|&i| n.items()[i].alive && matches!(&n.items()[i].body, Body::Graph(g) if g.text == text) && page_at(n.items()[i].bounds.y) == page)
    }

    pub(crate) fn graph_it(&mut self, k: usize) {
        self.selection = None;
        if let Some(i) = self.graph_of(k) {
            return self.open_plot(i);
        }
        let Some((text, _)) = self.equation(k) else { return };
        let Some(n) = self.note() else { return };
        let by = self.written(&n.items()[k]);
        let r = self.free_spot(n, by, SIZE[0], SIZE[1]);
        let c = self.shelf.kit.color;
        // Axes are black, so the curve isn't.
        let grey = c[0].max(c[1]).max(c[2]) - c[0].min(c[1]).min(c[2]) < 40;
        let Some(g) = Graph::of(&text, if grey { COBALT } else { c }, r) else { return };
        let Some(n) = self.note_mut() else { return };
        let i = n.add(Item::new(Body::Graph(g), r));
        self.ink_changed();
        self.open_plot(i);
        // All of it in view.
        let b = self.camera.to_screen(r);
        let (top, low) = (self.head() + 16.0, self.h - self.foot() - 84.0);
        let dy = if b.bottom() > low { (low - b.bottom()).max(top - b.y) } else { (top - b.y).max(0.0) };
        if dy != 0.0 {
            self.glide(dy);
        }
    }

    /// Starts an equation, to be graphed once it's typed.
    fn type_equation(&mut self) {
        let Some(n) = self.note() else { return };
        let z = self.camera;
        let [x, y] = z.to_world(60.0, self.head() + 40.0);
        let [x, y] = [x.max(60.0), y.clamp(60.0, n.bottom())];
        let spot = self.free_spot(n, rect(x, y, 0.0, 0.0), 300.0, 70.0);
        // A box of its own: a short title's box reaches across the page.
        self.edit_words(None, spot.x + 1.0, spot.y + 30.0, None);
        if let Some(Typing { field: Field::Words(k, _), text, caret }) = &mut self.typing {
            *text = "y = ".into();
            *caret = 4;
            let k = *k;
            self.aid.equation = true;
            self.set_words(k, "y = ".into());
            // A suggestion must never land inside an equation.
            self.asks.push(Ask::Keyboard(Keys::Literal));
        }
    }

    /// The graph that's open, if it's still there.
    fn plot(&self) -> Option<usize> {
        let k = self.aid.open?;
        let i = self.note()?.items().get(k)?;
        (i.alive && matches!(i.body, Body::Graph(_))).then_some(k)
    }

    fn open_plot(&mut self, k: usize) {
        self.selection = None;
        (self.aid.open, self.aid.probe) = (Some(k), None);
        self.dirty = true;
    }

    pub(crate) fn open_plot_at(&mut self, x: f32, y: f32) -> bool {
        let Some(n) = self.note() else { return false };
        let Some(k) = (0..n.items().len()).rev().find(|&k| n.items()[k].alive && matches!(n.items()[k].body, Body::Graph(_)) && n.items()[k].bounds.has(x, y)) else { return false };
        self.open_plot(k);
        true
    }

    /// Changes how a graph is looked at.
    fn turn_plot(&mut self, k: usize, change: impl FnOnce(&mut Graph, Rect)) {
        let Screen::Note(i) = self.screen else { return };
        let item = &mut self.notes[i].items_mut()[k];
        let b = item.bounds;
        if let Body::Graph(g) = &mut item.body {
            change(g, b);
        }
        self.touch(i);
    }

    /// As `turn_plot`, as a step that can be undone.
    fn step_plot(&mut self, change: impl FnOnce(&mut Graph, Rect)) {
        let (Some(k), Some(n)) = (self.plot(), self.note()) else { return };
        let was = n.items()[k].clone();
        self.turn_plot(k, change);
        self.keep_plot(k, was);
    }

    fn keep_plot(&mut self, k: usize, was: Item) {
        if let Some(n) = self.note_mut().filter(|n| n.items()[k] != was) {
            n.record(Undo::Swap(vec![(k, was)]));
            self.ink_changed();
        }
    }

    pub(crate) fn zoom_plot_at(&mut self, x: f32, y: f32, by: f32) -> bool {
        let Some(k) = self.plot() else { return false };
        let at = self.camera.to_world(x, y);
        if !self.notes_item(k).is_some_and(|i| i.bounds.has(at[0], at[1])) {
            return false;
        }
        self.step_plot(|g, b| g.zoom(b, at, by));
        true
    }

    fn notes_item(&self, k: usize) -> Option<&Item> {
        self.note()?.items().get(k)
    }

    /// Puts things back as they were before the fingers came down.
    pub(crate) fn drop_plot(&mut self) {
        self.aid.fingers.clear();
        (self.aid.lift, self.aid.carry) = (None, None);
        if let (Some(k), Some(was)) = (self.plot(), self.aid.was.take()) {
            if let Some(n) = self.note_mut() {
                n.items_mut()[k] = was;
            }
        }
    }

    /// Cancels an active plot interaction only when `id` participated in it.
    pub(crate) fn drop_plot_pointer(&mut self, id: i32) {
        if self.aid.fingers.iter().any(|f| f.0 == id)
            || self.aid.lift.is_some_and(|l| l.0 == id)
            || self.aid.carry.as_ref().is_some_and(|c| c.id == id)
        {
            self.drop_plot();
        }
    }

    // ---- touching ----

    /// Something came down on the page. True if that's all there is to it.
    pub(crate) fn aid_down(&mut self, p: &Pointer) -> bool {
        let at = self.camera.to_world(p.x, p.y);
        self.aid.lift = None;
        if let Some(k) = self.plot() {
            let inside = self.notes_item(k).is_some_and(|i| i.bounds.has(at[0], at[1]));
            if inside && p.kind != Kind::Eraser {
                if self.aid.fingers.is_empty() {
                    (self.aid.moved, self.aid.was) = (0.0, self.notes_item(k).cloned());
                }
                self.aid.fingers.retain(|f| f.0 != p.id);
                self.aid.fingers.push((p.id, p.x, p.y));
                return true;
            }
            if self.aid.fingers.is_empty() {
                self.aid.open = None;
            }
            // Putting it down is all a finger's tap does.
            if p.kind == Kind::Finger {
                self.tap_taken(p);
                return true;
            }
        }
        let busy = self.live.is_some() || self.reading || self.focus.is_some() && p.kind == Kind::Finger;
        let idle = p.kind == Kind::Finger || !matches!(self.tool, Tool::Eraser | Tool::Question) && p.kind != Kind::Eraser;
        if !busy && idle && !self.on_selection(p.x, p.y) {
            if let Some(k) = self.equation_at(at[0], at[1]) {
                let n = self.note().expect("a note");
                if !sketch::find(&strokes(n, page_at(n.items()[k].bounds.y))).is_empty() {
                    self.aid.lift = Some((p.id, k, p.x, p.y, self.now));
                }
            }
        }
        false
    }

    /// Moving about in a graph, or carrying an equation.
    pub(crate) fn aid_pointer(&mut self, p: &Pointer) -> bool {
        if let Some((_, _, x, y, _)) = self.aid.lift {
            let still = p.phase == Phase::Move && (p.x - x).hypot(p.y - y) < 12.0;
            // A palm may come and go. The same finger may not.
            if !still && (self.aid.lift.is_some_and(|l| l.0 == p.id) || p.kind != Kind::Finger) {
                self.aid.lift = None;
            }
        }
        if let Some(c) = &mut self.aid.carry {
            if c.id == p.id {
                self.dirty = true;
                match p.phase {
                    Phase::Down | Phase::Move => c.at = [p.x, p.y],
                    Phase::Up => {
                        let c = self.aid.carry.take().expect("carrying");
                        let [x, y] = self.camera.to_world(p.x, p.y);
                        if let Some(s) = c.onto.iter().find(|s| s.area.grow(16.0).has(x, y)) {
                            self.link(c.k, s.area, [x, y]);
                        }
                    }
                    Phase::Cancel => self.aid.carry = None,
                }
            }
            if p.kind != Kind::Finger {
                self.last_pen = self.now;
            }
            return true;
        }
        let Some(f) = self.aid.fingers.iter().position(|f| f.0 == p.id) else { return false };
        let Some(k) = self.plot() else {
            self.aid.fingers.clear();
            return false;
        };
        match p.phase {
            Phase::Down | Phase::Cancel => return false,
            Phase::Move => {
                let was = self.aid.fingers[f];
                let far = (p.x - was.1).hypot(p.y - was.2);
                // A tap may wander a little.
                if self.aid.moved + far < 8.0 {
                    return true;
                }
                self.aid.moved += far;
                self.aid.fingers[f] = (p.id, p.x, p.y);
                let z = self.camera.zoom;
                let other = self.aid.fingers.iter().find(|o| o.0 != p.id).copied();
                let share = if other.is_some() { 0.5 } else { 1.0 };
                let d = [(p.x - was.1) / z * share, (p.y - was.2) / z * share];
                let pinch = other.map(|o| {
                    let far = |x: f32, y: f32| (x - o.1).hypot(y - o.2).max(20.0);
                    (self.camera.to_world((p.x + o.1) / 2.0, (p.y + o.2) / 2.0), far(p.x, p.y) / far(was.1, was.2))
                });
                self.turn_plot(k, |g, b| {
                    let one = g.view(b).one;
                    g.mid = [g.mid[0] - d[0] / one[0], g.mid[1] + d[1] / one[1]];
                    if let Some((at, by)) = pinch {
                        g.zoom(b, at, by);
                    }
                });
            }
            Phase::Up => {
                self.aid.fingers.remove(f);
                if self.aid.fingers.is_empty() {
                    let was = self.aid.was.take();
                    if self.aid.moved < 8.0 {
                        self.read_plot(k, p);
                    } else if let Some(was) = was {
                        self.keep_plot(k, was);
                    }
                }
            }
        }
        if p.kind != Kind::Finger {
            self.last_pen = self.now;
        }
        self.dirty = true;
        true
    }

    /// Reads the graph where it was tapped.
    fn read_plot(&mut self, k: usize, p: &Pointer) {
        let at = self.camera.to_world(p.x, p.y);
        let z = self.camera.zoom;
        let Some(i) = self.notes_item(k) else { return };
        let Body::Graph(g) = &i.body else { return };
        let (v, b) = (g.view(i.bounds), i.bounds);
        let Some(f) = Formula::read(&g.text) else { return };
        let x = v.read(at)[0];
        let [lo, hi] = [b.x, b.right()].map(|x| v.read([x, 0.0])[0]);
        // Roots and turns are easy to hit.
        let close = |m: &[f64; 2]| (v.put(m[0], m[1])[0] - at[0]).abs() * z < 14.0;
        let mark = f.marks(lo, hi).into_iter().filter(close).min_by(|a, b| (a[0] - x).abs().total_cmp(&(b[0] - x).abs()));
        self.aid.probe = Some(mark.map_or(x, |m| m[0])).filter(|x| f.at(*x).is_finite());
    }

    pub(crate) fn tap_aid(&mut self, h: Hit) {
        let Screen::Note(i) = self.screen else { return };
        match h {
            Hit::Plot(k) => self.open_plot(k),
            Hit::PlotIn | Hit::PlotOut => {
                let by = if h == Hit::PlotIn { 1.5 } else { 1.0 / 1.5 };
                // About what's being read, or the middle.
                let at = self.aid.probe;
                self.step_plot(|g, b| {
                    let v = g.view(b);
                    let y = at.and_then(|x| Formula::read(&g.text).map(|f| f.at(x)));
                    let at = at.zip(y).map(|(x, y)| v.put(x, y)).filter(|p| b.has(p[0], p[1]));
                    g.zoom(b, at.unwrap_or([b.x + b.w / 2.0, b.y + b.h / 2.0]), by);
                });
            }
            Hit::PlotFit => self.step_plot(|g, b| {
                if let Some(n) = Graph::of(&g.text, g.color, b) {
                    *g = n;
                }
            }),
            Hit::PlotMove => {
                if let Some(k) = self.plot() {
                    self.aid.open = None;
                    self.tool = Tool::Lasso;
                    self.select(vec![k]);
                }
            }
            Hit::PlotDrop => {
                if let Some(k) = self.plot() {
                    self.aid.open = None;
                    self.select(vec![k]);
                    self.delete_selected();
                }
            }
            Hit::Equation => self.type_equation(),
            Hit::GraphIt(k) => self.graph_it(k),
            Hit::CheckIt(k) => {
                let n = &self.notes[i];
                let b = self.written(&n.items()[k]);
                let far = |s: &Sketch| (s.area.x + s.area.w / 2.0 - b.x).hypot(s.area.y + s.area.h / 2.0 - b.y);
                let all = strokes(n, page_at(b.y));
                let Some(s) = sketch::find(&all).into_iter().min_by(|a, b| far(a).total_cmp(&far(b))) else { return };
                // The last curve drawn.
                let on = s.curves.last().and_then(|c| n.items()[*c].points().get(n.items()[*c].points().len() / 2)).map_or(s.origin, |p| [p.x, p.y]);
                self.link(k, s.area, on);
            }
            Hit::Worth(k) => {
                let n = &mut self.notes[i];
                let was = n.items()[k].clone();
                if let Body::Link { worth, .. } = &mut n.items_mut()[k].body {
                    let at = WORTHS.iter().position(|w| w == worth).unwrap_or(0);
                    *worth = WORTHS[(at + 1) % WORTHS.len()];
                }
                n.record(Undo::Swap(vec![(k, was)]));
                self.ink_changed();
            }
            Hit::Unlink(k) => {
                let n = &mut self.notes[i];
                n.items_mut()[k].alive = false;
                n.record(Undo::Flip(vec![k]));
                self.ink_changed();
            }
            Hit::UndoTidy => self.undo(),
            _ => {}
        }
    }

    // ---- checking ----

    /// Says the graph in `area` should be of equation `k`.
    fn link(&mut self, k: usize, area: Rect, on: P) {
        let Some((text, f)) = self.equation(k) else { return };
        let Some(n) = self.note_mut() else { return };
        let old = |i: &Item| i.alive && matches!(i.body, Body::Link { .. }) && i.bounds.overlaps(&area);
        let mut ids: Vec<usize> = (0..n.items().len()).filter(|&i| old(&n.items()[i])).collect();
        let items = n.items_mut();
        ids.iter().for_each(|&i| items[i].alive = false);
        let at = [((on[0] - area.x) / area.w).clamp(0.0, 1.0), ((on[1] - area.y) / area.h).clamp(0.0, 1.0)];
        let worth = if f.waves() { std::f32::consts::FRAC_PI_2 } else { 1.0 };
        ids.push(n.place(Item::new(Body::Link { text, at, worth }, area)));
        n.record(Undo::Flip(ids));
        self.ink_changed();
    }

    /// Looks again at every graph that has an equation, if anything changed.
    pub(crate) fn check_graphs(&mut self, id: usize) {
        let n = &self.notes[id];
        if self.aid.checked == Some((n.id, n.rev(), n.template)) {
            return;
        }
        let mut out = Vec::new();
        for (k, i) in n.items().iter().enumerate().filter(|(_, i)| i.alive) {
            let Body::Link { text, at, worth } = &i.body else { continue };
            let Some(f) = Formula::read(text) else { continue };
            let page = page_at(i.bounds.y + i.bounds.h / 2.0);
            let typed = n.live_items().any(|w| matches!(&w.body, Body::Words { text: t, .. } if t.trim() == text) && page_at(w.bounds.y) == page);
            if !typed {
                continue;
            }
            let all = strokes(n, page);
            let drop = [i.bounds.x + at[0] * i.bounds.w, i.bounds.y + at[1] * i.bounds.h];
            let Some(s) = sketch::find(&all).into_iter().find(|s| s.area.grow(20.0).has(drop[0], drop[1])) else { continue };
            let square = match n.template {
                _ if n.pages[page.min(n.pages.len() - 1)].back.is_some() => None,
                Template::Grid => Some(RULE),
                Template::Graph => Some(PAGE_W / 47.0),
                _ => None,
            };
            out.push((k, sketch::check(&all, &s, &f, drop, *worth, square)));
        }
        self.aid.checked = Some((n.id, n.rev(), n.template));
        self.aid.checks = out;
    }

    /// How a linked graph compares with its equation.
    pub fn checks(&self) -> Vec<(State, String)> {
        self.aid.checks.iter().map(|(_, c)| (c.state, c.said.clone())).collect()
    }

    // ---- drawing ----

    pub(crate) fn draw_aid(&mut self, id: usize, chrome: f32) {
        let moving = matches!(self.live, Some((_, Live::Grab { .. })));
        let on = chrome > 0.5 && !self.reading;
        if !moving {
            self.draw_checks(id, on);
        }
        if !self.reading {
            self.draw_plots(id, on && !moving);
        }
        if self.aid.carry.is_some() {
            return self.draw_carry(id);
        }
        if !on {
            return;
        }
        if let Some(Typing { field: Field::Words(k, _), .. }) = &self.typing {
            self.offer_graph(*k);
        }
        if self.aid.offer.is_some() {
            let t = &mut self.scene.text;
            let w = 24.0 + t.width(Face::Regular, 16.0, "Tidied") + 21.0 + t.width(Face::SemiBold, 16.0, "Undo") + 24.0;
            let up = if self.focus.is_some() { 72.0 } else { 0.0 };
            let b = rect(((self.w - w) / 2.0).round(), (self.floor() - 62.0).min(self.h - 92.0) - up, w, 46.0);
            let l = &mut self.scene.ui;
            l.raised(b, 14.0, CARD);
            let x = l.text(&mut self.scene.text, Face::Regular, 16.0, b.x + 24.0, b.y + 28.0, SOFT, "Tidied");
            l.fill(rect(x + 10.0, b.y + 13.0, 1.0, 20.0), LINE);
            l.text(&mut self.scene.text, Face::SemiBold, 16.0, x + 21.0, b.y + 28.0, TEXT, "Undo");
            self.hit(b, Hit::UndoTidy);
        }
    }

    /// Under an equation as it's typed: what can be done with it.
    fn offer_graph(&mut self, k: usize) {
        if self.equation(k).is_none() {
            return;
        }
        let Some((note_id, note_rev, page, written_box)) = self.note().and_then(|n| {
            let i = n.items().get(k)?;
            Some((n.id, n.rev(), page_at(i.bounds.y), self.written(i).grow(10.0)))
        }) else {
            return;
        };
        let has_sketch = match self.aid.sketch_present {
            Some((nid, rev, p, present)) if nid == note_id && rev == note_rev && p == page => present,
            _ => {
                let present = self.note().is_some_and(|n| !sketch::find(&strokes(n, page)).is_empty());
                self.aid.sketch_present = Some((note_id, note_rev, page, present));
                present
            }
        };
        let mut all = vec![(GRAPH, "Graph it", Hit::GraphIt(k))];
        if has_sketch {
            all.push((CHECK, "Check my graph", Hit::CheckIt(k)));
        }
        let b = self.camera.to_screen(written_box);
        let wide: f32 = all.iter().map(|a| self.scene.text.width(Face::SemiBold, 16.0, a.1) + 62.0 + 10.0).sum();
        let mut x = b.x.clamp(12.0, (self.w - wide - 12.0).max(12.0));
        for (glyph, name, hit) in all {
            let w = self.scene.text.width(Face::SemiBold, 16.0, name) + 62.0;
            let r = rect(x, b.bottom() + 14.0, w, 44.0);
            let l = &mut self.scene.ui;
            l.raised(r, 14.0, CARD);
            icon(l, glyph, r.x + 26.0, r.y + 22.0, 0.85, TEXT);
            l.text(&mut self.scene.text, Face::SemiBold, 16.0, r.x + 44.0, r.y + 28.0, TEXT, name);
            self.hit(r, hit);
            x += w + 10.0;
        }
    }

    fn draw_plots(&mut self, id: usize, on: bool) {
        let (z, open) = (self.camera.zoom, self.plot());
        let n = &self.notes[id];
        let view = rect(0.0, self.head(), self.w, self.h);
        let closed: Vec<(usize, Rect)> = n.items().iter().enumerate().filter(|(k, i)| i.alive && matches!(i.body, Body::Graph(_)) && Some(*k) != open).map(|(k, i)| (k, self.camera.to_screen(i.bounds))).collect();
        for (k, b) in closed {
            // A way in for pens, which only draw on the page.
            let taken = self.selection.as_ref().is_some_and(|s| s.ids.contains(&k));
            if on && !taken && b.w > 120.0 && b.overlaps(&view) {
                let c = rect(b.right() - 38.0, b.y + 6.0, 32.0, 32.0);
                icon(&mut self.scene.ui, MORE, c.x + 16.0, c.y + 16.0, 0.8, SOFT);
                self.hit(c.grow(4.0), Hit::Plot(k));
            }
        }
        let Some(k) = open else { return };
        let i = &self.notes[id].items()[k];
        let (b, Body::Graph(g)) = (i.bounds, &i.body) else { return };
        let l = &mut self.scene.over;
        l.round(b.grow(2.0 / z), 7.0, 2.5 / z, alpha(COBALT, 0.0), COBALT);
        if let (Some(x), Some(f)) = (self.aid.probe, Formula::read(&g.text)) {
            let (v, y) = (g.view(b), f.at(x));
            let p = v.put(x, y);
            if y.is_finite() && b.has(p[0], p[1]) {
                // Round where it's only a hair off.
                let digits = (2.0 - (g.half as f64 / 5.0).log10()).clamp(0.0, 3.0);
                let round = |v: f64, k: f64| if (v * k).round() / k == v { v } else { let d = 10f64.powf(digits.ceil()); (v * d).round() / d };
                let s = format!("({}, {})", number(round(x, 24.0)), number(round(y, 24.0)));
                let size = 15.0 / z;
                let w = self.scene.text.width(Face::SemiBold, size, &s) + 20.0 / z;
                let h = 32.0 / z;
                let cx = (p[0] - w / 2.0).clamp(b.x + 4.0, (b.right() - w - 4.0).max(b.x + 4.0));
                let cy = if p[1] - h - 14.0 / z > b.y { p[1] - h - 14.0 / z } else { p[1] + 14.0 / z };
                l.round(rect(p[0] - 6.0 / z, p[1] - 6.0 / z, 12.0 / z, 12.0 / z), 6.0 / z, 2.0 / z, g.color, PAPER);
                l.round(rect(cx, cy, w, h), 9.0 / z, 0.0, INK, INK);
                l.text_mid(&mut self.scene.text, Face::SemiBold, size, cx + w / 2.0, cy + 21.0 / z, PAPER, &s);
            }
        }
        if !on {
            return;
        }
        let b = self.camera.to_screen(b);
        let tools = [(MINUS, Hit::PlotOut), (PLUS, Hit::PlotIn), (FIT, Hit::PlotFit), (MOVE, Hit::PlotMove), (TRASH, Hit::PlotDrop)];
        let w = tools.len() as f32 * CELL + 12.0;
        let (top, floor) = (self.head(), self.floor());
        let mut y = b.bottom() + 14.0;
        if y + CELL > floor - 8.0 {
            y = (b.y - CELL - 14.0).max(top + 8.0);
        }
        let bar = rect((b.x + b.w / 2.0 - w / 2.0).clamp(12.0, (self.w - w - 12.0).max(12.0)), y, w, CELL);
        self.scene.ui.raised(bar, 14.0, CARD);
        for (i, (glyph, hit)) in tools.into_iter().enumerate() {
            let c = rect(bar.x + 6.0 + i as f32 * CELL, bar.y, CELL, CELL);
            icon(&mut self.scene.ui, glyph, c.x + CELL / 2.0, c.y + CELL / 2.0, 0.85, TEXT);
            self.hit(c, hit);
        }
    }

    fn draw_checks(&mut self, id: usize, on: bool) {
        let z = self.camera.zoom;
        let peek = match self.pressed {
            Some((_, Hit::Peek(k), ..)) => Some(k),
            _ => None,
        };
        let bad = self.mark(State::Wrong);
        for (k, c) in self.aid.checks.clone() {
            let l = &mut self.scene.over;
            for p in &c.wrong {
                l.path(p, (4.5 / z).max(4.0), bad);
            }
            if peek == Some(k) {
                for p in &c.right {
                    dashes(l, p, 3.0 / z.max(0.6), 9.0 / z, COBALT);
                }
            }
            let Some(Body::Link { worth, .. }) = self.notes[id].items().get(k).map(|i| &i.body) else { continue };
            let worth = format!("{} per tick", worth_name(*worth));
            let b = self.camera.to_screen(c.area);
            let (top, floor) = (self.head() + 8.0, self.floor() - 8.0);
            if !on || b.bottom() < top || b.y > floor {
                continue;
            }
            let known = !c.right.is_empty();
            let max_w = (self.w - 24.0).max(80.0);
            let fixed = 44.0 + 14.0 + if known { 46.0 + 24.0 } else { 0.0 } + 42.0;
            let (said_text, worth_text) = {
                let t = &self.scene.text;
                let said_w = t.width(Face::SemiBold, 15.0, &c.said);
                let scale_w = if known { t.width(Face::Regular, 15.0, &worth) } else { 0.0 };
                if fixed + said_w + scale_w <= max_w {
                    (c.said.clone(), worth)
                } else {
                    let avail = (max_w - fixed).max(20.0);
                    let worth_room = if known { (avail * 0.42).min(scale_w) } else { 0.0 };
                    let said_room = (avail - worth_room).max(16.0);
                    (
                        t.fit(Face::SemiBold, 15.0, &c.said, said_room).to_string(),
                        if known { t.fit(Face::Regular, 15.0, &worth, worth_room).to_string() } else { worth },
                    )
                }
            };
            let t = &self.scene.text;
            let (said, scale) = (t.width(Face::SemiBold, 15.0, &said_text), t.width(Face::Regular, 15.0, &worth_text));
            let w = (fixed + said + if known { scale } else { 0.0 }).min(max_w);
            // Below it, or on it if there's no room below.
            let y = (b.bottom() + 12.0).min(floor - 44.0).max(top);
            let r = rect((b.x + b.w / 2.0 - w / 2.0).clamp(12.0, (self.w - w - 12.0).max(12.0)), y, w, 44.0);
            let color = match c.state {
                State::Unread | State::Reading => IDLE,
                s => self.mark(s),
            };
            let l = &mut self.scene.ui;
            l.raised(r, 14.0, CARD);
            l.round(rect(r.x + 18.0, r.y + 16.0, 12.0, 12.0), 3.0, 0.0, color, color);
            let mut x = l.text(&mut self.scene.text, Face::SemiBold, 15.0, r.x + 40.0, r.y + 27.0, TEXT, &said_text) + 14.0;
            let rule = |l: &mut Layer, x: f32| l.fill(rect(x, r.y + 12.0, 1.0, 20.0), LINE);
            rule(l, x);
            let mut spots = vec![(r, Hit::Chrome)];
            if known {
                icon(l, EYE, x + 23.0, r.y + 22.0, 0.85, TEXT);
                spots.push((rect(x, r.y, 46.0, r.h), Hit::Peek(k)));
                x += 46.0;
                rule(l, x);
                let end = l.text(&mut self.scene.text, Face::Regular, 15.0, x + 12.0, r.y + 27.0, TEXT, &worth_text) + 12.0;
                spots.push((rect(x, r.y, end - x, r.h), Hit::Worth(k)));
                x = end;
                rule(l, x);
            }
            icon(l, CLOSE, x + 21.0, r.y + 22.0, 0.65, SOFT);
            spots.push((rect(x, r.y, (r.right() - x).max(1.0), r.h), Hit::Unlink(k)));
            spots.into_iter().for_each(|(r, h)| self.hit(r, h));
        }
    }

    fn draw_carry(&mut self, id: usize) {
        let Some(c) = &self.aid.carry else { return };
        let (k, at, z) = (c.k, c.at, self.camera.zoom);
        let here = self.camera.to_world(at[0], at[1]);
        let Some(i) = self.notes[id].items().get(k) else { return };
        let from = self.written(i).grow(8.0);
        let Body::Words { text, .. } = &i.body else { return };
        let text = text.trim().to_string();
        let l = &mut self.scene.over;
        for s in &c.onto {
            let r = s.area.grow(16.0);
            if r.has(here[0], here[1]) {
                l.round(r, 10.0, 2.5 / z, alpha(COBALT, 0.08), COBALT);
            } else {
                dashes(l, &outline(r), 1.5 / z, 6.0 / z, alpha(COBALT, 0.6));
            }
        }
        l.round(from, 8.0, 0.0, alpha(COBALT, 0.08), COBALT);
        dashes(l, &outline(from), 1.5 / z, 5.0 / z, COBALT);
        dashes(l, &[[from.x + from.w / 2.0, from.y + from.h / 2.0], here], 1.5 / z, 5.0 / z, COBALT);
        // What's being carried, clear of the hand.
        let w = self.scene.text.width(Face::SemiBold, 18.0, &text) + 36.0;
        let b = rect((at[0] - w / 2.0).clamp(8.0, (self.w - w - 8.0).max(8.0)), (at[1] - 66.0).max(8.0), w, 44.0);
        let l = &mut self.scene.ui;
        l.raised(b, 12.0, PICK);
        l.round(b, 12.0, EDGE, PICK, PICK);
        l.text(&mut self.scene.text, Face::SemiBold, 18.0, b.x + 18.0, b.y + 28.0, CARD, &text);
    }
}
