//! Draws a note's pages: paper, pictures, words, question frames and ink.
use crate::app::{App, CachedInk, ExplainUi, Field, Hit, LiveCache, LiveMark, Screen, Tool, HINT, MARKER_SIZES, RUB_SIZES, SIZES};
use crate::draw::{rect, Camera, Face, Layer, Pattern, Rect, Shape as Mark, Text};
use crate::graph::Drawn;
use crate::check::LineState;
use crate::icons::{icon, CHECK, CLOSE, DIAMOND, LOCK};
use crate::model::{page_at, page_rect, Body, Item, Look, Nib, Point, State, Template, PAGE_GAP, PAGE_H, PAGE_W};
use crate::shapes;
use crate::theme::*;
use crate::tools::{Gap, Live};
use crate::words::{self, LEAD};

/// How thick a mark is, for each size it comes in.
pub(crate) fn bar_width(size: u8) -> f32 {
    [3.0, 5.0, 9.0][size as usize % 3]
}

/// One typeset line placed on its ink: the layout, matched size, origin,
/// baseline before any hint gap, ink colour and the strokes it replaces.
struct DoneLine {
    lay: std::rc::Rc<crate::mathtext::Layout>,
    q: usize,
    em: f32,
    x: f32,
    baseline: f32,
    color: Rgba,
    pieces: Vec<usize>,
}

/// Size and baseline for a layout sitting in a line's ink bounds: the em is
/// matched to the handwriting's height and the layout centred on it.
fn typeset_place(b: Rect, lay: &crate::mathtext::Layout) -> (f32, f32, f32) {
    let total = lay.ascent + lay.descent;
    let em = if total > 0.0 { (b.h / total).clamp(10.0, 110.0) } else { 24.0 };
    let baseline = b.y + b.h / 2.0 + (lay.ascent - lay.descent) / 2.0 * em;
    (em, b.x, baseline)
}

const NOTCH: f32 = 13.0;
pub(crate) const RULE: f32 = 36.0;

/// Entry and byte bounds for one drawing cache.
#[derive(Clone, Copy)]
struct CacheLimit {
    entries: usize,
    bytes: usize,
}

/// Finished-stroke cache bounds: a stroke keeps its points and tessellated
/// shapes; page copies keep their thumbnail shapes.
const INK_LIMIT: CacheLimit = CacheLimit { entries: 16384, bytes: 32 * 1024 * 1024 };
const MINI_LIMIT: CacheLimit = CacheLimit { entries: 4096, bytes: 16 * 1024 * 1024 };

/// Puts `value` in a drawing cache, dropping entries until both bounds
/// hold. `bytes` is what the value retains; a value larger than the whole
/// byte budget is not kept.
#[inline]
#[allow(clippy::too_many_arguments)]
fn cache_put<K: Eq + std::hash::Hash + Copy, V>(
    cache: &mut std::collections::HashMap<K, V>,
    order: &mut crate::lru::Lru<K>,
    held: &mut usize,
    key: K,
    value: V,
    bytes: usize,
    size: impl Fn(&V) -> usize,
    limit: CacheLimit,
) {
    debug_assert_eq!(bytes, size(&value), "the cache byte count must match the value");
    if let Some(old) = cache.remove(&key) {
        *held -= size(&old);
        order.remove(&key);
    }
    if bytes > limit.bytes {
        return;
    }
    while cache.len() >= limit.entries || *held + bytes > limit.bytes {
        let Some(victim) = order.pop_oldest() else {
            cache.clear();
            *held = 0;
            break;
        };
        if let Some(old) = cache.remove(&victim) {
            *held -= size(&old);
        }
    }
    *held += bytes;
    cache.insert(key, value);
    order.touch(&key);
}

/// Adds one capsule of a ribbon, or one grain mark for a pencil.
fn put(l: &mut Layer, nib: Nib, a: (f32, f32, f32), b: (f32, f32, f32), c: Rgba) {
    if nib == Nib::Pencil {
        l.grain([a.0, a.1], [b.0, b.1], a.2, b.2, c);
    } else {
        l.capsule([a.0, a.1], [b.0, b.1], a.2, b.2, c);
    }
}

/// Appends one curved segment of a ribbon, starting at `last`. The segment
/// uses the next point only when there is one, so the last segment of a
/// growing stroke is the only shape that changes when a point arrives.
fn segment(l: &mut Layer, pts: &[Point], i: usize, last: (f32, f32, f32), nib: Nib, dy: f32, c: Rgba) -> (f32, f32, f32) {
    let (a, b) = (pts[i - 1], pts[i]);
    // Curve from midpoint to midpoint, bending at each sample.
    let end = match pts.get(i + 1) {
        Some(n) => ((b.x + n.x) / 2.0, (b.y + n.y) / 2.0 + dy, (b.r + n.r) / 2.0),
        None => (b.x, b.y + dy, b.r),
    };
    let from = last;
    let n = (((a.x - b.x).hypot(a.y - b.y) / 2.2).ceil() as usize).clamp(1, 12);
    let mut last = last;
    for k in 1..=n {
        let t = k as f32 / n as f32;
        let q = |s: f32, m: f32, e: f32| (1.0 - t) * (1.0 - t) * s + 2.0 * t * (1.0 - t) * m + t * t * e;
        let to = (q(from.0, b.x, end.0), q(from.1, b.y + dy, end.1), q(from.2, b.r, end.2));
        put(l, nib, last, to, c);
        last = to;
    }
    last
}

/// A smooth ribbon through the pen's points.
pub(crate) fn ribbon(l: &mut Layer, pts: &[Point], nib: Nib, dy: f32, c: Rgba) {
    let Some(first) = pts.first() else { return };
    let mut last = (first.x, first.y + dy, first.r);
    if pts.len() == 1 {
        put(l, nib, last, (last.0 + 0.01, last.1, last.2), c);
        return;
    }
    for i in 1..pts.len() {
        last = segment(l, pts, i, last, nib, dy, c);
    }
}

/// The fields that make a cached live ribbon safe to reuse. A different
/// note, pen, colour, paper, hint gap, camera or viewport cannot share it.
#[derive(Clone, Copy, PartialEq)]
pub(crate) struct LiveKey {
    note: crate::model::Id,
    nib: Nib,
    color: Rgba,
    paper: Rgba,
    dy: f32,
    camera: [f32; 3],
    density: f32,
    w: f32,
    h: f32,
    pen: f32,
}

fn cache_matches(c: &LiveCache, key: &LiveKey) -> bool {
    c.key == *key
}

fn live_cache(key: &LiveKey, points: usize, stable: usize, layer: usize, last: (f32, f32, f32), built: usize) -> LiveCache {
    LiveCache {
        key: *key,
        points,
        stable,
        layer,
        last: [last.0, last.1, last.2],
        built,
    }
}

/// Draws the live pen stroke by keeping the final shapes in `layer` and
/// rebuilding only the moving tail. The stable prefix never depends on the
/// newest point: a point changes only the segment before it and adds one.
#[allow(clippy::too_many_arguments)]
fn live_stroke(
    layer: &mut Layer,
    other: &mut Layer,
    points: &[Point],
    nib: Nib,
    color: Rgba,
    dy: f32,
    cache: Option<LiveCache>,
    key: &LiveKey,
    scale: f32,
) -> Option<LiveCache> {
    // The inactive layer is always empty while one stroke is live.
    other.clear(scale, false);
    let n = points.len();
    let usable = cache.filter(|c| c.points <= n && c.layer == layer.shapes.len() && cache_matches(c, key));
    if usable.is_none() {
        layer.clear(scale, false);
    }
    if n == 0 {
        return None;
    }
    let first = points[0];
    let start = (first.x, first.y + dy, first.r);
    if n == 1 {
        put(layer, nib, start, (start.0 + 0.01, start.1, start.2), color);
        return Some(live_cache(key, 1, 0, layer.shapes.len(), start, 1));
    }
    if let Some(mut c) = usable {
        if c.points == n {
            c.built = 0;
            return Some(c);
        }
        // Drop the old moving tail. The finished prefix stays in the layer.
        layer.shapes.truncate(c.stable);
        let mut last = (c.last[0], c.last[1], c.last[2]);
        let mut built = 0;
        let first_i = if c.points <= 1 { 1 } else { c.points - 1 };
        for i in first_i..=n - 2 {
            last = segment(layer, points, i, last, nib, dy, color);
            built += 1;
        }
        let stable = layer.shapes.len();
        let stable_last = last;
        let _ = segment(layer, points, n - 1, last, nib, dy, color);
        built += 1;
        return Some(live_cache(key, n, stable, layer.shapes.len(), stable_last, built));
    }
    // A new stroke, or one whose key changed: build the stable prefix once.
    let mut last = start;
    let mut built = 0;
    for i in 1..=n - 2 {
        last = segment(layer, points, i, last, nib, dy, color);
        built += 1;
    }
    let stable = layer.shapes.len();
    let stable_last = last;
    let _ = segment(layer, points, n - 1, last, nib, dy, color);
    built += 1;
    Some(live_cache(key, n, stable, layer.shapes.len(), stable_last, built))
}

/// Faint marks for a paper style.
pub(crate) fn rule(l: &mut Layer, r: Rect, t: Template, k: f32, paper: Rgba) {
    let ink = if dark(paper) { rgb(0xffffff) } else { rgb(0x35506a) };
    match t {
        Template::Blank => {}
        Template::Dots => l.pattern(r, Pattern::Dots, RULE * 0.75 * k, 1.1 * k.max(0.7), mix(paper, ink, 0.3)),
        Template::Lines => l.pattern(r, Pattern::Lines, RULE * k, 0.6 * k.max(0.8), mix(paper, ink, 0.2)),
        Template::Grid => l.pattern(r, Pattern::Grid, RULE * k, 0.6 * k.max(0.8), mix(paper, ink, 0.15)),
        Template::Narrow => l.pattern(r, Pattern::Lines, RULE * 0.7 * k, 0.6 * k.max(0.8), mix(paper, ink, 0.2)),
        _ => {
            for (a, b, heavy) in ruling(t) {
                let half = if heavy { 0.9 } else { 0.6 } * k.max(0.5);
                let m = rect(r.x + a[0] * k - half, r.y + a[1] * k - half, (b[0] - a[0]) * k + 2.0 * half, (b[1] - a[1]) * k + 2.0 * half);
                if m.x < r.right() && m.y < r.bottom() {
                    let m = rect(m.x, m.y, m.right().min(r.right()) - m.x, m.bottom().min(r.bottom()) - m.y);
                    l.fill(m, mix(paper, ink, if heavy { 0.45 } else { 0.2 }));
                }
            }
        }
    }
}

/// The lines on a fancier page: both ends, and whether it's a bold one.
pub(crate) fn ruling(t: Template) -> Vec<([f32; 2], [f32; 2], bool)> {
    let mut v = Vec::new();
    let mut across = |x: f32, y: f32, to: f32, heavy: bool| v.push(([x, y], [to, y], heavy));
    let steps = |from: f32, to: f32, gap: f32| (0..=((to - from) / gap) as usize).map(move |i| from + i as f32 * gap);
    match t {
        Template::Cornell => {
            steps(RULE * 4.0, 1200.0, RULE).for_each(|y| across(0.0, y, PAGE_W, false));
            across(0.0, RULE * 3.0, PAGE_W, true);
            across(0.0, 1224.0, PAGE_W, true);
            v.push(([320.0, RULE * 3.0], [320.0, 1224.0], true));
        }
        Template::Music => {
            for top in steps(110.0, 1340.0, 170.0) {
                (0..5).for_each(|i| across(56.0, top + i as f32 * 18.0, PAGE_W - 56.0, false));
            }
        }
        Template::Todo => {
            for y in steps(120.0, 1420.0, 64.0) {
                let (top, low) = (y - 34.0, y - 4.0);
                let side = |x: f32| ([x, top], [x, low], true);
                v.extend([([120.0, y], [PAGE_W - 60.0, y], false), ([60.0, top], [90.0, top], true), ([60.0, low], [90.0, low], true), side(60.0), side(90.0)]);
            }
        }
        Template::Columns => {
            steps(RULE * 2.0, PAGE_H - RULE, RULE).for_each(|y| across(0.0, y, PAGE_W, false));
            v.push(([PAGE_W / 2.0, 0.0], [PAGE_W / 2.0, PAGE_H], true));
        }
        Template::Graph => {
            let gap = PAGE_W / 47.0;
            for (i, y) in steps(gap, PAGE_H - 1.0, gap).enumerate() {
                across(0.0, y, PAGE_W, i % 5 == 4);
            }
            for (i, x) in steps(gap, PAGE_W - 1.0, gap).enumerate() {
                v.push(([x, 0.0], [x, PAGE_H], i % 5 == 4));
            }
        }
        _ => {}
    }
    v
}

/// Sets a text box on the page from its laid-out runs. Returns where the
/// last line ends.
#[allow(clippy::too_many_arguments)]
fn set(l: &mut Layer, t: &mut Text, b: Rect, runs: &[words::Run], size: f32, look: &Look, c: Rgba, paper: Rgba, muted: &[usize]) -> (f32, f32) {
    let face = words::face(look);
    let mut end = (b.x, b.y);
    let mut ticked = false;
    for (n, r) in runs.iter().enumerate() {
        let (x, y) = (b.x + r.x, b.y + n as f32 * size * LEAD);
        if look.fill && r.w > 0.0 {
            let f = if dark(paper) { mix(MARKERS[0], paper, 0.7) } else { MARKERS[0] };
            l.round(rect(x - 4.0, y + size * 0.1, r.w + 8.0, size * 1.2), 4.0, 0.0, f, f);
        }
        match r.mark {
            words::Mark::None => {}
            words::Mark::Dot => {
                ticked = false;
                let k = size * 0.13;
                l.round(rect(b.x + size * 0.6 - k, y + size * 0.66 - k, 2.0 * k, 2.0 * k), k, 0.0, c, c);
            }
            words::Mark::Number(k) => {
                ticked = false;
                l.text(t, face, size, b.x + size * 0.1, y + size, c, &format!("{k}."));
            }
            words::Mark::Check(on) => {
                ticked = on;
                let k = size * 0.86;
                let s = rect(b.x + size * 0.08, y + size * 0.24, k, k);
                l.round(s, k * 0.24, (size * 0.07).max(1.2), if on { c } else { alpha(paper, 0.0) }, c);
                if on {
                    icon(l, CHECK, s.x + k / 2.0, s.y + k / 2.0, k / 30.0, paper);
                }
            }
        }
        let c = if ticked { mix(c, paper, 0.5) } else { c };
        let wide = l.text(t, face, size, x, y + size, c, &r.text);
        let thin = (size * 0.06).max(1.0);
        if look.under && r.w > 0.0 {
            l.fill(rect(x, y + size * 1.1, r.w, thin), c);
        }
        if (look.strike || ticked) && r.w > 0.0 {
            l.fill(rect(x, y + size * 0.66, r.w, thin), c);
        }
        if let Some(s) = &r.sum {
            l.text(t, Face::SemiBold, size, x + r.w + size * 0.3, y + size, mix(OK, paper, 0.1), s);
        }
        if let Some(state) = r.state.as_ref().filter(|_| !muted.contains(&r.para)) {
            let (cx, cy) = (x + r.w + size * 0.55, y + size * 0.55);
            match state {
                LineState::Premise => {}
                LineState::Proven
                | LineState::Recovered
                | LineState::Limit { .. }
                | LineState::Derivative { .. }
                | LineState::Trig { .. }
                | LineState::Unit
                | LineState::Application
                | LineState::Integral { .. }
                | LineState::Definite
                | LineState::Improper { .. }
                | LineState::Area
                | LineState::Series { .. }
                | LineState::Discrete
                | LineState::Given
                | LineState::Probability
                | LineState::Stats
                | LineState::LongDivision => icon(l, CHECK, cx, cy, size * 0.04, mix(OK, paper, 0.1)),
                LineState::Wrong { .. } | LineState::Carried { .. } => icon(l, CLOSE, cx, cy, size * 0.035, mix(BAD, paper, 0.1)),
                LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => icon(l, DIAMOND, cx, cy, size * 0.035, mix(YELLOW, paper, 0.1)),
                LineState::Unsupported(_) => {
                    let w = size * 0.36;
                    l.fill(rect(cx - w / 2.0, cy - size * 0.03, w, (size * 0.06).max(1.2)), mix(IDLE, paper, 0.1));
                }
            }
        }
        end = (wide, y);
    }
    end
}

impl App {
    pub(crate) fn draw_note(&mut self) {
        let Screen::Note(id) = self.screen else { return };
        let cam = self.camera;
        let scale = cam.zoom * self.scene.density;
        let dim = self.dark();
        let s = &mut self.scene;
        s.camera = cam;
        // The live layers are cleared by `draw_live`: a live stroke keeps
        // its finished ribbon there so a new point only builds its tail.
        for l in [&mut s.under, &mut s.mid, &mut s.over] {
            l.clear(scale, false);
        }
        let note = &self.notes[id];
        let paper = TINTS[note.tint as usize % TINTS.len()];
        s.night = dark(paper);
        let desk = if s.night || dim { rgb(0x08090a) } else { DESK };
        let [x0, y0] = cam.to_world(0.0, 0.0);
        let view = rect(x0, y0, self.w / cam.zoom, self.h / cam.zoom);
        s.under.fill(view, desk);
        let edge = mix(paper, if s.night { rgb(0xffffff) } else { INK }, 0.3);
        for (i, p) in note.pages.iter().enumerate() {
            let r = page_rect(i);
            if !r.overlaps(&view) {
                continue;
            }
            s.under.frame(r, 1.0, if p.back.is_some() { PAPER } else { paper }, edge);
            match p.back {
                Some(back) => s.pictures.push((back, r, [0.0, 0.0, 1.0, 1.0])),
                None => rule(&mut s.under, r, note.template, 1.0, paper),
            }
        }
        self.check_graphs(id);
        let gap = self.gap();
        let s = &mut self.scene;
        let note = &self.notes[id];
        let add = rect(0.0, note.bottom() + PAGE_GAP, PAGE_W, 72.0);
        if !self.reading {
            let c = if s.night || dim { rgb(0xb9c2bc) } else { SOFT };
            let pill = rect(PAGE_W / 2.0 - 96.0, add.y + 8.0, 192.0, 56.0);
            s.under.round(pill, 28.0, 0.0, mix(desk, c, 0.12), desk);
            s.under.text_mid(&mut s.text, Face::Regular, 20.0, PAGE_W / 2.0, add.y + 43.0, c, "Add page");
        }
        let add = cam.to_screen(add);
        if !self.reading && add.y < self.h {
            self.hit(add, Hit::AddPage);
        }

        let chrome = self.chrome.now(self.now);
        let wide = view.grow(160.0);
        // A line can run out of its frame. Its ink extent decides whether
        // the question is drawn at all, so a visible tail keeps its live
        // marker and tap targets even when the frame itself is off-screen.
        let qcount = self.notes[id].questions.len();
        // A question's rows name its strokes, and its extent is the box
        // round those rows. Both come from the note's one pass over the
        // ink, so they cannot disagree about what a question holds.
        let boxes: Vec<Option<Rect>> = self.notes[id].boxes();
        let mut number = 0;
        for q in 0..qcount {
            if !self.notes[id].questions[q].alive {
                continue;
            }
            if !self.notes[id].questions[q].auto {
                number += 1;
            }
            let mut f = self.notes[id].questions[q].frame;
            let dy = gap.shift(Some(q), f.x, f.y);
            f.y += dy;
            if gap.q == Some(q) {
                f.h += gap.by;
            }
            // The marker sits past the line's right end and its tap target
            // reaches further, so grow the tail before testing it.
            let tail = boxes.get(q).copied().flatten().map(|e| rect(e.x, e.y + dy, e.w, e.h).grow(48.0));
            if !f.overlaps(&wide) && !tail.is_some_and(|e| e.overlaps(&wide)) {
                continue;
            }
            self.draw_question(id, q, &gap, chrome, paper, number);
        }
        let word_hint_anchor = self.draw_placed(id, &gap, paper);
        let full_ink = self.ink_stale
            || self.hint.is_some()
            || self.focus_fade.moving(self.now)
            || self.focus_fade.now(self.now) != self.ink_faded
            || self.ink_view.is_none_or(|(n, _, _)| n != self.notes[id].id);
        if full_ink {
            self.draw_ink(id, &gap, paper);
        } else if let Some((_, built, built_scale)) = self.ink_view {
            // The built layers hold every stroke overlapping `built` in item
            // order. Panning inside the 160-unit overscan margin reuses them
            // with zero CPU rebuild or GPU upload; crossing an edge, changing
            // zoom, or morphing strokes rebuilds for the new grown view.
            let morphing = (0..self.notes[id].items().len()).any(|i| self.aid.morphing(i, self.now).is_some());
            let outside = built_scale != scale
                || view.x < built.x
                || view.y < built.y
                || view.right() > built.right()
                || view.bottom() > built.bottom();
            if morphing || outside {
                self.draw_ink(id, &gap, paper);
            }
        }
        self.draw_live(paper);
        if self.hint.is_some() {
            self.draw_hint(id, &gap);
        }
        if let Some(anchor) = word_hint_anchor {
            self.draw_word_hint(anchor);
        }
        self.draw_live_tip();
        self.draw_step_pinch_preview(id);
        self.draw_premise_pick(&gap, paper);
        self.draw_aid(id, chrome);
        self.draw_chrome(id, chrome);
    }

    fn fade(&self, q: Option<usize>) -> f32 {
        if q.is_some() && q == self.faded { 0.0 } else { self.focus_fade.now(self.now) * 0.86 }
    }

    /// Pictures and text boxes.
    fn draw_placed(&mut self, id: usize, gap: &Gap, paper: Rgba) -> Option<Rect> {
        let editing = match &self.typing {
            Some(t) => match t.field {
                Field::Words(k, _) => Some(k),
                _ => None,
            },
            None => None,
        };
        let mut marks = Vec::new();
        let mut hint_anchor = None;
        let [vx, vy] = self.camera.to_world(0.0, 0.0);
        let view = rect(vx, vy, self.w / self.camera.zoom, self.h / self.camera.zoom).grow(160.0);
        for (k, i) in self.notes[id].items().iter().enumerate().filter(|(_, i)| i.alive) {
            let [mx, my] = i.middle();
            let mut b = i.bounds;
            b.y += gap.shift(i.question, mx, my);
            // Words boxes are tested below against their laid-out extent:
            // wrapped lines can run below a bounds rect that was sized for
            // fewer lines, and those lines must still show.
            if !matches!(i.body, Body::Ink { .. } | Body::Link { .. } | Body::Words { .. }) && !b.overlaps(&view) {
                continue;
            }
            match &i.body {
                Body::Picture(p) => self.scene.pictures.push((*p, b, [0.0, 0.0, 1.0, 1.0])),
                Body::Words { text, size, color, look, ticks } => {
                    let c = mix(seen(*color, paper), paper, self.fade(i.question));
                    let muted: Vec<usize> = (0..text.split('\n').count()).filter(|p| self.ignored(k, *p)).collect();
                    let sums = self.shelf.prefs.sums;
                    let runs = words::runs(&self.scene.text, text, *size, look, *ticks, b.w, sums);
                    let extent = b.union(&rect(b.x, b.y, b.w, runs.len() as f32 * size * LEAD));
                    if !extent.overlaps(&view) {
                        continue;
                    }
                    if self.word_hint.as_ref().is_some_and(|h| h.item == k) {
                        // Keep the evidence below the entire layout so a
                        // card for an early claim cannot cover later work.
                        let bottom = b.y + runs.len() as f32 * size * LEAD;
                        hint_anchor = Some(rect(b.x, bottom, b.w, 0.0));
                    }
                    let l = &mut self.scene.mid;
                    if editing == Some(k) {
                        l.frame(b.grow(10.0), 1.5, alpha(COBALT, 0.05), COBALT);
                    }
                    let caret = match &self.typing {
                        Some(t) => match &t.field {
                            Field::Words(c, _) if *c == k => t.caret,
                            _ => 0,
                        },
                        None => 0,
                    };
                    let spot = (editing == Some(k)).then(|| words::caret_spot(&self.scene.text, text, *size, look, &b, caret));
                    set(l, &mut self.scene.text, b, &runs, *size, look, c, paper, &muted);
                    if let Some((x, y)) = spot {
                        l.fill(rect(x + 1.0, y, 2.0, *size * 1.05), COBALT);
                    }
                    let mut rows: Vec<Option<Rect>> = vec![None; text.split('\n').count()];
                    for (n, r) in runs.iter().enumerate() {
                        let flagged = matches!(r.para_state, Some(LineState::Wrong { .. } | LineState::Carried { .. } | LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. }));
                        if flagged && !muted.contains(&r.para) {
                            let y = b.y + n as f32 * size * LEAD;
                            let row = rect(b.x + r.x - size * 0.2, y, r.w.max(size * 0.8) + size * 0.4, size * LEAD);
                            rows[r.para] = Some(rows[r.para].map_or(row, |old| old.union(&row)));
                        }
                        let marked = matches!(r.state, Some(LineState::Wrong { .. } | LineState::Carried { .. } | LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. }));
                        if marked && !muted.contains(&r.para) {
                            let cx = b.x + r.x + r.w + size * 0.55;
                            let cy = b.y + n as f32 * size * LEAD + size * 0.55;
                            marks.push((rect(cx - size * 0.8, cy - size * 0.8, size * 1.6, size * 1.6), Hit::Word(k, r.para)));
                        }
                    }
                    // With the Words tool, the wrong paragraph itself opens its
                    // card; the box while being edited keeps every tap.
                    if self.tool == Tool::Words && editing != Some(k) {
                        for (para, row) in rows.into_iter().enumerate() {
                            if let Some(row) = row {
                                marks.push((row, Hit::Word(k, para)));
                            }
                        }
                    }
                }
                Body::Graph(g) => {
                    self.aid.draw_graph_cached(&mut self.scene.mid, &mut self.scene.text, g, b, paper);
                }
                Body::Ink { .. } | Body::Link { .. } => {}
            }
        }
        if !self.reading {
            for (r, h) in marks {
                let r = self.camera.to_screen(r);
                self.hit(r, h);
            }
        }
        hint_anchor
    }

    /// The card under a wrong typed paragraph. Only ever shows a proven
    /// repair or the checker's exact evidence for that line.
    fn draw_word_hint(&mut self, anchor: Rect) {
        let Some(h) = self.word_hint.clone() else { return };
        let k = self.hint_open.now(self.now);
        if k <= 0.0 {
            return;
        }
        let text = if self.shelf.prefs.answers { h.answer.as_deref().unwrap_or(&h.message) } else { h.message.as_str() };
        let y = anchor.y + 6.0;
        let w = anchor.w.clamp(180.0, 520.0);
        let x = anchor.x.clamp(20.0, PAGE_W - w - 20.0);
        let t = &mut self.scene.text;
        let rows = t.wrap(Face::Regular, 21.0, text, w);
        let l = &mut self.scene.over;
        l.fill(rect(x, y + 4.0, w, 1.0), alpha(LINE, k));
        for (i, row) in rows.iter().enumerate() {
            l.text(t, Face::Regular, 21.0, x, y + 40.0 + i as f32 * 27.0, alpha(SOFT, k), row.trim_end());
        }
        let baseline = y + 40.0 + rows.len() as f32 * 27.0;
        let e = l.text(t, Face::Regular, 18.0, x, baseline, alpha(SOFT, k), "Ignore");
        l.fill(rect(x, baseline + 4.0, e - x, 1.0), alpha(SOFT, k));
        let r = rect(x - 8.0, baseline - 20.0, e - x + 16.0, 40.0);
        let r = self.camera.to_screen(r);
        self.hit(r, Hit::Ignore);
    }

    /// Rebuilds the finished-ink layers for the current view: both layers
    /// are cleared and every stroke in view is stamped in item order,
    /// reusing the tessellation cache. The layers therefore hold exactly
    /// the visible strokes, whatever the camera did to get here.
    fn draw_ink(&mut self, id: usize, gap: &Gap, paper: Rgba) {
        let s = &mut self.scene;
        let scale = s.camera.zoom * s.density;
        let (mut ink, mut marker) = (std::mem::take(&mut s.ink), std::mem::take(&mut s.marker));
        ink.clear(scale, false);
        marker.clear(scale, false);
        let cam = self.camera;
        let [vx, vy] = cam.to_world(0.0, 0.0);
        let view = rect(vx, vy, self.w / cam.zoom, self.h / cam.zoom).grow(160.0);
        let heard = self.playing.and_then(|(k, since)| Some((self.notes[id].clips.get(k)?.id, self.now - since)));
        // Lines shown typeset: their ink stays in the note but is not drawn.
        // A line mid-replay or mid-tidy keeps its ribbons until it settles.
        let done = self.typeset_lines(id, heard, paper, gap, &view);
        let skip: std::collections::HashSet<usize> = done.iter().flat_map(|d| d.pieces.iter().copied()).collect();
        let note_id = self.notes[id].id;
        let note_rev = self.notes[id].rev();
        for (i, s) in self.notes[id].items().iter().enumerate().filter(|(_, s)| s.alive) {
            let Body::Ink { points, nib, color } = &s.body else { continue };
            let [x, y] = s.middle();
            let dy = gap.shift(s.question, x, y);
            // While a recording plays, what hasn't been written yet is faint.
            let later = heard.is_some_and(|(cid, at)| s.heard.is_some_and(|h| h.0 == cid && h.1 as f64 > at));
            let fade = self.fade(s.question).max(if later { 0.85 } else { 0.0 });
            if let Some((from, k)) = self.aid.morphing(i, self.now) {
                let c = seen(*color, paper);
                if from.is_empty() {
                    ribbon(&mut ink, points, *nib, dy, mix(paper, c, k));
                } else {
                    ribbon(&mut ink, &crate::graph::between(from, points, k), *nib, dy, c);
                }
                continue;
            }
            let shifted = rect(s.bounds.x, s.bounds.y + dy, s.bounds.w, s.bounds.h);
            if !shifted.overlaps(&view) {
                continue;
            }
            let (layer, c) = if *nib == Nib::Marker {
                (&mut marker, mix(*color, paper, fade))
            } else if skip.contains(&i) {
                continue;
            } else {
                let hinted = gap.q == s.question && s.reading.is_some_and(|r| r.wrong) && self.hint.is_some();
                let c = if hinted { PLUM } else { seen(*color, paper) };
                (&mut ink, mix(c, paper, fade))
            };
            // Finished strokes tessellate once; an unchanged note revision
            // avoids O(P) point comparison on pan/zoom/fade rebuilds.
            let key = (note_id, i);
            if let Some(cached) = self.ink_cache.get_mut(&key).filter(|hit| {
                hit.nib == *nib
                    && hit.color == c
                    && hit.dy == dy
                    && (hit.note_rev == note_rev || hit.points == *points)
            }) {
                cached.note_rev = note_rev;
                layer.shapes.extend_from_slice(&cached.shapes);
                self.ink_order.touch(&key);
                continue;
            }
            let owned = points.to_vec();
            let mut fresh = Layer::default();
            ribbon(&mut fresh, &owned, *nib, dy, c);
            layer.shapes.extend_from_slice(&fresh.shapes);
            // Charge capacity, not length: the retained Vecs hold their
            // spare room too, and the budget is for what is kept.
            let bytes = owned.capacity() * std::mem::size_of::<Point>()
                + fresh.shapes.capacity() * std::mem::size_of::<Mark>()
                + std::mem::size_of::<CachedInk>();
            cache_put(
                &mut self.ink_cache,
                &mut self.ink_order,
                &mut self.ink_cache_bytes,
                key,
                CachedInk { note_rev, points: owned, nib: *nib, color: c, dy, shapes: fresh.shapes, bytes },
                bytes,
                |c| c.bytes,
                INK_LIMIT,
            );
        }
        for d in &done {
            let c = mix(d.color, paper, self.fade(Some(d.q)));
            let dy = gap.shift(Some(d.q), d.x, d.baseline);
            crate::mathtext::draw(&mut ink, &mut self.scene.text, &d.lay, d.em, d.x, d.baseline + dy, c);
        }
        self.ink_faded = self.focus_fade.now(self.now);
        self.ink_view = Some((note_id, view, scale));
        self.scene.ink = ink;
        self.scene.marker = marker;
        self.scene.ink_rev += 1;
        self.ink_stale = false;
    }

    /// The fully written lines of formatted questions, placed on their ink
    /// and sized to its height. Pieces still missing from a replay, or
    /// mid-tidy, keep their ribbons instead.
    fn typeset_lines(
        &mut self,
        id: usize,
        heard: Option<(crate::model::Id, f64)>,
        paper: Rgba,
        gap: &Gap,
        view: &Rect,
    ) -> Vec<DoneLine> {
        let mut done = Vec::new();
        let questions: Vec<usize> = self.notes[id]
            .alive()
            .filter(|&q| {
                if !self.notes[id].formatted(q) {
                    return false;
                }
                let mut f = self.notes[id].questions[q].frame;
                f.y += gap.shift(Some(q), f.x, f.y);
                if gap.q == Some(q) {
                    f.h += gap.by;
                }
                f.grow(48.0).overlaps(view)
            })
            .collect();
        for q in questions {
            // The rows come from the note's cache, so a formatted question
            // is grouped once per revision, not twice per frame.
            let rows = self.notes[id].rows(q);
            let (rects, members) = {
                (
                    rows.groups.iter().map(|g| rect(g.left, g.top, g.right - g.left, g.bottom - g.top)).collect::<Vec<Rect>>(),
                    rows.groups.iter().map(|g| g.strokes.iter().map(|&k| rows.ids[k]).collect::<Vec<usize>>()).collect::<Vec<Vec<usize>>>(),
                )
            };
            // Layouts next, while no borrow of the note is held.
            let lays: Vec<Option<std::rc::Rc<crate::mathtext::Layout>>> = (0..rects.len()).map(|l| self.typeset_line(id, q, l)).collect();
            let n = &self.notes[id];
            for (l, (line, lay)) in rects.iter().zip(&lays).enumerate() {
                let Some(lay) = lay else { continue };
                let pieces = &members[l];
                let settled = pieces.iter().all(|&i| {
                    let s = &n.items()[i];
                    !self.aid.morphing(i, self.now).is_some()
                        && !heard.is_some_and(|(cid, at)| s.heard.is_some_and(|h| h.0 == cid && h.1 as f64 > at))
                });
                if !settled || pieces.is_empty() {
                    continue;
                }
                let color = match &n.items()[pieces[0]].body {
                    Body::Ink { color, .. } => seen(*color, paper),
                    _ => continue,
                };
                let color = if self.hint == Some((q, l)) { PLUM } else { color };
                let (em, x, baseline) = typeset_place(*line, lay);
                done.push(DoneLine { lay: std::rc::Rc::clone(lay), q, em, x, baseline, color, pieces: pieces.clone() });
            }
        }
        done
    }

    fn draw_live(&mut self, paper: Rgba) {
        let z = self.camera.zoom;
        let kit = self.shelf.kit;
        // Room being opened under a box, worked out before the scene is borrowed.
        let grow = match &self.live {
            Some((_, Live::Grow { q, from, to })) => self.note().and_then(|n| n.questions.get(*q)).map(|qq| {
                let f = qq.frame;
                let extra = (to[1] - from[1]).clamp(0.0, crate::room::ROOM_MAX).min(crate::room::room_left(f));
                (rect(f.x, f.y, f.w, f.h + extra), rect(f.x, f.bottom(), f.w, extra))
            }),
            // Fingers claiming the same opening: the box follows them 1:1.
            _ => self.pinch_opening().and_then(|(q, extra)| self.note().and_then(|n| n.questions.get(q)).map(|qq| {
                let f = qq.frame;
                (rect(f.x, f.y, f.w, f.h + extra), rect(f.x, f.bottom(), f.w, extra))
            })),
        };
        let scale = self.camera.zoom * self.scene.density;
        // A live pen stroke keeps its layer between redraws. A new point
        // rebuilds only the moving last segment; the finished prefix stays.
        if let Some((_, Live::Draw { points, nib, color, dy, .. })) = self.live.as_ref() {
            let note = match self.screen {
                Screen::Note(i) => self.notes.get(i).map_or(0, |n| n.id),
                _ => 0,
            };
            let pen = match nib {
                Nib::Marker => MARKER_SIZES[kit.marker_size as usize],
                n => SIZES[kit.sizes[*n as usize % 4] as usize],
            };
            let key = LiveKey {
                note,
                nib: *nib,
                color: *color,
                paper,
                dy: *dy,
                camera: [self.camera.x, self.camera.y, self.camera.zoom],
                density: self.scene.density,
                w: self.w,
                h: self.h,
                pen,
            };
            let c = if *nib == Nib::Marker { *color } else { seen(*color, paper) };
            let cache = self.live_ribbon.take();
            let (layer, other) = if *nib == Nib::Marker {
                (&mut self.scene.live_marker, &mut self.scene.live)
            } else {
                (&mut self.scene.live, &mut self.scene.live_marker)
            };
            // The live points already carry the page shift; the old draw
            // passed no extra `dy`, so the cache does the same.
            self.live_ribbon = live_stroke(layer, other, points, *nib, c, 0.0, cache, &key, scale);
            return;
        }
        self.live_ribbon = None;
        let s = &mut self.scene;
        s.live.clear(scale, false);
        s.live_marker.clear(scale, false);
        match self.live.as_ref().map(|l| &l.1) {
            Some(Live::Draw { .. }) => {}
            Some(Live::Shape { from, to }) => {
                for p in shapes::stretch(kit.shape, *from, *to, SIZES[kit.sizes[kit.nib as usize % 4] as usize]) {
                    ribbon(&mut s.live, &p, Nib::Ball, 0.0, seen(kit.color, paper));
                }
            }
            Some(Live::Frame { from, to }) => s.live.frame(App::framed(*from, *to), 2.0, alpha(seen(INK, paper), 0.08), seen(INK, paper)),
            Some(Live::Grow { .. }) => {
                if let Some((frame, strip)) = grow {
                    s.live.fill(strip, alpha(COBALT, 0.10));
                    s.live.frame(frame, 2.0, alpha(COBALT, 0.08), COBALT);
                }
            }
            Some(Live::Erase { at, .. }) => {
                let r = RUB_SIZES[kit.rub_size as usize] / z.max(0.5) * if kit.rub { 1.0 } else { 0.6 };
                s.over.round(rect(at[0] - r, at[1] - r, 2.0 * r, 2.0 * r), r, 1.5 / z, alpha(PAPER, 0.5), SOFT);
            }
            Some(Live::Loop(path)) if kit.lasso_box => {
                let (a, b) = (path[0], path[path.len() - 1]);
                let r = rect(a[0].min(b[0]), a[1].min(b[1]), (a[0] - b[0]).abs(), (a[1] - b[1]).abs());
                s.over.frame(r, 1.5 / z, alpha(COBALT, 0.07), COBALT);
            }
            Some(Live::Loop(path)) => {
                s.over.path(path, 1.8 / z, COBALT);
                s.over.path(&[path[path.len() - 1], path[0]], 0.8 / z, alpha(COBALT, 0.5));
            }
            _ => {
                if let Some((frame, strip)) = grow {
                    s.live.fill(strip, alpha(COBALT, 0.10));
                    s.live.frame(frame, 2.0, alpha(COBALT, 0.08), COBALT);
                }
            }
        }
    }

    /// Draw the wash and underline that tint one wrong term against `paper`.
    /// The wash is a soft background; the underline carries readability.
    fn draw_wrong_tint(&mut self, wr: Rect, mark: Rgba, paper: Rgba, fade: f32) {
        let tone = |c: Rgba| mix(c, paper, fade);
        let pad_x = 4.0;
        let pad_y = 3.0;
        let hl = rect(wr.x - pad_x, wr.y - pad_y, wr.w + pad_x * 2.0, wr.h + pad_y * 2.0);
        let tint = tone(stand_out(mark, &[paper], READABLE));
        let wash = if dark(paper) { 0.25 } else { 0.18 };
        self.scene.over.round(hl, 5.0, 0.0, alpha(tint, wash), alpha(tint, 0.0));
        self.scene.over.fill(rect(wr.x - 2.0, wr.bottom() + 2.5, wr.w + 4.0, 2.2), alpha(tint, 0.85));
    }

    fn draw_question(&mut self, id: usize, q: usize, gap: &Gap, chrome: f32, paper: Rgba, number: usize) {
        // Typeset lines may run wider than their ink; their marks sit past
        // the typeset edge instead. The rows are grouped once and reused.
        let lines = self.notes[id].lines(q);
        let wide: Vec<f32> = if self.notes[id].formatted(q) {
            lines
                .iter()
                .enumerate()
                .map(|(l, r)| match self.typeset_line(id, q, l) {
                    Some(lay) => {
                        let (em, x, _) = typeset_place(rect(r.left, r.top, r.right - r.left, r.bottom - r.top), &lay);
                        (x + lay.width * em).max(r.right)
                    }
                    None => r.right,
                })
                .collect()
        } else {
            Vec::new()
        };
        // The quiet cue on the focused question: one dot per proved step
        // left. Cached by the note's revisions, so this does no checker
        // work on a settled page and schedules no wake.
        let steps = if self.focus == Some(q) { self.steps_left(q) } else { None };
        let n = &self.notes[id];
        if q >= n.questions.len() {
            return;
        }
        let frame0_y = n.questions[q].frame.y;
        let mut f = n.questions[q].frame;
        f.y += gap.shift(Some(q), f.x, f.y);
        let hinted = gap.q == Some(q);
        if hinted {
            f.h += gap.by;
        }
        let scripted = n.questions[q].script.is_some();
        let number = number.to_string();
        let fade = self.fade(Some(q));
        // On a printed page the print matters most: a light box, its number out of the way.
        let printed = n
            .pages
            .get(page_at(n.questions[q].frame.y))
            .is_some_and(|p| p.back.is_some());
        // Printed rows inside this box that may be offered as a premise:
        // (span index, page-absolute region), owned so the hit pass below
        // needs no borrow of the note.
        let print_rows: Vec<(usize, Rect)> = if printed && !scripted {
            let frame0 = n.questions[q].frame;
            let pr = page_rect(page_at(frame0.y));
            n.pages
                .get(page_at(frame0.y))
                .and_then(|pg| pg.text.as_ref())
                .map(|layer| {
                    layer
                        .spans
                        .iter()
                        .enumerate()
                        .map(|(si, span)| {
                            (
                                si,
                                rect(
                                    pr.x + span.region.x,
                                    pr.y + span.region.y,
                                    span.region.w,
                                    span.region.h,
                                ),
                            )
                        })
                        .filter(|(_, abs)| {
                            abs.x >= frame0.x
                                && abs.y >= frame0.y
                                && abs.right() <= frame0.right()
                                && abs.bottom() <= frame0.bottom()
                        })
                        .collect()
                })
                .unwrap_or_default()
        } else {
            Vec::new()
        };
        let black = seen(INK, paper);
        let edge = if printed { mix(black, PAPER, 0.62) } else { black };
        let tone = |c: Rgba| mix(c, paper, fade);
        let hint = self.hint;
        let moved = |i: usize| match hint {
            Some((hq, hl)) if hinted && hq == q && i > hl => gap.by,
            _ => f.y - frame0_y,
        };
        let t = self.solved.get(&q).map(|s| self.now - s);
        let ease = |from: f64, len: f64| {
            let k = t.map_or(0.0, |t| ((t - from) / len).clamp(0.0, 1.0)) as f32;
            1.0 - (1.0 - k).powi(3)
        };
        let (close, pop) = (ease(0.1, 0.6), if self.shelf.prefs.party { ease(0.6, 0.4) } else { 0.0 });
        let bar = bar_width(self.shelf.prefs.bar);
        let good = self.mark(State::Right);
        let marks = (
            good,
            self.mark(State::Wrong),
            self.mark(State::Reading),
            self.mark(State::Unread),
            self.mark(State::DomainOnly),
        );

        let auto = n.questions[q].auto;
        if auto {
            if !scripted {
                let marks: Option<Vec<Option<Option<LiveMark>>>> = self.notes[id].line_states().get(&q).map(|states| {
                    let has_math = states.iter().any(|s| !matches!(s, LineState::Unsupported(_)));
                    let texts = self.notes[id].line_texts.get(&q);
                    lines
                        .iter()
                        .enumerate()
                        .map(|(i, _)| {
                            let state = states.get(i)?;
                            let draw = match state {
                                LineState::Proven
                                | LineState::Recovered
                                | LineState::Limit { .. }
                                | LineState::Derivative { .. }
                                | LineState::Trig { .. }
                                | LineState::Unit
                                | LineState::Application
                                | LineState::Integral { .. }
                                | LineState::Definite
                                | LineState::Improper { .. }
                                | LineState::Area
                                | LineState::Series { .. }
                                | LineState::Given
                                | LineState::Probability
                                | LineState::Stats
                                | LineState::Discrete
                                | LineState::LongDivision => Some(LiveMark::Check),
                                LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => Some(LiveMark::Diamond),
                                LineState::Wrong { .. } => Some(LiveMark::Cross),
                                LineState::Carried { .. } => Some(LiveMark::Link),
                                LineState::Premise => None,
                                LineState::Unsupported(err) => {
                                    let reader_unsure = matches!(
                                        err,
                                        crate::math::StepError::Unreadable
                                            | crate::math::StepError::AmbiguousReading
                                            | crate::math::StepError::TornRow
                                            | crate::math::StepError::WeakReading
                                            | crate::math::StepError::IsolatedWrong
                                    );
                                    let has_text = texts
                                        .and_then(|t| t.get(i))
                                        .is_some_and(|s| !s.trim().is_empty());
                                    if has_math || reader_unsure || has_text {
                                        None
                                    } else {
                                        return None;
                                    }
                                }
                            };
                            Some(draw)
                        })
                        .collect()
                });
                match marks {
                    Some(line_marks) => {
                        for (i, (line, mark)) in lines.iter().zip(line_marks).enumerate() {
                            let Some(draw) = mark else { continue };
                            let right = wide.get(i).copied().unwrap_or(line.right);
                            let dy = moved(i);
                            let (mx, my) = (right + 18.0, (line.top + line.bottom) / 2.0 + dy);
                            let c = tone(self.mark(line.state));
                            if draw == Some(LiveMark::Cross) {
                                if let Some(mut wr) = self.cached_wrong_rect(id, q, i, line.fingerprint) {
                                    wr.y += dy;
                                    self.draw_wrong_tint(wr, self.mark(line.state), paper, fade);
                                }
                            }
                            match draw {
                                Some(m) => self.live_marker(m, mx, my, c),
                                None => {
                                    let answered = if self.shelf.prefs.live_sums {
                                        self.live_answer(id, q, i)
                                            .is_some_and(|answer| self.live_answer_at(id, right, line.top + dy, line.bottom + dy, &answer))
                                    } else {
                                        false
                                    };
                                    if !answered {
                                        self.verdict_at(mx, my);
                                        self.scene.over.fill(rect(mx - 5.0, my - 1.0, 10.0, 2.0), c);
                                    }
                                }
                            }
                        }
                        if !self.reading {
                            let c: Camera = self.camera;
                            for (i, line) in lines.iter().enumerate() {
                                let right = wide.get(i).copied().unwrap_or(line.right);
                                let my = moved(i);
                                let r = rect(line.left - 16.0, line.top + my - 4.0, (right - line.left) + 48.0, (line.bottom - line.top) + 8.0);
                                self.hit(c.to_screen(r), Hit::LiveStep(q, i));
                            }
                        }
                    }
                    None if self.reader_seen => {
                        for (i, line) in lines.iter().enumerate() {
                            let c = tone(self.mark(line.state));
                            let right = wide.get(i).copied().unwrap_or(line.right);
                            let dy = moved(i);
                            self.live_marker(LiveMark::Pending, right + 18.0, (line.top + line.bottom) / 2.0 + dy, c);
                        }
                        if !self.reading {
                            let c: Camera = self.camera;
                            for (i, line) in lines.iter().enumerate() {
                                let right = wide.get(i).copied().unwrap_or(line.right);
                                let my = moved(i);
                                let r = rect(line.left - 16.0, line.top + my - 4.0, (right - line.left) + 48.0, (line.bottom - line.top) + 8.0);
                                self.hit(c.to_screen(r), Hit::LiveStep(q, i));
                            }
                        }
                    }
                    None => {}
                }
            }
            return;
        }

        let l = &mut self.scene.mid;
        let (x, y, r, b) = (f.x, f.y, f.right(), f.bottom());
        let side = 2.0;
        if pop > 0.0 {
            // A block behind the frame, peeking out below and to the right.
            let o = 12.0 * pop;
            for s in [rect(r, y + o, o, f.h), rect(x + o, b, f.w, o)] {
                l.fill(s, tone(black));
            }
            l.path(&[[r, y + o], [r + o, y + o], [r + o, b + o], [x + o, b + o], [x + o, b]], side, tone(black));
        }
        l.fill(rect(x, y, f.w, side), tone(edge));
        l.fill(rect(x, b - side, f.w, side), tone(edge));
        l.fill(rect(r - side, y, side, f.h), tone(edge));

        // The left edge is the result: one stretch per line of work.
        let mut at = y;
        let mut targets = Vec::new();
        for (i, line) in lines.iter().enumerate() {
            let top = if i == 0 { y } else { (lines[i - 1].bottom + line.top) / 2.0 + moved(i) };
            let end = lines.get(i + 1).map_or(line.bottom + 16.0, |m| (line.bottom + m.top) / 2.0) + moved(i);
            let end = end.min(b);
            if top > at {
                l.fill(rect(x, at, side, top - at), tone(edge));
            }
            let c = tone(match line.state {
                State::Right => marks.0,
                State::Wrong => marks.1,
                State::Reading => marks.2,
                State::Unread => marks.3,
                State::DomainOnly => marks.4,
            });
            if line.state == State::Wrong {
                let (n, w) = (x - NOTCH, bar.min(NOTCH - 2.0));
                l.fill(rect(n, top, NOTCH + 2.0, end - top), paper);
                l.fill(rect(n, top, w, end - top), c);
                l.fill(rect(n, top, NOTCH + 2.0, w), c);
                l.fill(rect(n, end - w, NOTCH + 2.0, w), c);
                targets.push((rect(x - 34.0, top, 62.0, end - top), i));
            } else {
                // The sliver past the end hides the seam with the next line.
                l.fill(rect(x, top, bar, (end - top + 0.6).min(b - top)), c);
            }
            at = end;
        }
        if b > at {
            l.fill(rect(x, at, side, b - at), tone(edge));
        }

        // Solved: the box closes in green.
        if close > 0.0 {
            let w = 4.0;
            let mut left = close * 2.0 * (f.w + f.h);
            let mut leg = |len: f32, go: &mut dyn FnMut(f32)| {
                let d = left.min(len);
                if d > 0.0 {
                    go(d);
                }
                left -= d;
            };
            let g = tone(good);
            leg(f.h, &mut |d| l.fill(rect(x, y, bar, d), g));
            leg(f.w, &mut |d| l.fill(rect(x, b - w, d, w), g));
            leg(f.h, &mut |d| l.fill(rect(r - w, b - d, w, d), g));
            leg(f.w, &mut |d| l.fill(rect(r - d, y, d, w), g));
        }

        // A division scaffold's guides (CHK-10): neutral rules, never
        // the green or red that mean right and wrong. They sit in the
        // same bands the cells are read from, and follow an open hint
        // gap the way the ink below the cut does.
        if let Some(scaffold) = n.questions[q].division {
            let c = tone(mix(edge, paper, 0.45));
            for (a, b) in scaffold.guides(n.questions[q].frame) {
                let ay = a[1] + gap.shift(Some(q), a[0], a[1]);
                let by = b[1] + gap.shift(Some(q), b[0], b[1]);
                l.line(a[0], ay, b[0], by, 2.0, c);
            }
        }

        let tab = if printed {
            let (w, h) = (46.0_f32.min(f.w), 34.0_f32.min(f.h));
            rect(r - w, y, w, h)
        } else {
            rect(x, y, 54.0, 40.0)
        };
        l.fill(tab, tone(mix(if printed { mix(black, PAPER, 0.25) } else { black }, good, close)));
        let size = if printed { 17.0_f32.min(tab.h * 0.65) } else { 20.0 };
        l.text_mid(&mut self.scene.text, Face::SemiBold, size, tab.x + tab.w / 2.0, y + tab.h / 2.0 + size * 0.35, if close > 0.5 { PAPER } else { paper }, &number);
        // Steps left, beside the tab: neutral dots, never a verdict colour,
        // and never a mark that the question is solved.
        if let Some(left) = steps {
            let c = tone(mix(edge, paper, 0.45));
            let span = left as f32 * 9.0 - 4.0;
            // A printed question's tab sits at the right margin, so the dots
            // run left of it when they would not fit on the paper otherwise.
            let mut at = if span <= PAGE_W - 8.0 - (tab.right() + 10.0) {
                tab.right() + 10.0
            } else {
                (tab.x - 8.0 - span).max(8.0)
            };
            let cy = tab.y + tab.h / 2.0;
            for _ in 0..left {
                l.round(rect(at, cy - 2.5, 5.0, 5.0), 2.5, 0.0, c, c);
                at += 9.0;
            }
        }

        // The visible way to grow this box by hand: a neutral grip just
        // below its bottom edge at the right margin, outside the writing
        // area. Only a drag starting on it grows the box; pen strokes
        // anywhere else are ink. Shown only where it covers no other
        // question's box, and never in reading mode.
        if printed && !self.reading {
            if let Some(mut grip) = crate::room::grow_handle(n, q) {
                grip.y += f.y - n.questions[q].frame.y;
                l.round(grip, 7.0, 1.5, tone(mix(black, PAPER, 0.25)), tone(edge));
                let (cx, cy) = (grip.x + grip.w / 2.0, grip.y + grip.h / 2.0);
                for dy in [-3.5, 0.0, 3.5] {
                    l.line(cx - 11.0, cy + dy, cx + 11.0, cy + dy, 2.0, tone(PAPER));
                }
            }
        }

        if !scripted {
            for (i, line) in lines.iter().enumerate() {
                // The same verdict `App::live_mark` reports, read from the
                // states already fetched instead of regrouping per line.
                let state_opt = self.notes[id].line_states().get(&q).and_then(|s| s.get(i)).cloned();
                let mark = match state_opt.as_ref() {
                    Some(state) => match state {
                        LineState::Proven
                        | LineState::Recovered
                        | LineState::Limit { .. }
                        | LineState::Derivative { .. }
                        | LineState::Trig { .. }
                        | LineState::Unit
                        | LineState::Application
                        | LineState::Integral { .. }
                        | LineState::Definite
                        | LineState::Improper { .. }
                        | LineState::Area
                        | LineState::Series { .. }
                        | LineState::Given
                        | LineState::Probability
                        | LineState::Stats
                        | LineState::Discrete
                        | LineState::LongDivision => Some(LiveMark::Check),
                        LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => Some(LiveMark::Diamond),
                        LineState::Wrong { .. } => Some(LiveMark::Cross),
                        LineState::Carried { .. } => Some(LiveMark::Link),
                        LineState::Unsupported(_) | LineState::Premise => None,
                    },
                    None => Some(if self.reader_seen { LiveMark::Pending } else { LiveMark::Unavailable }),
                };
                let Some(mark) = mark else {
                    if self.shelf.prefs.live_sums {
                        if let Some(answer) = self.live_answer(id, q, i) {
                            let right = wide.get(i).copied().unwrap_or(line.right);
                            let dy = moved(i);
                            self.live_answer_at(id, right, line.top + dy, line.bottom + dy, &answer);
                        }
                    }
                    continue;
                };
                let c = tone(self.mark(line.state));
                let right = wide.get(i).copied().unwrap_or(line.right);
                let dy = moved(i);
                // Highlight the exact wrong character directly on the
                // handwritten ink line (not just the side mark).
                if mark == LiveMark::Cross {
                    if let Some(mut wr) = self.cached_wrong_rect(id, q, i, line.fingerprint) {
                        wr.y += dy;
                        self.draw_wrong_tint(wr, self.mark(line.state), paper, fade);
                    }
                }
                self.live_marker(mark, right + 18.0, (line.top + line.bottom) / 2.0 + dy, c);
            }
        }

        if !self.reading {
            let c: Camera = self.camera;
            if chrome > 0.5 {
                self.hit(c.to_screen(tab), Hit::Question(q));
            }
            if scripted {
                if chrome > 0.5 {
                    for (r, i) in targets {
                        self.hit(c.to_screen(r), Hit::Line(q, i));
                    }
                }
            } else {
                // Feedback stays reachable after the tools tuck away.
                for (i, line) in lines.iter().enumerate() {
                    let right = wide.get(i).copied().unwrap_or(line.right);
                    let my = moved(i);
                    let r = rect(line.left - 16.0, line.top + my - 4.0, (right - line.left) + 48.0, (line.bottom - line.top) + 8.0);
                    self.hit(c.to_screen(r), Hit::LiveStep(q, i));
                }
            }
            // A printed row inside this box can be tapped to offer it as
            // the question's premise. Registered last so it wins where
            // it overlaps a line above the ink; a pen that moves still
            // writes. Rows outside the frame are never offered.
            let frame_shift = f.y - self.notes[id].questions[q].frame.y;
            for (si, abs) in &print_rows {
                let shifted = rect(abs.x, abs.y + frame_shift, abs.w, abs.h);
                self.hit(c.to_screen(shifted.grow(6.0)), Hit::PrintLine(q, *si));
            }
        }
    }

    /// The accepted printed premise stays outlined so its binding is
    /// visible, and a tapped printed row gets its choice: use it as the
    /// premise, or remove the premise already bound to that row. Neither
    /// outline is a verdict colour: print is not student work.
    fn draw_premise_pick(&mut self, gap: &Gap, paper: Rgba) {
        let Screen::Note(i) = self.screen else { return };
        if self.reading {
            return;
        }
        let cam = self.camera;
        let ink = seen(TEXT, paper);
        let muted = seen(SOFT, paper);
        // Outlines for every bound premise in the open note.
        let bound: Vec<(usize, Rect)> = self.notes[i]
            .alive()
            .filter_map(|q| self.notes[i].valid_premise(q).map(|p| (q, p.region)))
            .collect();
        let l = &mut self.scene.over;
        for (q, region) in &bound {
            let dy = gap.shift(Some(*q), region.x, region.y);
            let shifted = rect(region.x, region.y + dy, region.w, region.h);
            l.round(
                shifted.grow(3.0),
                5.0,
                2.0,
                alpha(PAPER, 0.0),
                alpha(muted, 0.9),
            );
        }
        let Some((q, span)) = self.premise_pick else {
            return;
        };
        let picked = (|| {
            let n = &self.notes[i];
            let question = n.questions.get(q)?;
            if !question.alive || question.script.is_some() {
                return None;
            }
            let page = page_at(question.frame.y);
            let layer = n.pages.get(page)?.text.as_ref()?;
            let row = layer.spans.get(span)?;
            let pr = page_rect(page);
            let abs = rect(
                pr.x + row.region.x,
                pr.y + row.region.y,
                row.region.w,
                row.region.h,
            );
            let f = question.frame;
            if abs.x < f.x || abs.y < f.y || abs.right() > f.right() || abs.bottom() > f.bottom() {
                return None;
            }
            let is_premise = n.valid_premise(q).is_some_and(|p| p.region == abs);
            Some((abs, is_premise))
        })();
        let Some((abs, is_premise)) = picked else {
            self.premise_pick = None;
            self.dirty = true;
            return;
        };
        let dy = gap.shift(Some(q), abs.x, abs.y);
        let shifted = rect(abs.x, abs.y + dy, abs.w, abs.h);
        let l = &mut self.scene.over;
        l.round(shifted.grow(3.0), 5.0, 2.5, alpha(PAPER, 0.0), alpha(PLUM, 1.0));
        let (label, hit) = if is_premise {
            ("Remove premise", Hit::DropPremise(q))
        } else {
            ("Use as premise", Hit::UsePremise(q))
        };
        let baseline = shifted.bottom() + 30.0;
        let end = {
            let t = &mut self.scene.text;
            l.text(t, Face::SemiBold, 19.0, shifted.x, baseline, ink, label)
        };
        l.fill(rect(shifted.x, baseline + 5.0, end - shifted.x, 1.5), muted);
        let r = cam.to_screen(rect(shifted.x - 8.0, baseline - 20.0, end - shifted.x + 16.0, 32.0));
        self.hit(r, hit);
    }

    /// Live visual feedback while two fingers expand or close a checked step.
    fn draw_step_pinch_preview(&mut self, id: usize) {
        let Some((q, line_idx, progress, opening)) = self.step_pinch_preview() else { return };
        let Some(note) = self.notes.get(id) else { return };
        let Some(line) = note.lines(q).get(line_idx).copied() else { return };
        let frame = note.questions[q].frame;
        let paper = TINTS[note.tint as usize % TINTS.len()];
        let x = line.left.max(frame.x + 16.0);
        let w = (frame.right() - x - 24.0).clamp(120.0, 620.0);
        let y = line.bottom + 8.0;
        let ready = progress >= 1.0;
        let base = if ready { seen(TEXT, paper) } else { seen(SOFT, paper) };
        let c = if ready { alpha(base, 0.90) } else { alpha(base, 0.34 + 0.46 * progress) };
        let bar_w = w * (0.25 + 0.75 * progress);
        let l = &mut self.scene.over;
        l.fill(rect(x, y, bar_w, if ready { 3.0 } else { 2.0 }), c);
        let label = if opening {
            if ready { "Release to expand step" } else { "Spread to expand step" }
        } else if ready {
            "Release to close"
        } else {
            "Pinch to close"
        };
        let t = &mut self.scene.text;
        l.text(t, Face::SemiBold, 15.0, x, y + 20.0, c, label);
    }

    /// A small read-only explanation under a live handwritten line, with
    /// wrong-glyph highlighting and optional ghost math correction row.
    fn draw_live_tip(&mut self) {
        let Some(h) = self.live_tip.clone() else {
            self.forget_tip_shown();
            return;
        };
        let k = self.hint_open.now(self.now);
        if k <= 0.0 {
            self.forget_tip_shown();
            return;
        }
        let x = h.x;
        let y = h.bottom + 6.0;
        let w = h.w.clamp(180.0, 620.0);
        // Only a step the checker proved wrong itself may be explained
        // online; carried and grey lines point at their root instead.
        let (can_explain, paper) = match self.screen {
            Screen::Note(i) => (
                matches!(
                    self.notes[i].line_states().get(&h.q).and_then(|s| s.get(h.line)),
                    Some(LineState::Wrong { .. })
                ),
                TINTS[self.notes[i].tint as usize % TINTS.len()],
            ),
            _ => (false, PAPER),
        };
        let ink = seen(TEXT, paper);
        let muted = seen(SOFT, paper);
        let right_color = self.mark(State::Right);

        // The wrong character is marked on the handwriting itself, so the
        // tip never repeats the line. It says what is wrong, then, one level
        // at a time, the fix and the answer at the handwriting's own size.
        use crate::app::TipReveal;
        let em = (h.size * 0.6).clamp(24.0, 40.0);
        // While a finger pulls the open tip, the next level shows through
        // on the way down and the whole tip fades on the way up.
        let pull = self.tip_pulling();
        let k = k * (1.0 + pull.min(0.0) * 0.7);
        let next = Self::next_tip_level(&h);
        let shows = |level: TipReveal| {
            if h.reveal >= level {
                1.0
            } else if next == level && next > h.reveal {
                pull.max(0.0) * 0.6
            } else {
                0.0
            }
        };
        let (fix_a, answer_a) = (shows(TipReveal::Equation), shows(TipReveal::Answer));
        let ghost_lay = if fix_a > 0.0 {
            h.ghost_text.as_deref().and_then(|s| crate::mathtext::layout(s, &self.scene.text))
        } else {
            None
        };
        let has_distinct_answer = h.final_answer.is_some() && Self::tip_has_distinct_answer(&h);
        let answer_lay = if answer_a > 0.0 && has_distinct_answer {
            h.final_answer.as_deref().and_then(|s| crate::mathtext::layout(s, &self.scene.text))
        } else {
            None
        };
        // "Read as ..." only repeats the line the highlight already sits on.
        let shown_message = h
            .wrong_text
            .as_deref()
            .and_then(|cur| h.message.strip_suffix(&format!(" Read as {cur}.")))
            .unwrap_or(&h.message);
        // A wrong step with a fix or an answer to show says nothing at rest:
        // the red mark on the character and the cross already say where.
        // A tap or pull on the line shows the fix, then the answer. Only a
        // wrong step with nothing more to show keeps its words.
        let quiet = can_explain && (h.ghost_text.is_some() || h.final_answer.is_some() || h.answer.is_some());
        let revealed = h.reveal >= TipReveal::Equation || answer_a >= 1.0;
        let text = match (&h.answer, revealed, ghost_lay.is_some() || answer_lay.is_some()) {
            (Some(answer), true, false) if quiet => format!("Try {answer}."),
            // Shown, but the fix could not be set as maths: say what is
            // wrong rather than leave an empty tip.
            (None, true, false) if quiet => shown_message.to_string(),
            _ if quiet => String::new(),
            (Some(answer), true, false) => format!("{shown_message} Try {answer}."),
            _ => shown_message.to_string(),
        };
        let lines = if text.is_empty() { Vec::new() } else { self.scene.text.wrap(Face::Regular, 19.0, &text, w) };
        let mut yy = y + 10.0;
        for line in &lines {
            self.scene.over.text(&mut self.scene.text, Face::Regular, 19.0, x, yy + 18.0, alpha(ink, 0.82 * k), line.trim_end());
            yy += 25.0;
        }
        // One typeset row, faded in by `a`, starting where the words start.
        let row = |app: &mut App, lay: &crate::mathtext::Layout, a: f32, changed: Option<(usize, usize)>, yy: &mut f32| {
            let h_row = (lay.ascent + lay.descent) * em;
            let top = *yy + 12.0 * a - (1.0 - a) * 10.0;
            let base = top + lay.ascent * em;
            crate::mathtext::draw_ghost_row(
                &mut app.scene.over,
                &mut app.scene.text,
                lay,
                em,
                x,
                base,
                crate::mathtext::SpanStyle {
                    base: alpha(ink, a * k),
                    highlight: changed,
                    color: alpha(if changed.is_some() { right_color } else { ink }, a * k),
                },
            );
            let r = rect(x - 4.0, top - 6.0, (lay.width * em + 16.0).min(w + 8.0), h_row + 12.0);
            *yy += (12.0 + h_row) * a;
            r
        };
        let mut ghost_hit: Option<Rect> = None;
        if let Some(ref gl) = ghost_lay {
            let r = row(self, gl, fix_a, h.ghost_changed, &mut yy);
            ghost_hit = Some(self.camera.to_screen(r));
        }
        if let Some(ref al) = answer_lay {
            row(self, al, answer_a, None, &mut yy);
        }
        // The way to say what the line really says, when the reader got it
        // wrong or could not read it. An underlined text button. A quiet
        // tip says nothing at rest, so there it waits until the tip opens.
        let mut fix_hit: Option<Rect> = None;
        if !self.reading && (revealed || !quiet) && self.tip_target(h.q, h.line).is_some() {
            let label = match h.wrong_text.as_deref() {
                Some(t) if !t.trim().is_empty() => "Fix reading",
                _ => "Type this line",
            };
            let baseline = yy + 30.0;
            let t = &mut self.scene.text;
            let l = &mut self.scene.over;
            let end = l.text(t, Face::Regular, 17.0, x, baseline, alpha(ink, k), label);
            l.fill(rect(x, baseline + 4.0, end - x, 1.0), alpha(muted, k));
            fix_hit = Some(self.camera.to_screen(rect(x - 6.0, baseline - 18.0, end - x + 12.0, 28.0)));
            yy = baseline + 10.0;
        }
        // The whole tip is the handle: a tap or pull anywhere on it moves it
        // on. Only wrong steps take it, so other tips stay out of the way of
        // two-finger pinch and zoom.
        let (hq, hline) = (h.q, h.line);
        let explain = h.explain.clone();
        let card_screen = self.camera.to_screen(rect(x - 8.0, y, w + 16.0, yy - y + 8.0));
        // Empty paper under a quiet tip stays paper.
        if can_explain && yy > y + 10.5 {
            self.hit(card_screen, Hit::LiveTipCard(hq, hline));
        }
        if let Some(gr) = ghost_hit {
            self.hit(gr, Hit::LiveTipGhost(hq, hline));
        }
        // Registered after the card so a tap on it is never a drag.
        if let Some(r) = fix_hit {
            self.hit(r, Hit::LiveFix(hq, hline));
        }
        let mut tip_bottom = yy + 8.0;
        if can_explain {
            // An underlined text button, like Ignore on a typed hint.
            let button = |app: &mut App, bx: f32, baseline: f32, label: &str, bold: bool, hit: Hit| {
                let t = &mut app.scene.text;
                let l = &mut app.scene.over;
                let face = if bold { Face::SemiBold } else { Face::Regular };
                let end = l.text(t, face, 18.0, bx, baseline, alpha(ink, k), label);
                l.fill(rect(bx, baseline + 4.0, end - bx, 1.0), alpha(muted, k));
                let r = app.camera.to_screen(rect(bx - 6.0, baseline - 17.0, end - bx + 12.0, 26.0));
                app.hit(r, hit);
                end
            };
            match &explain {
                // No "Explain online" button or unsolicited consent card on
                // wrong math steps — keep the tip clean and local.
                None => {}
                Some(ExplainUi::Consent { host, model, preview, .. }) => {
                    let t = &mut self.scene.text;
                    let l = &mut self.scene.over;
                    let rows: Vec<String> =
                        preview.split('\n').flat_map(|part| t.wrap(Face::Regular, 16.0, part, w)).collect();
                    let dest = t.wrap(Face::SemiBold, 18.0, &format!("Send to {host}?"), w);
                    let model_rows = t.wrap(Face::Regular, 16.0, &format!("Model: {model}"), w);
                    let bottom = yy
                        + 14.0
                        + 21.0 * dest.len() as f32
                        + 21.0 * model_rows.len() as f32
                        + 21.0 * rows.len() as f32
                        + 16.0
                        + 34.0
                        + 16.0;
                    tip_bottom = tip_bottom.max(bottom);
                    l.fill(rect(x - 8.0, yy + 10.0, w + 16.0, bottom - yy - 10.0), alpha(paper, k));
                    yy += 14.0;
                    for line in &dest {
                        yy += 21.0;
                        l.text(t, Face::SemiBold, 18.0, x, yy, alpha(ink, k), line.trim_end());
                    }
                    for line in &model_rows {
                        yy += 21.0;
                        l.text(t, Face::Regular, 16.0, x, yy, alpha(ink, k), line.trim_end());
                    }
                    for line in &rows {
                        yy += 21.0;
                        l.text(t, Face::Regular, 16.0, x, yy, alpha(ink, k), line.trim_end());
                    }
                    yy += 16.0;
                    l.text(t, Face::Regular, 15.0, x, yy, alpha(muted, k), "Only the text above is sent.");
                    yy += 30.0;
                    let end = button(self, x, yy, "Send", true, Hit::ExplainSend);
                    button(self, end + 40.0, yy, "Cancel", false, Hit::ExplainCancel);
                }
                Some(ExplainUi::Waiting { host, .. }) => {
                    yy += 18.0;
                    tip_bottom = tip_bottom.max(yy + 32.0);
                    let l = &mut self.scene.over;
                    let t = &mut self.scene.text;
                    l.text(t, Face::Regular, 18.0, x, yy + 22.0, alpha(muted, k), &format!("Asking {host}…"));
                }
                Some(ExplainUi::Done(text)) => {
                    let t = &mut self.scene.text;
                    let l = &mut self.scene.over;
                    let rows = t.wrap(Face::Regular, 18.0, text, w);
                    let bottom = yy + 16.0 + 28.0 + 24.0 * rows.len() as f32 + 8.0;
                    tip_bottom = tip_bottom.max(bottom);
                    l.fill(rect(x - 8.0, yy + 12.0, w + 16.0, bottom - yy - 12.0), alpha(paper, k));
                    yy += 16.0;
                    l.text(t, Face::SemiBold, 17.0, x, yy + 22.0, alpha(ink, k), "AI explanation (may be wrong):");
                    yy += 28.0;
                    for line in &rows {
                        yy += 24.0;
                        l.text(t, Face::Regular, 18.0, x, yy, alpha(ink, k), line.trim_end());
                    }
                }
                Some(ExplainUi::Failed(error)) => {
                    yy += 18.0;
                    tip_bottom = tip_bottom.max(yy + 32.0);
                    let l = &mut self.scene.over;
                    let t = &mut self.scene.text;
                    l.text(t, Face::Regular, 17.0, x, yy + 22.0, alpha(muted, k), &error.message());
                }
            }
        }
        if self.hint_open.to > 0.0 {
            let explain_stage = match &explain {
                None => 0u8,
                Some(ExplainUi::Consent { .. }) => 1,
                Some(ExplainUi::Waiting { .. }) => 2,
                Some(ExplainUi::Done(_)) => 3,
                Some(ExplainUi::Failed(_)) => 4,
            };
            let stage = (explain_stage << 2) | (h.reveal as u8);
            self.reveal_live_tip((hq, hline, stage), y, tip_bottom);
        }
    }

    /// A line's verdict is drawn here, and a tap on it opens its tip.
    fn verdict_at(&mut self, x: f32, y: f32) {
        self.verdicts.push(self.camera.to_screen(rect(x - 7.0, y - 7.0, 14.0, 14.0)));
    }

    /// A shape for right, wrong, carried, domain-only, pending or unavailable, independent of colour.
    fn live_marker(&mut self, mark: LiveMark, x: f32, y: f32, c: Rgba) {
        // A line still waiting has no verdict yet, and the hand's next
        // multiplication dot may go right where it waits.
        if !matches!(mark, LiveMark::Pending | LiveMark::Unavailable) {
            self.verdict_at(x, y);
        }
        let l = &mut self.scene.over;
        match mark {
            LiveMark::Check => l.path(&[[x - 7.0, y], [x - 2.0, y + 5.0], [x + 7.0, y - 7.0]], 2.2, c),
            LiveMark::Cross => {
                l.line(x - 6.0, y - 6.0, x + 6.0, y + 6.0, 2.2, c);
                l.line(x - 6.0, y + 6.0, x + 6.0, y - 6.0, 2.2, c);
            }
            LiveMark::Diamond => {
                l.path(&[[x, y - 7.0], [x + 7.0, y], [x, y + 7.0], [x - 7.0, y], [x, y - 7.0]], 2.2, c)
            }
            LiveMark::Link => {
                l.path(&[[x - 9.0, y - 5.0], [x - 3.0, y - 5.0], [x - 3.0, y + 5.0], [x - 9.0, y + 5.0]], 2.0, c);
                l.path(&[[x + 3.0, y - 5.0], [x + 9.0, y - 5.0], [x + 9.0, y + 5.0], [x + 3.0, y + 5.0]], 2.0, c);
                l.line(x - 3.0, y, x + 3.0, y, 2.0, c);
            }
            LiveMark::Pending => {
                for dx in [-5.0, 0.0, 5.0] {
                    l.line(x + dx, y, x + dx, y + 0.1, 2.2, c);
                }
            }
            LiveMark::Unavailable => {
                l.round(rect(x - 5.0, y - 5.0, 10.0, 10.0), 5.0, 1.4, alpha(c, 0.0), c);
                l.line(x - 3.5, y + 3.5, x + 3.5, y - 3.5, 1.4, c);
            }
        }
    }

    fn draw_hint(&mut self, id: usize, gap: &Gap) {
        let Some((q, _)) = self.hint else { return };
        let Some(question) = self.notes[id].questions.get(q) else { return };
        let Some(script) = &question.script else { return };
        let f = question.frame;
        let tell = self.shelf.prefs.answers && !script.answer.is_empty();
        let hint = if tell { &script.answer } else { &script.hint };
        let k = ((gap.by / HINT - 0.45) / 0.55).clamp(0.0, 1.0);
        if k <= 0.0 {
            return;
        }
        let (x, y) = (f.x + 84.0, gap.cut);
        let t = &mut self.scene.text;
        let l = &mut self.scene.over;
        let w = f.right() - x - 24.0;
        l.fill(rect(x, y + 4.0, w, 1.0), alpha(LINE, k));
        l.fill(rect(x, y + gap.by - 8.0, w, 1.0), alpha(LINE, k));
        let end = l.text(t, Face::Regular, 22.0, x, y + 53.0, alpha(SOFT, k), hint);
        let ix = end + 28.0;
        let e = l.text(t, Face::Regular, 18.0, ix, y + 53.0, alpha(SOFT, k), "Ignore");
        l.fill(rect(ix, y + 57.0, e - ix, 1.0), alpha(SOFT, k));
        let r = rect(ix - 16.0, y + 24.0, e - ix + 32.0, 48.0);
        let r = self.camera.to_screen(r);
        self.hit(r, Hit::Ignore);
    }

    // ---- small copies of pages ----

    /// A page's ink, shrunk to `w` wide. Kept until the ink, the tint or
    /// the reader's verdicts change. A copy too big for the cache is drawn
    /// for this frame only, so a dense page never panics or lifts the cap.
    fn mini_ink(&mut self, i: usize, page: usize, w: f32) -> std::borrow::Cow<'_, [Mark]> {
        let n = &self.notes[i];
        let key = (n.id, page);
        let stamp = (n.rev(), w as u32, n.tint, n.states_rev());
        if self.minis.get(&key).is_some_and(|m| (m.rev, m.width, m.tint, m.states) == stamp) {
            self.mini_order.touch(&key);
            return std::borrow::Cow::Borrowed(&self.minis[&key].ink);
        }
        {
            let k = w / PAGE_W;
            let top = page_rect(page).y;
            let paper = TINTS[n.tint as usize % TINTS.len()];
            let mut l = Layer::default();
            l.clear(1.0, false);
            let pt = |x: f32, y: f32| [x * k, (y - top) * k];
            for k in n.alive().filter(|&k| !n.questions[k].auto) {
                let q = n.questions[k].frame;
                let c = pt(q.x, q.y);
                let d = pt(q.right(), q.bottom());
                l.path(&[c, [d[0], c[1]], d, [c[0], d[1]], c], 1.0, seen(INK, paper));
                // Green only once a checker says it's solved.
                if n.solved(k) {
                    l.path(&[c, [c[0], d[1]]], 2.0, OK);
                }
            }
            let mut items: Vec<&Item> = n.live_items().filter(|s| s.bounds.bottom() > top && s.bounds.y < top + PAGE_H).collect();
            // Highlighter goes underneath.
            items.sort_by_key(|s| match s.body {
                Body::Graph(_) => 0,
                Body::Ink { nib: Nib::Marker, .. } => 1,
                _ => 2,
            });
            for s in items {
                match &s.body {
                    Body::Ink { points, nib, color } => {
                        let least = if *nib == Nib::Marker { 0.5 } else { 0.55 };
                        let c = match nib {
                            Nib::Marker => mix(*color, paper, if dark(paper) { 0.6 } else { 0.0 }),
                            _ => seen(*color, paper),
                        };
                        let Some(first) = points.first() else { continue };
                        let mut last = pt(first.x, first.y);
                        for (j, p) in points.iter().enumerate() {
                            let q = pt(p.x, p.y);
                            if j + 1 == points.len() || (q[0] - last[0]).hypot(q[1] - last[1]) > 1.2 {
                                let r = (p.r * k).max(least);
                                l.capsule(last, q, r, r, c);
                                last = q;
                            }
                        }
                    }
                    Body::Words { text, size, color, look, .. } => {
                        for (j, r) in words::runs(&self.scene.text, text, *size, look, 0, s.bounds.w, false).iter().enumerate() {
                            let (x, y) = (s.bounds.x + r.x, s.bounds.y + (j as f32 * LEAD + 0.68) * size);
                            if r.mark != words::Mark::None {
                                let k0 = size * 0.4;
                                l.capsule(pt(s.bounds.x + k0, y), pt(s.bounds.x + k0 + 0.1, y), size * k * 0.3, size * k * 0.3, seen(*color, paper));
                            }
                            if r.w > 0.0 {
                                l.capsule(pt(x, y), pt(x + r.w, y), size * k * 0.2, size * k * 0.2, mix(seen(*color, paper), paper, 0.35));
                            }
                        }
                    }
                    Body::Graph(g) => {
                        for m in g.marks(&self.scene.text, s.bounds, paper) {
                            match m {
                                Drawn::Box(r, ..) => {
                                    let (a, b) = (pt(r.x, r.y), pt(r.right(), r.bottom()));
                                    l.path(&[a, [b[0], a[1]], b, [a[0], b[1]], a], 0.8, mix(paper, seen(INK, paper), 0.4));
                                }
                                Drawn::Path(p, w, c) if w * k > 0.35 => p.windows(2).for_each(|s| l.capsule(pt(s[0][0], s[0][1]), pt(s[1][0], s[1][1]), 0.5, 0.5, c)),
                                _ => {}
                            }
                        }
                    }
                    Body::Picture(_) | Body::Link { .. } => {}
                }
            }
            let mini = crate::app::Mini { rev: stamp.0, width: stamp.1, tint: stamp.2, states: stamp.3, ink: l.shapes };
            let bytes = mini.bytes();
            if bytes <= MINI_LIMIT.bytes {
                cache_put(
                    &mut self.minis,
                    &mut self.mini_order,
                    &mut self.minis_bytes,
                    key,
                    mini,
                    bytes,
                    |m| m.bytes(),
                    MINI_LIMIT,
                );
                return std::borrow::Cow::Borrowed(&self.minis[&key].ink);
            }
            // The fresh copy is over budget: drop any stale copy of the same
            // page so an old bitmap is never kept past its revision.
            if let Some(old) = self.minis.remove(&key) {
                self.minis_bytes -= old.bytes();
                self.mini_order.remove(&key);
            }
            std::borrow::Cow::Owned(mini.ink)
        }
    }

    /// Draws page `page` of note `i` in `r`, which shows its top part.
    pub(crate) fn mini(&mut self, i: usize, page: usize, r: Rect, ui: bool) {
        let n = &self.notes[i];
        let paper = TINTS[n.tint as usize % TINTS.len()];
        let k = r.w / PAGE_W;
        // Only the page's picture number is needed here; cloning the page
        // would copy its whole text layer on every frame.
        let Some(back) = n.pages.get(page).map(|p| p.back) else { return };
        let template = n.template;
        if n.locked && !ui {
            let l = &mut self.scene.under;
            l.fill(r, LINE);
            icon(&mut self.scene.mid, LOCK, r.x + r.w / 2.0, r.y + r.h / 2.0, (r.w / 60.0).min(1.8), TEXT);
            return;
        }
        let pr = page_rect(page);
        let mut pictures: Vec<(u64, Rect)> = Vec::new();
        if let Some(b) = back {
            pictures.push((b, pr));
        }
        for s in n.live_items() {
            if let Body::Picture(id) = s.body {
                if s.bounds.overlaps(&pr) {
                    pictures.push((id, s.bounds));
                }
            }
        }
        let s = &mut self.scene;
        let l = if ui { &mut s.ui } else { &mut s.under };
        l.fill(r, if back.is_some() { PAPER } else { paper });
        // Too small to read as a pattern.
        if back.is_none() && r.w > 100.0 {
            rule(l, r, template, k, paper);
        }
        for (id, b) in pictures {
            let b = rect(r.x + b.x * k, r.y + (b.y - pr.y) * k, b.w * k, b.h * k);
            if !b.overlaps(&r) {
                continue;
            }
            let c = rect(b.x.max(r.x), b.y.max(r.y), 0.0, 0.0);
            let c = rect(c.x, c.y, b.right().min(r.right()) - c.x, b.bottom().min(r.bottom()) - c.y);
            let uv = [(c.x - b.x) / b.w, (c.y - b.y) / b.h, (c.right() - b.x) / b.w, (c.bottom() - b.y) / b.h];
            if ui {
                s.ui_pictures.push((l.shapes.len(), (id, c, uv)));
            } else {
                s.pictures.push((id, c, uv));
            }
        }
        let key = (self.notes[i].id, page);
        let owned = match self.mini_ink(i, page, r.w) {
            std::borrow::Cow::Owned(v) => Some(v),
            std::borrow::Cow::Borrowed(_) => None,
        };
        let marks: &[Mark] = match &owned {
            Some(v) => v,
            None => &self.minis[&key].ink,
        };
        let l = if ui { &mut self.scene.ui } else { &mut self.scene.mid };
        for m in marks {
            if m.a[1].max(m.a[3]) < r.h - 1.0 && m.a[1].min(m.a[3]) > 0.0 && m.a[0].max(m.a[2]) < r.w && m.a[0].min(m.a[2]) > 0.0 {
                let mut shifted = *m;
                shifted.a[0] += r.x;
                shifted.a[1] += r.y;
                shifted.a[2] += r.x;
                shifted.a[3] += r.y;
                l.shapes.push(shifted);
            }
        }
    }
}

/// Maps a character span `(start, end)` in a read transcript onto the world
/// bounding box of the matching handwritten character(s) on `line_idx`.
///
/// First asks `glyphs` for the exact strokes that drew the span, when it is
/// sure of the match; an empty span becomes a caret in the gap. Otherwise
/// groups the line's ink strokes left-to-right into glyph clusters (merging
/// horizontally overlapping strokes like `=`, `+`, `×`): when the cluster
/// count matches the non-whitespace character count, returns the exact union
/// rect of those strokes; or falls back to proportional x-bounds across the
/// line's ink width.
pub(crate) fn ink_wrong_rect(note: &crate::model::Note, q: usize, line_idx: usize, text: &str, span: (usize, usize)) -> Option<Rect> {
    let rows = note.rows(q);
    let group = rows.groups.get(line_idx)?;
    let (s, e) = span;
    // Which strokes drew the wrong stretch, matched for certain from the
    // read text: the exact ink when the match is sure, a caret in the gap
    // for a missing term.
    let bounds: Vec<Rect> = group
        .strokes
        .iter()
        .filter_map(|&si| {
            let item = note.items().get(*rows.ids.get(si)?)?;
            let Body::Ink { points: ref pts, .. } = item.body else { return None };
            let (mut x0, mut y0, mut x1, mut y1) = (f32::INFINITY, f32::INFINITY, f32::NEG_INFINITY, f32::NEG_INFINITY);
            for p in pts {
                x0 = x0.min(p.x);
                y0 = y0.min(p.y);
                x1 = x1.max(p.x);
                y1 = y1.max(p.y);
            }
            x0.is_finite().then(|| rect(x0, y0, x1 - x0, y1 - y0))
        })
        .collect();
    if bounds.len() == group.strokes.len() {
        let byte = |c: usize| text.char_indices().nth(c).map_or(text.len(), |(b, _)| b);
        if s == e {
            return crate::glyphs::caret_of(text, byte(s), &bounds);
        }
        if let Some(ids) = crate::glyphs::strokes_of(text, byte(s)..byte(e), &bounds) {
            let mut it = ids.iter().map(|&k| bounds[k]);
            if let Some(first) = it.next() {
                let u = it.fold(first, |u, b| u.union(&b));
                return Some(rect(u.x, u.y, u.w.max(6.0), u.h.max(8.0)));
            }
        }
    }
    if s >= e {
        return None;
    }
    let non_ws: Vec<usize> = text
        .char_indices()
        .enumerate()
        .filter(|(_, (_, ch))| !ch.is_whitespace())
        .map(|(idx, _)| idx)
        .collect();
    if non_ws.is_empty() {
        return None;
    }
    let c_start = non_ws.iter().position(|&idx| idx >= s)?;
    let c_end = non_ws
        .iter()
        .rposition(|&idx| idx < e)
        .map_or(c_start + 1, |p| p + 1);
    if c_start >= c_end {
        return None;
    }
    let items = note.items();
    let mut boxes: Vec<(f32, f32, f32, f32)> = Vec::new();
    for &si in &group.strokes {
        let Some(&item_idx) = rows.ids.get(si) else { continue };
        let Some(item) = items.get(item_idx) else { continue };
        let Body::Ink { points: ref pts, .. } = item.body else { continue };
        let (mut x0, mut y0, mut x1, mut y1) = (f32::INFINITY, f32::INFINITY, f32::NEG_INFINITY, f32::NEG_INFINITY);
        for p in pts {
            x0 = x0.min(p.x);
            y0 = y0.min(p.y);
            x1 = x1.max(p.x);
            y1 = y1.max(p.y);
        }
        if x0.is_finite() && x1.is_finite() {
            boxes.push((x0, y0, x1, y1));
        }
    }
    if boxes.is_empty() {
        return None;
    }
    boxes.sort_by(|a, b| a.0.total_cmp(&b.0));
    let line_h = (group.bottom - group.top).max(12.0);
    let merge_gap = 0.14 * line_h;
    let mut clusters: Vec<(f32, f32, f32, f32)> = Vec::new();
    for b in boxes {
        if let Some(last) = clusters.last_mut() {
            if b.0 <= last.2 + merge_gap {
                last.0 = last.0.min(b.0);
                last.1 = last.1.min(b.1);
                last.2 = last.2.max(b.2);
                last.3 = last.3.max(b.3);
                continue;
            }
        }
        clusters.push(b);
    }
    if clusters.len() == non_ws.len() {
        let (mut x0, mut y0, mut x1, mut y1) = (f32::INFINITY, f32::INFINITY, f32::NEG_INFINITY, f32::NEG_INFINITY);
        for &(a, b, c, d) in &clusters[c_start..c_end] {
            x0 = x0.min(a);
            y0 = y0.min(b);
            x1 = x1.max(c);
            y1 = y1.max(d);
        }
        return Some(rect(x0, y0, (x1 - x0).max(6.0), (y1 - y0).max(8.0)));
    }
    let total = non_ws.len() as f32;
    let line_w = (group.right - group.left).max(1.0);
    let x0 = group.left + line_w * (c_start as f32 / total);
    let x1 = group.left + line_w * (c_end as f32 / total);
    Some(rect(x0, group.top, (x1 - x0).max(8.0), (group.bottom - group.top).max(10.0)))
}

impl App {
    /// What line `l` of question `q` comes to, when it ends in a bare '='
    /// and the note still holds the transcripts the answer came from.
    fn live_answer(&self, id: usize, q: usize, l: usize) -> Option<String> {
        let note = self.notes.get(id)?;
        let heard = self.heard.get(&(note.id, q))?;
        if note.line_texts.get(&q) != Some(&heard.texts) {
            return None;
        }
        heard.answers.get(l).cloned().flatten()
    }

    /// A live answer after a bare '=': soft grey text just past the ink,
    /// never green or red, never saved. Shown only with room beside the
    /// line: if any ink stands where the words would go, it is not drawn.
    /// Returns whether the answer was drawn.
    fn live_answer_at(&mut self, id: usize, right: f32, top: f32, bottom: f32, answer: &str) -> bool {
        if self.reading {
            return false;
        }
        let size = ((bottom - top) * 0.75).clamp(9.0, 30.0);
        let x = right + 12.0;
        let w = self.scene.text.width(Face::Regular, size, answer);
        let zone = rect(x - 4.0, top, w + 8.0, (bottom - top).max(1.0));
        let page = page_at(top + (bottom - top) / 2.0);
        let blocked = self.notes[id].live_items().any(|it| page_at(it.bounds.y + it.bounds.h / 2.0) == page && it.bounds.overlaps(&zone));
        if blocked {
            return false;
        }
        let c = if self.scene.night { dim(SOFT) } else { SOFT };
        self.scene.over.text(&mut self.scene.text, Face::Regular, size, x, bottom - size * 0.18, c, answer);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::{live_stroke, ribbon, LiveKey, INK_LIMIT, MINI_LIMIT};
    use crate::app::App;
    use crate::draw::Layer;
    use crate::model::{Body, Item, Nib, Note, Page, Point, Question, PAGE_H};
    use crate::theme::{INK, OK};

    fn live_points(n: usize) -> Vec<Point> {
        (0..n)
            .map(|i| Point {
                x: 100.0 + (i % 900) as f32,
                y: 300.0 + (i / 900) as f32 * 24.0 + if i % 2 == 0 { 0.0 } else { 1.5 },
                r: 1.3,
            })
            .collect()
    }

    fn same_shapes(a: &[crate::draw::Shape], b: &[crate::draw::Shape]) -> bool {
        a.len() == b.len()
            && a.iter().zip(b).all(|(a, b)| a.a == b.a && a.b == b.b && a.fill == b.fill && a.edge == b.edge && a.kind == b.kind)
    }

    #[test]
    fn a_live_redraw_builds_only_the_new_tail_and_matches_a_full_ribbon() {
        let pts = live_points(2000);
        let key = LiveKey {
            note: 1,
            nib: Nib::Ball,
            color: INK,
            paper: INK,
            dy: 0.0,
            camera: [0.0, 0.0, 1.0],
            density: 2.0,
            w: 1200.0,
            h: 750.0,
            pen: 1.3,
        };
        let mut layer = Layer::default();
        let mut other = Layer::default();
        let mut cache = None;
        for nib in [Nib::Ball, Nib::Pencil, Nib::Marker] {
            let mut key = key;
            key.nib = nib;
            cache = None;
            let mut last_built = 0;
            for n in 1..=pts.len() {
                cache = live_stroke(&mut layer, &mut other, &pts[..n], nib, INK, 0.0, cache, &key, 2.0);
                last_built = cache.as_ref().unwrap().built;
            }
            assert!(last_built <= 2, "the last {nib:?} redraw built {last_built} segments");
            let mut full = Layer::default();
            ribbon(&mut full, &pts, nib, 0.0, INK);
            assert!(same_shapes(&layer.shapes, &full.shapes), "the cached {nib:?} ribbon differs from a full ribbon");
        }

        // Dropping the cache rebuilds the whole known prefix, and a changed
        // pen key cannot reuse the old one.
        let mut changed = key;
        changed.pen += 0.5;
        let rebuilt = live_stroke(&mut layer, &mut other, &pts, Nib::Ball, INK, 0.0, cache, &changed, 2.0);
        assert_eq!(rebuilt.as_ref().unwrap().built, pts.len() - 1);
        let mut full = Layer::default();
        ribbon(&mut full, &pts, Nib::Ball, 0.0, INK);
        assert!(same_shapes(&layer.shapes, &full.shapes));
        let again = live_stroke(&mut layer, &mut other, &pts, Nib::Ball, INK, 0.0, None, &key, 2.0);
        assert_eq!(again.as_ref().unwrap().built, pts.len() - 1);
        assert!(same_shapes(&layer.shapes, &full.shapes));
    }

    #[test]
    fn a_question_is_grouped_when_it_is_first_drawn() {
        let mut n = Note::blank(986, "lazy rows", INK);
        // Forty boxes, one per screen-height, so only the first is drawn.
        for k in 0..40 {
            let y = 60.0 + k as f32 * 3000.0;
            n.questions.push(Question { frame: crate::draw::rect(60.0, y, 480.0, 560.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
            let mut item = Item::ink(vec![Point { x: 100.0, y: y + 60.0, r: 2.0 }, Point { x: 300.0, y: y + 70.0, r: 2.0 }], Nib::Ball, INK);
            item.question = Some(k);
            n.items_mut().push(item);
        }
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.push(n);
        let i = app.notes.len() - 1;
        app.open(i);
        // Draw the page without the reader's sweep, so only the frame can
        // group a box: the sweep reads every question, drawn or not.
        app.now = 1.0;
        app.draw_note();
        assert!(app.notes[i].rows_grouped(0), "the box on screen is grouped");
        let grouped = (0..40).filter(|&q| app.notes[i].rows_grouped(q)).count();
        assert_eq!(grouped, 1, "no other box is grouped, tab or not");
        let rows = app.notes[i].rows(0);
        assert_eq!((rows.ids.as_slice(), rows.groups.len()), (&[0][..], 1), "and its stroke is one row");
    }

    #[test]
    fn a_solved_verdict_rebuilds_the_page_copy() {
        let mut n = Note::blank(984, "solved copy", INK);
        n.questions.push(Question { frame: crate::draw::rect(60.0, 60.0, 480.0, 560.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        let mut item = Item::ink(vec![Point { x: 100.0, y: 100.0, r: 2.0 }, Point { x: 300.0, y: 110.0, r: 2.0 }], Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.push(n);
        let i = app.notes.len() - 1;
        app.open(i);
        let before = app.mini_ink(i, 0, 200.0).to_vec();
        assert!(!before.iter().any(|m| m.fill == OK || m.edge == OK), "nothing is solved yet");
        let note = &app.notes[i];
        let job = crate::read::Job { note: note.id, question: 0, top: 0.0, bottom: 0.0, left: 0.0, right: 0.0, fingerprint: 0, stamp: crate::read::stamp(note, 0) };
        assert!(app.apply_read(&job, vec![crate::check::LineState::Proven]));
        let after = app.mini_ink(i, 0, 200.0).to_vec();
        assert!(after.iter().any(|m| m.fill == OK || m.edge == OK), "the cached page copy repaints the solved corner");
    }

    #[test]
    fn a_tint_change_rebuilds_the_page_copy() {
        let mut n = Note::blank(985, "tint copy", INK);
        n.questions.push(Question { frame: crate::draw::rect(60.0, 60.0, 480.0, 560.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        let mut item = Item::ink(vec![Point { x: 100.0, y: 100.0, r: 2.0 }, Point { x: 300.0, y: 110.0, r: 2.0 }], Nib::Ball, INK);
        item.question = Some(0);
        n.items_mut().push(item);
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.push(n);
        let i = app.notes.len() - 1;
        let before = app.mini_ink(i, 0, 200.0).to_vec();
        app.notes[i].tint = 4;
        app.touch(i);
        let after = app.mini_ink(i, 0, 200.0).to_vec();
        assert!(
            before.iter().zip(&after).any(|(a, b)| a.fill != b.fill || a.edge != b.edge),
            "a tint change recolours the page copy"
        );
    }

    #[test]
    fn ink_cache_stays_within_its_byte_budget() {
        let mut n = Note::blank(979, "ink budget", INK);
        // Long zigzag strokes: each tessellates to hundreds of shapes, so
        // a few thousand of them pass the byte budget while staying well
        // under the entry cap.
        for k in 0..5000usize {
            let y = 60.0 + (k % 60) as f32 * 10.0;
            let x = 40.0 + (k / 60) as f32 * 12.0;
            let points: Vec<Point> = (0..20)
                .map(|j| Point { x: x + j as f32 * 25.0, y: y + if j % 2 == 0 { 0.0 } else { 30.0 }, r: 2.0 })
                .collect();
            n.items_mut().push(Item::ink(points, Nib::Ball, INK));
        }
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.push(n);
        let i = app.notes.len() - 1;
        app.open(i);
        app.frame(1.0);
        assert!(!app.scene.ink.shapes.is_empty(), "ink was stamped");
        assert!(!app.ink_cache.is_empty(), "strokes were cached");
        assert!(app.ink_cache.len() <= INK_LIMIT.entries, "entries {}", app.ink_cache.len());
        assert!(app.ink_cache_bytes <= INK_LIMIT.bytes, "cache holds {} bytes", app.ink_cache_bytes);
        let counted: usize = app.ink_cache.values().map(|c| c.bytes).sum();
        assert_eq!(counted, app.ink_cache_bytes, "the byte counter matches the entries");
    }

    #[test]
    fn ink_cache_counter_matches_entries_after_edits_and_eviction() {
        let mut n = Note::blank(985, "ink counter", INK);
        for k in 0..40usize {
            let y = 80.0 + (k % 8) as f32 * 18.0;
            let x = 60.0 + (k / 8) as f32 * 16.0;
            let points: Vec<Point> = (0..24).map(|j| Point { x: x + j as f32 * 9.0, y: y + if j % 2 == 0 { 0.0 } else { 12.0 }, r: 2.0 }).collect();
            n.items_mut().push(Item::ink(points, Nib::Ball, INK));
        }
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.push(n);
        let i = app.notes.len() - 1;
        app.open(i);
        let mut t = 1.0;
        let check = |app: &App| {
            let counted: usize = app.ink_cache.values().map(|c| c.bytes).sum();
            assert_eq!(counted, app.ink_cache_bytes, "the byte counter matches the live entries");
            assert!(app.ink_cache_bytes <= INK_LIMIT.bytes, "cache holds {} bytes", app.ink_cache_bytes);
        };
        let edit_first = |app: &mut App, t: &mut f64| {
            if let Body::Ink { points, .. } = &mut app.notes[i].items_mut()[0].body {
                points.push(Point { x: 400.0, y: 120.0, r: 2.0 });
            }
            app.ink_changed();
            *t += 1.0;
            app.frame(*t);
        };
        app.frame(t);
        check(&app);
        for _ in 0..6 {
            edit_first(&mut app, &mut t);
            check(&app);
        }
        // Fill past the budget so inserts evict, then edit again so a
        // replacement happens with a full cache.
        for k in 0..3000usize {
            let y = 60.0 + (k % 60) as f32 * 10.0;
            let x = 40.0 + (k / 60) as f32 * 12.0;
            let points: Vec<Point> = (0..20).map(|j| Point { x: x + j as f32 * 25.0, y: y + if j % 2 == 0 { 0.0 } else { 30.0 }, r: 2.0 }).collect();
            app.notes[i].items_mut().push(Item::ink(points, Nib::Ball, INK));
        }
        app.ink_changed();
        t += 1.0;
        app.frame(t);
        check(&app);
        edit_first(&mut app, &mut t);
        check(&app);
    }

    #[test]
    fn page_copies_stay_within_their_entry_and_byte_budgets() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.clear();
        // 5003 tiny copies fit the byte budget but not the entry budget.
        for k in 0..5003u64 {
            let mut n = Note::blank(20_000 + k, "small copy", INK);
            n.items_mut().push(Item::ink(vec![Point { x: 100.0, y: 100.0, r: 2.0 }, Point { x: 300.0, y: 110.0, r: 2.0 }], Nib::Ball, INK));
            app.notes.push(n);
        }
        for k in 0..5000 {
            app.mini_ink(k, 0, 200.0);
        }
        assert_eq!(app.minis.len(), MINI_LIMIT.entries, "the entry cap evicts");
        assert!(app.minis_bytes <= MINI_LIMIT.bytes, "cache holds {} bytes", app.minis_bytes);
        assert_eq!(app.minis.values().map(|m| m.bytes()).sum::<usize>(), app.minis_bytes, "the byte counter matches the entries");
        // Eviction is least-recently-used: touching the oldest kept copy
        // keeps it through the next three insertions.
        let oldest_kept = 20_000 + (5000 - MINI_LIMIT.entries as u64);
        assert!(app.minis.contains_key(&(oldest_kept, 0)));
        app.mini_ink(5000 - MINI_LIMIT.entries, 0, 200.0);
        for k in 5000..5003 {
            app.mini_ink(k, 0, 200.0);
        }
        assert!(app.minis.contains_key(&(oldest_kept, 0)), "a cache hit refreshes recency");
        assert!(!app.minis.contains_key(&(oldest_kept + 1, 0)), "the next oldest copy is evicted");
        app.mini_ink(0, 0, 300.0);
        assert_eq!(app.minis.len(), MINI_LIMIT.entries, "a width change replaces one entry");
        assert_eq!(app.minis.values().map(|m| m.bytes()).sum::<usize>(), app.minis_bytes, "the replacement keeps the counter exact");

        // Two pages each fit the byte budget, but together pass it.
        app.minis.clear();
        app.minis_bytes = 0;
        let mut n = Note::blank(99_999, "large copies", INK);
        n.pages = vec![Page::default(); 2];
        for p in 0..2 {
            let points = (0..200_000).map(|j| Point { x: 40.0 + j as f32 * 10.0, y: p as f32 * PAGE_H + 100.0 + (j % 5) as f32, r: 2.0 }).collect();
            n.items_mut().push(Item::ink(points, Nib::Ball, INK));
        }
        app.notes.push(n);
        let i = app.notes.len() - 1;
        for page in 0..2 {
            app.mini_ink(i, page, 200.0);
        }
        assert_eq!(app.minis.len(), 1, "the byte cap evicts the old copy");
        assert!(app.minis.contains_key(&(app.notes[i].id, 1)), "the newest copy stays");
        assert!(app.minis_bytes <= MINI_LIMIT.bytes, "cache holds {} bytes", app.minis_bytes);
        assert_eq!(app.minis.values().map(|m| m.bytes()).sum::<usize>(), app.minis_bytes, "the byte counter matches the entries");

        // A copy bigger than the whole byte budget is drawn for this frame,
        // not cached, and must not be indexed as if it were.
        let (entries, bytes) = (app.minis.len(), app.minis_bytes);
        let points = (0..400_000).map(|j| Point { x: 40.0 + j as f32 * 10.0, y: 100.0 + (j % 5) as f32, r: 2.0 }).collect();
        let mut big = Note::blank(88_888, "oversized copy", INK);
        big.items_mut().push(Item::ink(points, Nib::Ball, INK));
        app.notes.push(big);
        let j = app.notes.len() - 1;
        let ink = app.mini_ink(j, 0, 200.0);
        assert!(!ink.is_empty(), "the oversized copy is still drawn");
        assert_eq!((app.minis.len(), app.minis_bytes), (entries, bytes), "and is not cached");

        app.resize(1000.0, 700.0, 2.0);
        assert!(app.minis.is_empty(), "a resize clears the page copies");
        assert_eq!(app.minis_bytes, 0, "and their byte count");
        assert!(app.mini_order.is_empty(), "and their recency order");
    }

    #[test]
    fn an_oversized_page_copy_rebuild_drops_the_stale_copy() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.clear();
        let mut n = Note::blank(77_777, "growing copy", INK);
        let small = vec![Point { x: 100.0, y: 100.0, r: 2.0 }, Point { x: 300.0, y: 110.0, r: 2.0 }];
        n.items_mut().push(Item::ink(small, Nib::Ball, INK));
        app.notes.push(n);
        app.mini_ink(0, 0, 200.0);
        assert!(app.minis.contains_key(&(77_777, 0)), "the small copy is cached");
        let huge: Vec<Point> = (0..400_000).map(|j| Point { x: 40.0 + j as f32 * 10.0, y: 100.0 + (j % 5) as f32, r: 2.0 }).collect();
        app.notes[0].items_mut().push(Item::ink(huge, Nib::Ball, INK));
        app.touch(0);
        let ink = app.mini_ink(0, 0, 200.0);
        assert!(!ink.is_empty(), "the oversized copy is still drawn");
        assert!(!app.minis.contains_key(&(77_777, 0)), "the stale copy is dropped");
        assert_eq!(app.minis.values().map(|m| m.bytes()).sum::<usize>(), app.minis_bytes, "the byte counter stays exact");
        assert_eq!(app.minis_bytes, 0);
    }

    fn wrong_line_app(lines: &[&str], auto: bool) -> App {
        let mut n = Note::blank(980, "tint cache", INK);
        n.questions.push(Question {
            frame: crate::draw::rect(20.0, 20.0, 900.0, 700.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto,
        });
        for (row, text) in lines.iter().enumerate() {
            let y = 120.0 + row as f32 * 100.0;
            for (_, strokes) in crate::hand::write(text, 40.0, y, 48.0, 11 + row as u32) {
                for points in strokes.iter().filter(|p| !p.is_empty()) {
                    let mut item = Item::ink(points.clone(), Nib::Ball, INK);
                    item.question = Some(0);
                    n.items_mut().push(item);
                }
            }
        }
        n.line_texts.insert(0, lines.iter().map(|s| s.to_string()).collect());
        let states = crate::check::check(lines).lines;
        assert!(n.set_line_states(0, states));
        let sig = crate::read::signature(&n, 0);
        n.line_sigs.insert(0, sig);
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.push(n);
        let i = app.notes.len() - 1;
        app.open(i);
        app
    }

    #[test]
    fn a_settled_wrong_tint_rect_is_matched_once_despite_redraws_and_other_ink() {
        for auto in [false, true] {
            let mut app = wrong_line_app(&["2x+6=14", "2x=9"], auto);
            let i = app.notes.len() - 1;
            app.frame(0.0);
            assert_eq!(app.wrong_rect_matches.get(), 1, "one tint match on the first frame (auto {auto})");
            for k in 1..=5 {
                app.frame(k as f64 * 0.05);
            }
            assert_eq!(app.wrong_rect_matches.get(), 1, "redraws reuse the tint rect (auto {auto})");
            // An ink edit elsewhere moves the note revision but not this
            // line's fingerprint or the verdicts: the rect stays cached.
            app.notes[i].items_ink_mut();
            app.frame(0.4);
            assert_eq!(app.wrong_rect_matches.get(), 1, "an unrelated ink edit keeps the tint rect (auto {auto})");
            // A new verdict generation rebuilds it.
            let states = app.notes[i].line_states()[&0].clone();
            assert!(app.notes[i].set_line_states(0, states));
            app.frame(0.45);
            assert_eq!(app.wrong_rect_matches.get(), 2, "a verdict change rebuilds the tint rect (auto {auto})");
        }
    }

    fn tint_shapes(app: &App) -> usize {
        app.scene.over.shapes.iter().filter(|s| s.fill[3] > 0 && s.fill[3] < 255).count()
    }

    #[test]
    fn an_unrelated_ink_edit_keeps_the_tint_and_feedback_cached() {
        for auto in [false, true] {
            let mut app = wrong_line_app(&["2x+6=14", "2x=9"], auto);
            let i = app.notes.len() - 1;
            app.frame(0.0);
            let fp = app.notes[i].lines(0)[1].fingerprint;
            let rect = app.cached_wrong_rect(i, 0, 1, fp);
            assert!(rect.is_some(), "the wrong 9 has a tint rect (auto {auto})");
            assert_eq!(app.wrong_rect_matches.get(), 1);
            let before = app.cached_feedback(i, 0, 1).clone();
            assert!(before.wrong_span.is_some(), "the wrong line has a span (auto {auto})");
            let states = app.notes[i].states_rev();
            // A marker stroke through the real ink-edit path: not writing
            // ink, so the checked line and its verdict are unchanged.
            let stroke = Item::ink(
                vec![Point { x: 60.0, y: 420.0, r: 3.0 }, Point { x: 160.0, y: 430.0, r: 3.0 }],
                Nib::Marker,
                INK,
            );
            app.notes[i].items_mut().push(stroke);
            app.ink_changed();
            assert_eq!(
                app.notes[i].states_rev(),
                states,
                "a marker stroke leaves the verdict generation alone (auto {auto})"
            );
            let after = app.cached_feedback(i, 0, 1).clone();
            assert_eq!(after.message, before.message, "feedback survives the ink revision (auto {auto})");
            assert_eq!(after.wrong_span, before.wrong_span);
            app.frame(0.05);
            assert_eq!(app.wrong_rect_matches.get(), 1, "the redraw reuses the tint rect (auto {auto})");
            assert_eq!(app.cached_wrong_rect(i, 0, 1, fp), rect);
            // A real verdict change does rebuild the cached feedback.
            assert!(app.notes[i].set_line_states(0, vec![crate::check::LineState::Premise, crate::check::LineState::Proven]));
            let proved = app.cached_feedback(i, 0, 1).clone();
            assert_ne!(proved.message, before.message, "a new verdict rebuilds feedback (auto {auto})");
            assert!(proved.wrong_span.is_none());
        }
    }

    #[test]
    fn editing_the_wrong_line_rebuilds_or_clears_its_tint() {
        for auto in [false, true] {
            let mut app = wrong_line_app(&["2x+6=14", "2x=9"], auto);
            let i = app.notes.len() - 1;
            app.frame(0.0);
            let fp = app.notes[i].lines(0)[1].fingerprint;
            let old = app.cached_wrong_rect(i, 0, 1, fp).expect("tint rect");
            assert_eq!(app.wrong_rect_matches.get(), 1);
            assert_eq!(tint_shapes(&app), 2, "wash and underline before the edit (auto {auto})");
            // Move the question's ink: its signature changes, so the
            // verdict drops and the old tint must not stay on screen.
            for item in app.notes[i].items_mut().iter_mut().filter(|it| it.question == Some(0)) {
                item.shift(40.0, 0.0);
            }
            app.ink_changed();
            assert!(
                app.notes[i].line_states().get(&0).is_none(),
                "moving the ink drops the stale verdict (auto {auto})"
            );
            app.frame(0.05);
            assert_eq!(tint_shapes(&app), 0, "no stale tint shows after the line moves (auto {auto})");
            // The reader checks the moved line again with the same text.
            app.notes[i].line_texts.insert(0, vec!["2x+6=14".into(), "2x=9".into()]);
            let states = crate::check::check(&["2x+6=14", "2x=9"]).lines;
            assert!(app.notes[i].set_line_states(0, states));
            let sig = crate::read::signature(&app.notes[i], 0);
            app.notes[i].line_sigs.insert(0, sig);
            app.frame(0.1);
            let fp = app.notes[i].lines(0)[1].fingerprint;
            let new = app.cached_wrong_rect(i, 0, 1, fp).expect("tint rect");
            assert_eq!(app.wrong_rect_matches.get(), 2, "the moved line is matched again (auto {auto})");
            assert!(
                (new.x - old.x - 40.0).abs() < 1.0,
                "the tint follows the moved ink: {old:?} -> {new:?} (auto {auto})"
            );
            assert_eq!(tint_shapes(&app), 2, "wash and underline after the recheck (auto {auto})");
        }
    }
}

