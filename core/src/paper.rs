//! Draws a note's pages: paper, pictures, words, question frames and ink.
use crate::app::{state_live_mark, App, CachedInk, ExplainUi, Field, Hit, InkCaret, LineTint, LiveMark, Screen, TintKind, Tool, HINT, RUB_SIZES, SIZES};
use crate::draw::{rect, Camera, Face, Layer, Pattern, Rect, Shape as Mark, Text};
use crate::graph::Drawn;
use crate::check::LineState;
use crate::icons::{icon, CHECK, CLOSE, DIAMOND, LOCK};
use crate::model::{page_at, page_rect, Body, Item, Look, Nib, Note, Point, State, Template, PAGE_GAP, PAGE_H, PAGE_W};
use crate::shapes;
use crate::theme::*;
use crate::tools::{Gap, Live};
use crate::unfold::Work;
use crate::words;

/// How thick a mark is, for each size it comes in.
pub(crate) fn bar_width(size: u8) -> f32 {
    [3.0, 5.0, 9.0][size as usize % 3]
}

/// One typeset line placed on its ink: the layout, matched size, origin,
/// baseline before any hint gap, ink colour and the strokes it replaces.
struct DoneLine {
    lay: std::rc::Rc<crate::mathtext::Layout>,
    q: usize,
    line: usize,
    em: f32,
    x: f32,
    baseline: f32,
    color: Rgba,
    pieces: Vec<usize>,
    marks: Vec<crate::mathtext::Mark>,
    caret: Option<(f32, f32, f32, Rgba)>,
}

/// Size and baseline for a layout sitting in a line's ink bounds: the em is
/// matched to the handwriting's height and the layout centred on it.
fn typeset_place(b: Rect, lay: &crate::mathtext::Layout) -> (f32, f32, f32) {
    let total = lay.ascent + lay.descent;
    let em = if total > 0.0 { (b.h / total).clamp(10.0, 110.0) } else { 24.0 };
    let baseline = b.y + b.h / 2.0 + (lay.ascent - lay.descent) / 2.0 * em;
    (em, b.x, baseline)
}

/// Where, in em from the layout's left edge, character `ci` begins:
/// before the glyph that starts there, after the last glyph before it,
/// or between the two when both are known.
fn typeset_caret(lay: &crate::mathtext::Layout, ci: usize) -> Option<f32> {
    let mut prev: Option<(f32, f32)> = None;
    let mut next: Option<f32> = None;
    for g in &lay.glyphs {
        let Some(src) = g.src else { continue };
        if src < ci {
            prev = Some((g.x, g.scale));
        } else if src >= ci {
            next = Some(g.x);
            break;
        }
    }
    match (prev, next) {
        (Some((px, ps)), Some(nx)) => Some(((px + ps * 0.5) + nx) / 2.0),
        (Some((px, ps)), None) => Some(px + ps * 0.5),
        (None, Some(nx)) => Some(nx),
        (None, None) => None,
    }
}

const NOTCH: f32 = 13.0;
pub(crate) const RULE: f32 = 36.0;

/// The most steps-left dots beside a question's number.
const MOST_DOTS: usize = 12;

/// The smallest and largest sizes a typeset answer is set at: readable,
/// but never shouting over the writer's own line.
const ANSWER_MIN_EM: f32 = 18.0;
const ANSWER_MAX_EM: f32 = 52.0;
/// A line that has to break is set no larger than this, to break less.
const ANSWER_WRAP_EM: f32 = 26.0;
/// The air between two wrapped rows of a typeset answer.
const ANSWER_ROW_GAP: f32 = 10.0;

/// How much of something `deep` units into a card `tall` units high shows
/// when `k` of the card is out: cards come out from under their line.
fn comes_out(k: f32, tall: f32, deep: f32) -> f32 {
    ((k * (tall + 30.0) - deep) / 30.0).clamp(0.0, 1.0)
}

/// The size at which a corrected line is set: four fifths of the size that
/// matches the writer's own line, `wrote`, at its height of `line_h`. Sized
/// by what was written, so a plain answer under a tall fraction stays small.
pub(crate) fn answer_em(wrote: &str, fonts: &Text, line_h: f32) -> f32 {
    let total = crate::mathtext::layout(wrote, fonts).map_or(0.75, |l| (l.ascent + l.descent).max(0.4));
    (0.8 * line_h / total).clamp(ANSWER_MIN_EM, ANSWER_MAX_EM)
}

/// One row of a typeset answer, and how far it starts from the left edge.
/// Its glyphs keep their place in the whole line's text.
pub(crate) struct AnswerRow {
    pub(crate) lay: crate::mathtext::Layout,
    pub(crate) x_off: f32,
}

/// A typeset answer laid out ready to draw: the maths rows, the quiet
/// words under them, and where those words start and end.
struct AnswerPrep {
    rows: Vec<AnswerRow>,
    em: f32,
    quiet: Vec<String>,
    baselines: Vec<f32>,
    first: f32,
    foot: f32,
}

/// The character offsets of a byte range.
pub(crate) fn chars_of(s: &str, bytes: &std::ops::Range<usize>) -> std::ops::Range<usize> {
    let count = |to: usize| s.char_indices().take_while(|(i, _)| *i < to).count();
    count(bytes.start)..count(bytes.end)
}

/// Where a long line may be broken, as em offsets in its layout, and
/// whether each is a relation. Only signs outside every bracket count, and
/// a sign starts its new row, the way long working is written.
fn breaks(text: &str, lay: &crate::mathtext::Layout) -> Vec<(f32, bool)> {
    let chars: Vec<char> = text.chars().collect();
    let (mut depth, mut out) = (0i32, Vec::new());
    for (i, &c) in chars.iter().enumerate() {
        match c {
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => depth -= 1,
            _ => {}
        }
        let relation = matches!(c, '=' | '<' | '>' | '≤' | '≥' | '≠' | '≈');
        // A sign of its own, as in `x^-2` or `= -3`, stays with its number.
        let after = chars[..i].iter().rev().find(|c| !c.is_whitespace());
        let joins = matches!(c, '+' | '-' | '−') && after.is_some_and(|c| c.is_alphanumeric() || matches!(c, ')' | ']' | '}' | '!' | '%' | '°' | '\'' | '′'));
        if depth != 0 || !(relation || joins) {
            continue;
        }
        if let Some(g) = lay.glyphs.iter().find(|g| g.src == Some(i) && g.y == 0.0 && g.scale == 1.0 && g.x > 0.0) {
            out.push((g.x, relation));
        }
    }
    out
}

/// The part of a layout between two em offsets, moved to start at zero.
fn slice(lay: &crate::mathtext::Layout, fonts: &Text, from: f32, to: f32) -> crate::mathtext::Layout {
    // A glyph or bar starting on the cut belongs to the row it starts.
    let here = |x: f32| x >= from - 1e-4 && x < to - 1e-4;
    let mut out = crate::mathtext::Layout {
        glyphs: lay.glyphs.iter().filter(|g| here(g.x)).cloned().collect(),
        rules: lay.rules.iter().filter(|r| here(r.x1)).cloned().collect(),
        width: to - from,
        ..Default::default()
    };
    for g in &mut out.glyphs {
        g.x -= from;
        if let Some((_, up, down)) = fonts.glyph_em(g.face, g.ch) {
            out.ascent = out.ascent.max(up * g.scale - g.y);
            out.descent = out.descent.max(down * g.scale + g.y);
        }
    }
    for r in &mut out.rules {
        r.x1 -= from;
        r.x2 -= from;
        out.ascent = out.ascent.max(r.thick / 2.0 - r.y1.min(r.y2));
    }
    out
}

/// Fits a corrected line into `avail` points: at the size `want`, scaled
/// down to the readable minimum, then over several rows, each starting at a
/// sign. Gives the rows and their size, or None when the line cannot be
/// typeset at all.
pub(crate) fn answer_layouts(text: &str, fonts: &Text, want: f32, avail: f32) -> Option<(Vec<AnswerRow>, f32)> {
    let lay = crate::mathtext::layout(text, fonts)?;
    let fitted = want.min(avail / lay.width);
    let breaks = breaks(text, &lay);
    if fitted >= ANSWER_MIN_EM.min(want) || breaks.is_empty() {
        return Some((vec![AnswerRow { lay, x_off: 0.0 }], fitted));
    }
    let em = want.min(ANSWER_WRAP_EM);
    let (mut rows, mut from) = (Vec::new(), 0.0);
    while from < lay.width {
        let x_off = if from > 0.0 { em } else { 0.0 };
        let room = (avail - x_off) / em;
        let ahead = || breaks.iter().filter(|(x, _)| *x > from + 1e-4);
        let to = if lay.width - from <= room {
            lay.width
        } else {
            // The last relation that fits, else the last sign that fits,
            // else the first one past the room.
            let fits = |relation: bool| ahead().filter(|(x, r)| x - from <= room && (*r || !relation)).map(|(x, _)| *x).next_back();
            fits(true).or_else(|| fits(false)).or_else(|| ahead().next().map(|(x, _)| *x)).unwrap_or(lay.width)
        };
        rows.push(AnswerRow { lay: slice(&lay, fonts, from, to), x_off });
        from = to;
    }
    // A stretch with nowhere to break still stays on the page.
    let k = rows.iter().map(|r| avail / (r.x_off + r.lay.width * em)).fold(1.0f32, f32::min);
    for r in &mut rows {
        r.x_off *= k;
    }
    Some((rows, em * k))
}

/// The baselines of answer rows stacked from `top`, and the bottom of the
/// last one.
pub(crate) fn answer_baselines(rows: &[AnswerRow], em: f32, top: f32) -> (Vec<f32>, f32) {
    let mut y = top - ANSWER_ROW_GAP;
    let baselines = rows
        .iter()
        .map(|row| {
            let at = y + ANSWER_ROW_GAP + row.lay.ascent * em;
            y = at + row.lay.descent * em;
            at
        })
        .collect();
    (baselines, y)
}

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
fn cache_put<K: Eq + std::hash::Hash + Copy, V>(
    cache: &mut std::collections::HashMap<K, V>,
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
    }
    if bytes > limit.bytes {
        return;
    }
    while !cache.is_empty() && (cache.len() >= limit.entries || *held + bytes > limit.bytes) {
        let victim = *cache.keys().next().expect("checked non-empty");
        *held -= size(&cache.remove(&victim).expect("victim was there"));
    }
    *held += bytes;
    cache.insert(key, value);
}

/// A smooth ribbon through the pen's points.
pub(crate) fn ribbon(l: &mut Layer, pts: &[Point], nib: Nib, dy: f32, c: Rgba) {
    let Some(first) = pts.first() else { return };
    let mut last = (first.x, first.y + dy, first.r);
    let mut put = |a: (f32, f32, f32), b: (f32, f32, f32)| {
        if nib == Nib::Pencil {
            l.grain([a.0, a.1], [b.0, b.1], a.2, b.2, c);
        } else {
            l.capsule([a.0, a.1], [b.0, b.1], a.2, b.2, c);
        }
    };
    if pts.len() == 1 {
        return put(last, (last.0 + 0.01, last.1, last.2));
    }
    for i in 1..pts.len() {
        let (a, b) = (pts[i - 1], pts[i]);
        // Curve from midpoint to midpoint, bending at each sample.
        let end = match pts.get(i + 1) {
            Some(n) => ((b.x + n.x) / 2.0, (b.y + n.y) / 2.0 + dy, (b.r + n.r) / 2.0),
            None => (b.x, b.y + dy, b.r),
        };
        let from = last;
        let n = (((a.x - b.x).hypot(a.y - b.y) / 2.2).ceil() as usize).clamp(1, 12);
        for k in 1..=n {
            let t = k as f32 / n as f32;
            let q = |s: f32, m: f32, e: f32| (1.0 - t) * (1.0 - t) * s + 2.0 * t * (1.0 - t) * m + t * t * e;
            let to = (q(from.0, b.x, end.0), q(from.1, b.y + dy, end.1), q(from.2, b.r, end.2));
            put(last, to);
            last = to;
        }
    }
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
fn set(l: &mut Layer, t: &mut Text, b: Rect, runs: &[words::Run], size: f32, look: &Look, c: Rgba, paper: Rgba, muted: &[usize], editing: bool, (right, wrong, domain): (Rgba, Rgba, Rgba)) -> (f32, f32) {
    let face = words::face(look);
    let mut end = (b.x, b.y);
    let mut ticked = false;
    for r in runs {
        let (from, w) = r.span(editing);
        let (x, y) = (b.x + from, b.y + r.y + r.base - size);
        if look.fill && w > 0.0 {
            let f = if dark(paper) { mix(MARKERS[0], paper, 0.7) } else { MARKERS[0] };
            l.round(rect(x - 4.0, b.y + r.y + size * 0.1, w + 8.0, r.h - size * 0.15), 4.0, 0.0, f, f);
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
        let wide = match r.set.as_ref().filter(|_| !editing) {
            Some(set) => {
                crate::mathtext::draw(l, t, &set.lay, set.em, x, y + size, c);
                x + w
            }
            None => l.text(t, face, size, x, y + size, c, &r.text),
        };
        let thin = (size * 0.06).max(1.0);
        if look.under && w > 0.0 {
            l.fill(rect(x, y + size * 1.1, w, thin), c);
        }
        if (look.strike || ticked) && w > 0.0 {
            l.fill(rect(x, y + size * 0.66, w, thin), c);
        }
        if let Some(s) = &r.sum {
            l.text(t, Face::SemiBold, size, x + w + size * 0.3, y + size, right, s);
        }
        if let Some(state) = r.state.as_ref().filter(|_| !muted.contains(&r.para)) {
            let (cx, cy) = (x + w + size * 0.55, y + size * 0.55);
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
                | LineState::LongDivision => icon(l, CHECK, cx, cy, size * 0.04, right),
                LineState::Wrong { .. } | LineState::Carried { .. } => icon(l, CLOSE, cx, cy, size * 0.035, wrong),
                LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => icon(l, DIAMOND, cx, cy, size * 0.035, domain),
                // Nothing has been claimed yet, and a dash there reads as a minus.
                LineState::Unsupported(_) if r.text.trim_end().ends_with('=') => {}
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

/// The space each wrapped row gives the bytes `span` of paragraph `para`.
/// An empty span is a place something is missing, and gets a small mark.
#[allow(clippy::too_many_arguments)]
fn slip_rects(t: &Text, text: &str, runs: &[words::Run], para: usize, span: std::ops::Range<usize>, b: Rect, size: f32, look: &Look, editing: bool) -> Vec<Rect> {
    let face = words::face(look);
    let raw = text.split('\n').nth(para).unwrap_or("");
    let lead = raw.len() - raw.trim_start().len();
    let (lo, hi) = (lead + span.start, lead + span.end);
    let (mut out, mut from) = (Vec::new(), 0);
    for r in runs.iter().filter(|r| r.para == para) {
        // Rows are the paragraph's own words in order, so each is found
        // after the one before it.
        let Some(at) = raw.get(from..).and_then(|rest| rest.find(r.text.trim_end())).map(|k| from + k) else { break };
        let end = at + r.text.trim_end().len();
        from = end;
        let (a, z) = (lo.clamp(at, end), hi.clamp(at, end));
        if a == z && !(lo == hi && (at..=end).contains(&lo) && out.is_empty()) {
            continue;
        }
        let (Some(before), Some(part)) = (raw.get(at..a), raw.get(a..z)) else { continue };
        if let Some(set) = r.set.as_ref().filter(|_| !editing) {
            // Set as maths, the part is wherever its signs ended up.
            let (lo, hi) = (before.chars().count(), before.chars().count() + part.chars().count().max(1));
            let ends = |g: &crate::mathtext::Glyph| (g.x, g.x + t.glyph_em(g.face, g.ch).map_or(0.4, |m| m.0) * g.scale);
            let part = set.lay.glyphs.iter().filter(|g| g.src.is_some_and(|s| (lo..hi).contains(&s))).map(ends);
            if let Some((from, to)) = part.reduce(|a, b| (a.0.min(b.0), a.1.max(b.1))) {
                out.push(rect(b.x + set.x + from * set.em, b.y + r.y, (to - from) * set.em, r.h));
                continue;
            }
        }
        let x = b.x + r.x + t.width(face, size, before);
        out.push(rect(x, b.y + r.y, t.width(face, size, part).max(size * 0.4), r.h));
    }
    out
}

impl App {
    pub(crate) fn draw_note(&mut self) {
        let Screen::Note(id) = self.screen else { return };
        let cam = self.camera;
        let scale = cam.zoom * self.scene.density;
        let dim = self.dark();
        let s = &mut self.scene;
        s.camera = cam;
        for l in [&mut s.under, &mut s.mid, &mut s.live, &mut s.live_marker, &mut s.over] {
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
            number += 1;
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
            let under = self.notes[id].paper_at(self.notes[id].questions[q].frame.y);
            self.draw_question(id, q, &gap, chrome, under, number);
        }
        self.draw_auto_marks(id);
        let word_hint_anchor = self.draw_placed(id, &gap);
        let (tinted_now, carets_now) = self.tinted_strokes(id);
        let full_ink = self.ink_stale
            || self.hint.is_some()
            || self.unfolded.is_some()
            || self.ink_tinted != tinted_now
            || self.ink_carets != carets_now
            || self.focus_fade.moving(self.now)
            || self.ink_view.is_none_or(|(n, _)| n != self.notes[id].id);
        if full_ink {
            self.draw_ink(id, &gap);
        } else if let Some((_, built)) = self.ink_view {
            // The built layers hold exactly the strokes of the one view
            // they were built for, so only an unchanged view can reuse
            // them. Any camera move rebuilds the now-visible strokes in
            // item order from the tessellation cache, whatever path the
            // camera took here; morphing strokes tessellate live, so
            // they rebuild even when the view stood still.
            let morphing = (0..self.notes[id].items().len()).any(|i| self.aid.morphing(i, self.now).is_some());
            if morphing || built != wide {
                self.draw_ink(id, &gap);
            }
        }
        self.draw_live(id);
        if self.hint.is_some() {
            self.draw_hint(id, &gap);
        }
        if let Some(anchor) = word_hint_anchor {
            self.draw_word_hint(anchor);
        }
        self.draw_unfolded();
        self.draw_live_tip();
        self.draw_reading_panel();
        self.draw_premise_pick();
        self.draw_aid(id, chrome);
        self.draw_chrome(id, chrome);
    }

    fn fade(&self, q: Option<usize>) -> f32 {
        if q.is_some() && q == self.faded { 0.0 } else { self.focus_fade.now(self.now) * 0.86 }
    }

    /// Pictures and text boxes.
    fn draw_placed(&mut self, id: usize, gap: &Gap) -> Option<Rect> {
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
            let paper = self.notes[id].paper_at(i.bounds.y);
            match &i.body {
                Body::Picture(p) => self.scene.pictures.push((*p, b, [0.0, 0.0, 1.0, 1.0])),
                Body::Words { text, size, color, look, ticks } => {
                    let c = mix(seen(*color, paper), paper, self.fade(i.question));
                    let muted: Vec<usize> = (0..text.split('\n').count()).filter(|p| self.ignored(k, *p)).collect();
                    let sums = self.shelf.prefs.sums;
                    let runs = words::runs(&self.scene.text, text, *size, look, *ticks, b.w, sums);
                    let extent = b.union(&rect(b.x, b.y, b.w, words::foot(&runs)));
                    if !extent.overlaps(&view) {
                        continue;
                    }
                    if self.word_hint.as_ref().is_some_and(|h| h.item == k) {
                        // Keep the evidence below the entire layout so a
                        // card for an early claim cannot cover later work.
                        let bottom = b.y + words::foot(&runs);
                        hint_anchor = Some(rect(b.x, bottom, b.w, 0.0));
                    }
                    let verdicts = (self.mark_on(State::Right, paper), self.mark_on(State::Wrong, paper), self.mark_on(State::DomainOnly, paper));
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
                    set(l, &mut self.scene.text, b, &runs, *size, look, c, paper, &muted, editing == Some(k), verdicts);
                    // While its hint is open, the part that slipped is laid
                    // over with the help colour: not a verdict, not a guess.
                    let card = self.word_hint.as_ref().filter(|h| h.item == k).and_then(|h| Some((h.para, h.located.as_ref()?, self.hint_open.now(self.now))));
                    let steps = self.unfolded.as_ref().filter(|u| u.work == Work::Typed(k)).and_then(|u| Some((u.line, u.located.as_ref()?, u.open.now(self.now).min(1.0))));
                    if let Some((para, loc, kk)) = card.or(steps) {
                        let help = stand_out(PLUM, &[paper], READABLE);
                        for r in slip_rects(&self.scene.text, text, &runs, para, loc.start..loc.end, b, *size, look, editing == Some(k)) {
                            l.round(rect(r.x - 2.0, r.y + size * 0.08, r.w + 4.0, r.h - size * 0.2), 4.0, 0.0, alpha(help, 0.16 * kk), alpha(help, 0.16 * kk));
                            l.fill(rect(r.x, r.bottom() - size * 0.07, r.w, 2.0), alpha(help, kk));
                        }
                    }
                    if let Some((x, y)) = spot {
                        l.fill(rect(x + 1.0, y, 2.0, *size * 1.05), COBALT);
                    }
                    let mut rows: Vec<Option<Rect>> = vec![None; text.split('\n').count()];
                    for r in runs.iter() {
                        let (from, w) = r.span(editing == Some(k));
                        let flagged = matches!(r.para_state, Some(LineState::Wrong { .. } | LineState::Carried { .. } | LineState::TrigDomainOnly { .. }));
                        if flagged && !muted.contains(&r.para) {
                            let row = rect(b.x + from - size * 0.2, b.y + r.y, w.max(size * 0.8) + size * 0.4, r.h);
                            rows[r.para] = Some(rows[r.para].map_or(row, |old| old.union(&row)));
                        }
                        let marked = matches!(r.state, Some(LineState::Wrong { .. } | LineState::Carried { .. } | LineState::TrigDomainOnly { .. }));
                        if marked && !muted.contains(&r.para) {
                            let cx = b.x + from + w + size * 0.55;
                            let cy = b.y + r.y + r.base - size * 0.45;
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
                    let l = &mut self.scene.mid;
                    g.draw(l, &mut self.scene.text, b, paper);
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

    /// The card under a wrong typed paragraph. Level one is the
    /// located hint (or the answer, when the writer asked for
    /// answers); deeper levels are the typeset corrected line with
    /// the evidence under it, then the online consent card — nothing
    /// sent without tapping Send.
    fn draw_word_hint(&mut self, anchor: Rect) {
        let Some(h) = self.word_hint.clone() else { return };
        let k = self.hint_open.now(self.now);
        if k <= 0.0 {
            return;
        }
        let y = anchor.y + 6.0;
        let inks @ [paper, plum, _, soft, rule] = self.help_inks(anchor.y);
        let w = anchor.w.clamp(180.0, 520.0);
        let x = anchor.x.clamp(20.0, PAGE_W - w - 20.0);
        // Set like the typed line it corrects.
        let em = match self.note().and_then(|n| n.items().get(h.item)).map(|it| &it.body) {
            Some(Body::Words { size, .. }) => size.clamp(ANSWER_MIN_EM, ANSWER_MAX_EM),
            _ => 28.0,
        };
        let eligible = self.word_explain_eligible(h.item, h.para);
        let at_answer = h.shown().is_some() && self.shows_answer(h.level, h.explain.is_some());
        let prep = if at_answer {
            let corr = h.shown().unwrap();
            let quiet = crate::app::quiet_words(h.witness.as_deref().unwrap_or(&h.message), &corr.line, h.answer.as_deref());
            self.answer_prep(corr, &quiet, [x, y, w], em)
        } else {
            None
        };
        let words: Option<String> = if prep.is_some() {
            None
        } else if at_answer {
            // The corrected line will not typeset: say it in words.
            if self.shelf.prefs.answers {
                Some(self.word_words(&h).to_string())
            } else {
                let corr = h.shown().unwrap();
                let target = h.answer.as_deref().unwrap_or(&corr.line);
                Some(format!("{} Try {}.", h.witness.as_deref().unwrap_or(&h.message), target))
            }
        } else {
            Some(self.word_words(&h).to_string())
        };
        let near = self.near();
        let rows: Vec<String> = match &words {
            Some(text) => self.scene.text.wrap(Face::Regular, 21.0 * near, text, w),
            None => Vec::new(),
        };
        let foot = match &prep {
            Some(p) => p.foot,
            None => y + 19.0 + (21.0 + rows.len() as f32 * 27.0) * near,
        };
        // Whatever is written below must not show through the words.
        let tall = foot + 14.0 - y;
        let out = |at: f32| comes_out(k, tall, at - y - 4.0);
        self.help_paper(rect(x - 8.0, y + 4.0, w + 16.0, tall * k), alpha(paper, (4.0 * k).min(1.0)));
        self.scene.over.fill(rect(x, y + 4.0, w, 1.0), alpha(rule, k));
        if let Some(p) = &prep {
            let good = self.mark_on(State::Right, paper);
            self.draw_answer_rows(h.shown().unwrap(), p, x, &out, plum, good);
            let (t, l) = (&mut self.scene.text, &mut self.scene.over);
            for (i, row) in p.quiet.iter().enumerate() {
                let at = p.first + i as f32 * 23.0 * near;
                l.text(t, Face::Regular, 18.0 * near, x, at, alpha(soft, out(at)), row.trim_end());
            }
        } else {
            let (t, l) = (&mut self.scene.text, &mut self.scene.over);
            for (i, row) in rows.iter().enumerate() {
                let at = y + 19.0 + (21.0 + i as f32 * 27.0) * near;
                l.text(t, Face::Regular, 21.0 * near, x, at, alpha(plum, out(at)), row.trim_end());
            }
        }
        let k = out(foot);
        if let Some(explain) = &h.explain {
            self.draw_explain(explain, [x, foot, w], k, inks, [Hit::WordExplainSend, Hit::WordExplainCancel]);
            return;
        }
        // Nothing is marked on a line that is not wrong, so nothing to ignore.
        if h.plain.is_some() {
            return;
        }
        let mut baseline = foot;
        if eligible {
            self.scene.over.fill(rect(x - 8.0, foot + 13.0, w + 16.0, 41.0), alpha(paper, k));
            self.help_button(x, foot, "Explain online", k, inks, Hit::WordExplainOnline);
            baseline += 40.0;
        }
        let t = &mut self.scene.text;
        let l = &mut self.scene.over;
        let e = l.text(t, Face::Regular, 18.0, x, baseline, alpha(soft, k), "Ignore");
        l.fill(rect(x, baseline + 4.0, e - x, 1.0), alpha(soft, k));
        let r = self.camera.to_screen(rect(x - 8.0, baseline - 20.0, e - x + 16.0, 40.0));
        self.hit(r, Hit::Ignore);
    }

    /// Rebuilds the finished-ink layers for the current view: both layers
    /// are cleared and every stroke in view is stamped in item order,
    /// reusing the tessellation cache. The layers therefore hold exactly
    /// the visible strokes, whatever the camera did to get here.
    fn draw_ink(&mut self, id: usize, gap: &Gap) {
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
        let (tinted, carets) = self.tinted_strokes(id);
        // One colour for all of it, so a line half under highlighter doesn't
        // come out in two.
        let pointed_box = tinted.keys().map(|&i| self.notes[id].items()[i].bounds).reduce(|a, b| a.union(&b)).unwrap_or_default();
        let done = self.typeset_lines(id, heard);
        let skip: std::collections::HashSet<usize> = done.iter().flat_map(|d| d.pieces.iter().copied()).collect();
        let note_id = self.notes[id].id;
        for (i, s) in self.notes[id].items().iter().enumerate().filter(|(_, s)| s.alive) {
            let Body::Ink { points, nib, color } = &s.body else { continue };
            let [x, y] = s.middle();
            let dy = gap.shift(s.question, x, y);
            let paper = self.notes[id].paper_at(y);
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
                let c = match tinted.get(&i) {
                    Some(TintKind::Help) if !matches!(*nib, Nib::Marker) => self.pointed_ink(id, *color, pointed_box),
                    Some(TintKind::Wrong) if !matches!(*nib, Nib::Marker) => self.wrong_ink(id, *color, s.bounds),
                    _ => seen(*color, paper),
                };
                (&mut ink, mix(c, paper, fade))
            };
            // Finished strokes tessellate once; a hit reuses those shapes
            // until the points, nib, colour or gap shift changes.
            let key = (note_id, i);
            if let Some(cached) = self.ink_cache.get(&key).filter(|hit| hit.nib == *nib && hit.color == c && hit.dy == dy && hit.points == *points) {
                layer.shapes.extend_from_slice(&cached.shapes);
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
                &mut self.ink_cache_bytes,
                key,
                CachedInk { points: owned, nib: *nib, color: c, dy, shapes: fresh.shapes, bytes },
                bytes,
                |c| c.bytes,
                INK_LIMIT,
            );
        }
        for d in &done {
            let paper = self.notes[id].paper_at(d.baseline);
            let c = mix(d.color, paper, self.fade(Some(d.q)));
            let dy = gap.shift(Some(d.q), d.x, d.baseline);
            crate::mathtext::draw_marked(&mut ink, &mut self.scene.text, &d.lay, d.em, d.x, d.baseline + dy, c, &d.marks);
            if let Some((cx, base, em, cc)) = d.caret {
                let w = (em * 0.07).clamp(1.5, 4.0);
                ink.fill(rect(cx - w / 2.0, base - em * 0.72 + dy, w, em * 0.95), mix(cc, paper, self.fade(Some(d.q))));
            }
        }
        // A caret in the gap where a missing wrong term belongs, on
        // lines still shown as ink (typeset ones drew theirs above).
        for (r, q, _, l) in &carets {
            if done.iter().any(|d| Some(d.q) == *q && d.line == *l) {
                continue;
            }
            let dy = gap.shift(*q, r.x, r.y);
            let paper = self.notes[id].paper_at(r.y);
            let c = wrong_ink(seen(INK, paper), &[paper], self.mark_on(State::Wrong, paper));
            ink.fill(rect(r.x, r.y + dy, r.w.max(2.0), r.h), c);
        }
        self.ink_view = Some((note_id, view));
        self.ink_tinted = tinted;
        self.ink_carets = carets;
        self.scene.ink = ink;
        self.scene.marker = marker;
        self.scene.ink_rev += 1;
        self.ink_stale = false;
    }

    /// Whether the line help is open on is one the checker itself proved
    /// wrong, in a box or loose on the page.
    fn tip_is_wrong(&self, tip: &crate::app::LiveTip) -> bool {
        self.is_wrong(tip.q, tip.auto, tip.line)
    }

    fn is_wrong(&self, q: usize, auto: Option<u64>, line: usize) -> bool {
        let Some(n) = self.note() else { return false };
        let states = match auto {
            Some(key) => n.auto_states.get(&key),
            None => n.line_states().get(&q),
        };
        matches!(states.and_then(|s| s.get(line)), Some(LineState::Wrong { .. }))
    }

    /// The handwritten line whose card or steps are open: its question,
    /// loose key, line and where it slipped.
    fn asked(&self) -> Option<(usize, Option<u64>, usize, Option<&crate::insight::Located>)> {
        if let Some(tip) = self.live_tip.as_ref().filter(|_| self.hint_open.to > 0.0) {
            return Some((tip.q, tip.auto, tip.line, tip.located.as_ref()));
        }
        let steps = self.unfolded.as_ref().filter(|u| !u.closing())?;
        match steps.work {
            Work::Boxed(q) => Some((q, None, steps.line, steps.located.as_ref())),
            Work::Loose(key) => Some((0, Some(key), steps.line, steps.located.as_ref())),
            Work::Typed(_) => None,
        }
    }

    /// The strokes of `ids` that drew `span` of `text`, worked out once
    /// per note revision and line fingerprint and then kept: the match
    /// is the expensive part, and an idle frame must not prove it again.
    /// Highlighter and shape strokes are never in the answer.
    fn line_match(&self, n: &Note, tag: &str, text: &str, span: std::ops::Range<usize>, ids: &[usize]) -> std::rc::Rc<LineTint> {
        use std::hash::{Hash, Hasher};
        let bounds: Vec<Rect> = ids.iter().map(|&k| n.items()[k].bounds).collect();
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        for (k, b) in ids.iter().zip(&bounds) {
            k.hash(&mut hasher);
            b.x.to_bits().hash(&mut hasher);
            b.y.to_bits().hash(&mut hasher);
            b.w.to_bits().hash(&mut hasher);
            b.h.to_bits().hash(&mut hasher);
        }
        let key = (n.id, n.rev(), format!("{tag}:{text}:{span:?}:{:x}", hasher.finish()));
        if let Some(hit) = self.tint_cache.borrow().get(&key) {
            return std::rc::Rc::clone(hit);
        }
        let local = crate::glyphs::strokes_of(text, span.clone(), &bounds);
        let caret = if span.start == span.end { crate::glyphs::caret_of(text, span.start, &bounds) } else { None };
        let strokes: Vec<usize> = local
            .unwrap_or_default()
            .into_iter()
            .map(|k| ids[k])
            .filter(|&k| matches!(n.items()[k].body, Body::Ink { nib, .. } if !matches!(nib, Nib::Marker)))
            .collect();
        let got = std::rc::Rc::new(LineTint { strokes, caret });
        {
            let mut cache = self.tint_cache.borrow_mut();
            cache.retain(|k, _| k.0 == key.0 && k.1 == key.1);
            cache.insert(key, std::rc::Rc::clone(&got));
        }
        got
    }

    /// Of the strokes `ids` of the line an open tip is about, the ones that drew
    /// the part that slipped, or all of them when that is not certain.
    fn slipped(&self, n: &Note, located: Option<&crate::insight::Located>, text: Option<&String>, ids: &[usize]) -> std::collections::HashSet<usize> {
        let fallback = || ids.iter().copied().collect();
        let Some(loc) = located else { return fallback() };
        let Some(text) = text else { return fallback() };
        let got = self.line_match(n, "help", text, loc.start..loc.end, ids);
        if got.strokes.is_empty() {
            fallback()
        } else {
            got.strokes.iter().copied().collect()
        }
    }

    /// The line help is open on, as (question, loose key, line).
    fn help_line(&self) -> Option<(Option<usize>, Option<u64>, usize)> {
        if let Some((q, line)) = self.hint {
            return Some((Some(q), None, line));
        }
        self.asked().map(|(q, auto, line, _)| (Some(q), auto, line))
    }

    /// The strokes the open help is about, drawn in a colour of their own
    /// until it closes: the very characters that slipped when their strokes
    /// are certain, or else the whole line the checker proved wrong.
    fn help_strokes(&self, id: usize) -> std::collections::HashSet<usize> {
        let n = &self.notes[id];
        if let Some((q, _)) = self.hint {
            return (0..n.items().len()).filter(|&k| n.items()[k].question == Some(q) && n.items()[k].reading.is_some_and(|r| r.wrong)).collect();
        }
        let Some((q, auto, line, located)) = self.asked() else { return Default::default() };
        // Only the step that went wrong, not the ones it carried along.
        if !self.is_wrong(q, auto, line) {
            return Default::default();
        }
        if let Some(key) = auto {
            let Some((_, _, specs)) = self.auto_now.as_ref().filter(|(id, ..)| *id == n.id) else { return Default::default() };
            let Some(written) = crate::auto::at(n, specs, key).and_then(|s| s.lines.get(line)) else { return Default::default() };
            return self.slipped(n, located, n.auto_texts.get(&key).and_then(|t| t.get(line)), &written.strokes);
        }
        let rows = n.rows(q);
        let Some(group) = rows.groups.get(line) else { return Default::default() };
        let ids: Vec<usize> = group.strokes.iter().map(|&k| rows.ids[k]).collect();
        self.slipped(n, located, n.line_texts.get(&q).and_then(|t| t.get(line)), &ids)
    }

    /// Every proved wrong handwritten term in this note, standing tinted
    /// in the error colour with nothing open, and a caret where a
    /// missing term belongs. Only a line the checker called wrong with a
    /// correction it proved (and the writer has not ignored) counts, and
    /// only when the strokes are told apart for certain.
    fn standing_tints(&self, id: usize) -> (std::collections::HashMap<usize, TintKind>, Vec<InkCaret>) {
        let mut tinted: std::collections::HashMap<usize, TintKind> = std::collections::HashMap::new();
        let mut carets: Vec<InkCaret> = Vec::new();
        let n = &self.notes[id];
        for q in n.alive() {
            if n.questions[q].script.as_ref().is_some_and(|s| s.ignored) {
                continue;
            }
            let Some(states) = n.line_states().get(&q) else { continue };
            let rows = n.rows(q);
            for (l, state) in states.iter().enumerate() {
                if !matches!(state, LineState::Wrong { .. }) {
                    continue;
                }
                let (Some(group), Some(text)) = (rows.groups.get(l), n.line_texts.get(&q).and_then(|t| t.get(l))) else { continue };
                let ids: Vec<usize> = group.strokes.iter().map(|&k| rows.ids[k]).collect();
                if ids.is_empty() {
                    continue;
                }
                let Some(corr) = self.line_correction(id, q, None, l).filter(|c| c.sure) else { continue };
                let got = self.line_match(n, &format!("wrong:{q}:{l}"), text, corr.wrong.clone(), &ids);
                if corr.wrong.start == corr.wrong.end {
                    if let Some(r) = got.caret {
                        carets.push((r, Some(q), None, l));
                    }
                } else {
                    for &k in &got.strokes {
                        tinted.insert(k, TintKind::Wrong);
                    }
                }
            }
        }
        if let Some((_, _, specs)) = self.auto_now.as_ref().filter(|(aid, ..)| *aid == n.id) {
            for spec in specs {
                let (Some(states), Some(texts)) = (n.auto_states.get(&spec.key), n.auto_texts.get(&spec.key)) else { continue };
                for (l, state) in states.iter().enumerate() {
                    if !matches!(state, LineState::Wrong { .. }) {
                        continue;
                    }
                    let (Some(line), Some(text)) = (spec.lines.get(l), texts.get(l)) else { continue };
                    let Some(corr) = self.line_correction(id, 0, Some(spec.key), l).filter(|c| c.sure) else { continue };
                    let got = self.line_match(n, &format!("wrong:auto:{}", spec.key), text, corr.wrong.clone(), &line.strokes);
                    if corr.wrong.start == corr.wrong.end {
                        if let Some(r) = got.caret {
                            carets.push((r, None, Some(spec.key), l));
                        }
                    } else {
                        for &k in &got.strokes {
                            tinted.insert(k, TintKind::Wrong);
                        }
                    }
                }
            }
        }
        (tinted, carets)
    }

    /// All tinted strokes on this note: standing wrong terms in the
    /// error colour, with the open help's strokes over them in the help
    /// colour. A caret on the line help is open on waits until it closes.
    fn tinted_strokes(&self, id: usize) -> (std::collections::HashMap<usize, TintKind>, Vec<InkCaret>) {
        let (mut tinted, mut carets) = self.standing_tints(id);
        for k in self.help_strokes(id) {
            tinted.insert(k, TintKind::Help);
        }
        if let Some((q, auto, l)) = self.help_line() {
            carets.retain(|c| !(c.1 == q && c.2 == auto && c.3 == l));
        }
        (tinted, carets)
    }

    /// What help written at `y` on the open note is drawn with: the page's
    /// own colour, to lay it on, then help, plain, quiet and rule.
    pub(crate) fn help_inks(&self, y: f32) -> [Rgba; 5] {
        let paper = self.note().map_or(PAPER, |n| n.paper_at(y));
        let text = seen(TEXT, paper);
        [paper, stand_out(PLUM, &[paper], READABLE), text, stand_out(SOFT, &[paper], READABLE), mix(paper, text, 0.15)]
    }

    /// Paper for a help card over `r`, stretched so that a line of work it
    /// would cut through is covered whole, never left showing in slivers.
    pub(crate) fn help_paper(&mut self, r: Rect, paper: Rgba) {
        let Some(n) = self.note() else { return };
        let boxed = n.alive().flat_map(|q| n.lines(q)).map(|l| (l.left, l.top, l.right, l.bottom));
        let loose = self.auto_now.iter().filter(|(id, _, _)| *id == n.id).flat_map(|(_, _, specs)| specs);
        let loose = loose.flat_map(|s| &s.lines).map(|l| (l.left, l.top, l.right, l.bottom));
        let (mut right, mut bottom) = (r.right(), r.bottom());
        for (x0, y0, x1, y1) in boxed.chain(loose) {
            if x0 < r.right() && x1 > r.x && y0 < r.bottom() && y1 > r.y {
                // Past the line's mark, and the pen's own width.
                right = right.max(x1 + 30.0);
                bottom = bottom.max(y1 + 6.0);
            }
        }
        self.scene.over.fill(rect(r.x, r.y, right - r.x, bottom - r.y), paper);
    }

    /// The standing error colour for a wrong term's ink at `b`: the
    /// error colour made readable on the paper and any highlighter
    /// over it, and told apart from the pen that wrote it.
    fn wrong_ink(&self, id: usize, pen: Rgba, b: Rect) -> Rgba {
        let mut on = self.highlights(id, b);
        let paper = self.notes[id].paper_at(b.y + b.h / 2.0);
        on.push(paper);
        wrong_ink(seen(pen, paper), &on, self.mark_on(State::Wrong, paper))
    }

    /// The pointing colour for ink at `b`, against the paper and any
    /// highlighter over it.
    fn pointed_ink(&self, id: usize, pen: Rgba, b: Rect) -> Rgba {
        let mut on = self.highlights(id, b);
        let paper = self.notes[id].paper_at(b.y + b.h / 2.0);
        on.push(paper);
        pointed(seen(pen, paper), &on)
    }

    /// The colours highlighter leaves on the page across `b`.
    fn highlights(&self, id: usize, b: Rect) -> Vec<Rgba> {
        let paper = self.notes[id].paper_at(b.y + b.h / 2.0);
        let over = self.notes[id].live_items().filter(|s| s.bounds.overlaps(&b));
        over.filter_map(|s| match s.body {
            Body::Ink { nib: Nib::Marker, color, .. } => Some(highlighted(color, paper)),
            _ => None,
        })
        .collect()
    }

    /// The fully written lines of formatted questions, placed on their ink
    /// and sized to its height. Pieces still missing from a replay, or
    /// mid-tidy, keep their ribbons instead.
    fn typeset_lines(&mut self, id: usize, heard: Option<(crate::model::Id, f64)>) -> Vec<DoneLine> {
        let mut done = Vec::new();
        let questions: Vec<usize> = self.notes[id].alive().filter(|&q| self.notes[id].formatted(q)).collect();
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
                    Body::Ink { color, .. } => seen(*color, n.paper_at(line.y + line.h / 2.0)),
                    _ => continue,
                };
                let tip = self.live_tip.as_ref().is_some_and(|t| (t.auto, t.q, t.line) == (None, q, l)) && n.lines(q).get(l).is_some_and(|l| l.state == State::Wrong);
                let help_open = self.hint == Some((q, l)) || tip;
                let color = if help_open { self.pointed_ink(id, color, *line) } else { color };
                let (em, x, baseline) = typeset_place(*line, lay);
                // Shown typeset, a proved wrong term takes the same
                // standing error colour as ink would, by character.
                let (mut marks, mut caret) = (Vec::new(), None);
                let proven_wrong = matches!(n.line_states().get(&q).and_then(|s| s.get(l)), Some(LineState::Wrong { .. }));
                if !help_open && proven_wrong {
                    if let Some(corr) = self.line_correction(id, q, None, l).filter(|c| c.sure) {
                        if let Some(text) = n.line_texts.get(&q).and_then(|t| t.get(l)) {
                            let paper = n.paper_at(line.y + line.h / 2.0);
                            let mut on = vec![paper];
                            on.extend(self.highlights(id, *line));
                            let wc = wrong_ink(seen(INK, paper), &on, self.mark_on(State::Wrong, paper));
                            if corr.wrong.start == corr.wrong.end && text.is_char_boundary(corr.wrong.start) {
                                let ci = text[..corr.wrong.start].chars().count();
                                caret = typeset_caret(lay, ci).map(|gx| (x + gx * em, baseline, em, wc));
                            } else if text.is_char_boundary(corr.wrong.start) && text.is_char_boundary(corr.wrong.end) {
                                let (a, b) = (text[..corr.wrong.start].chars().count(), text[..corr.wrong.end].chars().count());
                                if a < b {
                                    marks.push(crate::mathtext::Mark { chars: a..b, color: wc });
                                }
                            }
                        }
                    }
                }
                done.push(DoneLine { lay: std::rc::Rc::clone(lay), q, line: l, em, x, baseline, color, pieces: pieces.clone(), marks, caret });
            }
        }
        done
    }

    fn draw_live(&mut self, id: usize) {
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
        let paper = match self.live.as_ref().map(|l| &l.1) {
            Some(Live::Draw { start, .. }) => self.notes[id].paper_at(start[1]),
            Some(Live::Shape { from, .. } | Live::Frame { from, .. }) => self.notes[id].paper_at(from[1]),
            _ => PAPER,
        };
        let s = &mut self.scene;
        match self.live.as_ref().map(|l| &l.1) {
            Some(Live::Draw { points, nib: Nib::Marker, color, .. }) => ribbon(&mut s.live_marker, points, Nib::Marker, 0.0, *color),
            Some(Live::Draw { points, nib, color, .. }) => ribbon(&mut s.live, points, *nib, 0.0, seen(*color, paper)),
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
        let n = &self.notes[id];
        if q >= n.questions.len() {
            return;
        }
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
        // A box carried from a white worksheet onto dark paper, or back,
        // is drawn to show on both.
        let end = self.notes[id].paper_at(self.notes[id].questions[q].frame.bottom());
        let black = if dark(end) == dark(paper) { seen(INK, paper) } else { stand_out(IDLE, &[paper, end], 3.0) };
        let edge = if printed && dark(end) == dark(paper) { mix(black, PAPER, 0.62) } else { black };
        let tone = |c: Rgba| mix(c, paper, fade);
        // Marks and the result bar follow their line when the page parts.
        let down = f.y - n.questions[q].frame.y;
        let moved: Vec<f32> = lines
            .iter()
            .map(|line| match hinted {
                true if line.bottom > gap.cut => gap.by,
                true => 0.0,
                false => down,
            })
            .collect();
        let t = self.solved.get(&q).map(|s| self.now - s);
        let ease = |from: f64, len: f64| {
            let k = t.map_or(0.0, |t| ((t - from) / len).clamp(0.0, 1.0)) as f32;
            1.0 - (1.0 - k).powi(3)
        };
        let (close, pop) = (ease(0.1, 0.6), if self.shelf.prefs.party { ease(0.6, 0.4) } else { 0.0 });
        let bar = bar_width(self.shelf.prefs.bar);
        let good = self.mark_on(State::Right, paper);
        let marks = (good, self.mark_on(State::Wrong, paper), self.mark_on(State::Reading, paper), self.mark(State::Unread), self.mark_on(State::DomainOnly, paper));
        let left = if self.focus == Some(q) && !self.reading { self.steps_left().unwrap_or(0).min(MOST_DOTS) } else { 0 };
        let near = self.near();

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
            let top = if i == 0 { y } else { (lines[i - 1].bottom + line.top) / 2.0 + moved[i] };
            let end = lines.get(i + 1).map_or(line.bottom + 16.0, |m| (line.bottom + m.top) / 2.0) + moved[i];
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

        // A question marked done carries a tick beside its number, in the
        // number's own ink: the writer's mark, never a verdict.
        let more = if self.notes[id].completed(q) { 20.0_f32 } else { 0.0 };
        let tab = if printed {
            let (w, h) = ((46.0 + more).min(f.w), 34.0_f32.min(f.h));
            rect(r - w, y, w, h)
        } else {
            rect(x, y, 54.0 + more, 40.0)
        };
        l.fill(tab, tone(mix(if printed { mix(black, PAPER, 0.25) } else { black }, good, close)));
        let size = if printed { 17.0_f32.min(tab.h * 0.65) } else { 20.0 };
        let num = if close > 0.5 { PAPER } else { paper };
        l.text_mid(&mut self.scene.text, Face::SemiBold, size, tab.x + (tab.w - more) / 2.0, y + tab.h / 2.0 + size * 0.35, num, &number);
        if more > 0.0 {
            icon(l, CHECK, tab.right() - more / 2.0 - 5.0, y + tab.h / 2.0, size / 24.0, num);
        }
        // One quiet dot by the number for each step left. It only counts:
        // no colour of a verdict, and no word of what the steps are.
        for i in 0..left {
            let along = (14.0 + 13.0 * i as f32) * near;
            let cx = if printed { tab.x - along } else { tab.right() + along };
            let at = [cx, y + 13.0 * near];
            l.capsule(at, at, 3.2 * near, 3.2 * near, tone(mix(edge, paper, 0.35)));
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
                let mark = match self.notes[id].line_states().get(&q).and_then(|s| s.get(i)) {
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
                let right = wide.get(i).copied().unwrap_or(line.right);
                let (top, bottom) = (line.top + moved[i], line.bottom + moved[i]);
                let Some(mark) = mark else {
                    if self.shelf.prefs.live_sums {
                        if let Some(answer) = self.notes[id].line_answers.get(&q).and_then(|a| a.get(i)).cloned().flatten() {
                            self.live_answer_at(id, right, top, bottom, &answer);
                        }
                    }
                    continue;
                };
                // Judged where the ink is kept, drawn where it shows now.
                let c = tone(self.line_mark(id, line.state, right, line.top, line.bottom));
                self.live_marker(mark, right + 18.0, (top + bottom) / 2.0, c);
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
                    let r = rect(line.left - 16.0, line.top + moved[i] - 4.0, (right - line.left) + 48.0, (line.bottom - line.top) + 8.0);
                    self.hit(c.to_screen(r), Hit::LiveStep(q, i));
                }
            }
            // A printed row inside this box can be tapped to offer it as
            // the question's premise. Registered last so it wins where
            // it overlaps a line above the ink; a pen that moves still
            // writes. Rows outside the frame are never offered.
            for (si, abs) in &print_rows {
                self.hit(c.to_screen(abs.grow(6.0)), Hit::PrintLine(q, *si));
            }
        }
    }

    /// The colour of the mark beside a line whose ink ends at `right`: it
    /// reads on the page, and on any highlighter swiped past the line.
    fn line_mark(&self, id: usize, state: State, right: f32, top: f32, bottom: f32) -> Rgba {
        let c = self.mark_on(state, self.notes[id].paper_at(bottom));
        let lit = self.highlights(id, rect(right + 11.0, (top + bottom) / 2.0 - 7.0, 14.0, 14.0));
        if state == State::Unread || lit.is_empty() { c } else { stand_out(c, &lit, 3.0) }
    }

    /// The marks of loose handwriting grouped without a box. Nothing is
    /// drawn for an automatic question until the checker decided a line:
    /// no box, bar, chip or grey stretch, and no room is reserved. A
    /// decided line takes the same mark beside its ink as a boxed one,
    /// and the same tap feedback. A live answer may show on an undecided
    /// line ending in a bare '='.
    fn draw_auto_marks(&mut self, id: usize) {
        let Some((nid, _, specs)) = self.auto_now.clone() else { return };
        if nid != self.notes[id].id {
            return;
        }
        let cam: Camera = self.camera;
        for spec in &specs {
            if self.notes[id].auto_stamps.get(&spec.key) != Some(&spec.stamp) {
                continue;
            }
            let Some(states) = self.notes[id].auto_states.get(&spec.key).cloned() else { continue };
            if states.len() != spec.lines.len() {
                continue;
            }
            for (i, line) in spec.lines.iter().enumerate() {
                let state = &states[i];
                match state_live_mark(state) {
                    Some(mark) => {
                        // Work that only follows from a wrong line is not right.
                        let s = match state {
                            LineState::Wrong { .. } | LineState::Carried { .. } => State::Wrong,
                            LineState::TrigDomainOnly { .. } => State::DomainOnly,
                            _ => State::Right,
                        };
                        let c = self.line_mark(id, s, line.right, line.top, line.bottom);
                        self.live_marker(mark, line.right + 18.0, (line.top + line.bottom) / 2.0, c);
                        if !self.reading {
                            let r = rect(line.left - 16.0, line.top - 4.0, (line.right - line.left) + 48.0, (line.bottom - line.top) + 8.0);
                            self.hit(cam.to_screen(r), Hit::LiveStepAuto(spec.key, i));
                        }
                    }
                    None => {
                        // A given line has no mark, but its working can be
                        // brought out from it.
                        let work = Work::Loose(spec.key);
                        if !self.reading && (matches!(state, LineState::Premise) && self.rows_under(work, i).is_some() || self.unanswered(work, i)) {
                            let r = rect(line.left - 16.0, line.top - 4.0, (line.right - line.left) + 32.0, (line.bottom - line.top) + 8.0);
                            self.hit(cam.to_screen(r), Hit::LiveStepAuto(spec.key, i));
                        }
                        if self.shelf.prefs.live_sums {
                            if let Some(answer) = self.notes[id].auto_answers.get(&spec.key).and_then(|a| a.get(i)).cloned().flatten() {
                                self.live_answer_at(id, line.right, line.top, line.bottom, &answer);
                            }
                        }
                    }
                }
            }
        }
    }

    /// A live answer after a bare '=': soft grey typeset text just past
    /// the ink, never green or red, never saved. Shown only with room
    /// beside the line: if any ink stands where the words would go, the
    /// answer is not drawn.
    fn live_answer_at(&mut self, id: usize, right: f32, top: f32, bottom: f32, answer: &str) {
        if self.reading {
            return;
        }
        let size = ((bottom - top) * 0.75).clamp(9.0, 30.0);
        let x = right + 12.0;
        let w = self.scene.text.width(Face::Regular, size, answer);
        let zone = rect(x - 4.0, top, w + 8.0, (bottom - top).max(1.0));
        let page = page_at(top + (bottom - top) / 2.0);
        let blocked = self.notes[id].live_items().any(|it| page_at(it.bounds.y + it.bounds.h / 2.0) == page && it.bounds.overlaps(&zone));
        if blocked {
            return;
        }
        let c = if self.scene.night { dim(SOFT) } else { SOFT };
        self.scene.live.text(&mut self.scene.text, Face::Regular, size, x, bottom - size * 0.18, c, answer);
    }

    /// The accepted printed premise stays outlined so its binding is
    /// visible, and a tapped printed row gets its choice: use it as the
    /// premise, or remove the premise already bound to that row. Neither
    /// outline is a verdict colour: print is not student work.
    fn draw_premise_pick(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        if self.reading {
            return;
        }
        let cam = self.camera;
        // Outlines for every bound premise in the open note.
        let bound: Vec<(usize, Rect)> = self.notes[i]
            .alive()
            .filter_map(|q| self.notes[i].valid_premise(q).map(|p| (q, p.region)))
            .collect();
        let l = &mut self.scene.over;
        for (_, region) in &bound {
            l.round(
                region.grow(3.0),
                5.0,
                2.0,
                alpha(PAPER, 0.0),
                alpha(SOFT, 0.9),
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
        let [_, plum, plain, soft, _] = self.help_inks(abs.y);
        let l = &mut self.scene.over;
        l.round(abs.grow(3.0), 5.0, 2.5, alpha(PAPER, 0.0), plum);
        let (label, hit) = if is_premise {
            ("Remove premise", Hit::DropPremise(q))
        } else {
            ("Use as premise", Hit::UsePremise(q))
        };
        let baseline = abs.bottom() + 30.0;
        let end = {
            let t = &mut self.scene.text;
            l.text(t, Face::SemiBold, 19.0, abs.x, baseline, plain, label)
        };
        l.fill(rect(abs.x, baseline + 5.0, end - abs.x, 1.5), soft);
        let r = cam.to_screen(rect(abs.x - 8.0, baseline - 20.0, end - abs.x + 16.0, 32.0));
        self.hit(r, hit);
    }

    /// The size a tip's typeset answer is set at, from the writer's line.
    fn tip_em(&self, h: &crate::app::LiveTip) -> f32 {
        let Screen::Note(i) = self.screen else { return ANSWER_MIN_EM };
        let n = &self.notes[i];
        let (tall, texts) = match h.auto {
            Some(key) => {
                let spec = self.auto_now.as_ref().filter(|(x, ..)| *x == n.id).and_then(|(_, _, specs)| specs.iter().find(|s| s.key == key));
                (spec.and_then(|s| s.lines.get(h.line)).map(|l| l.bottom - l.top), n.auto_texts.get(&key))
            }
            None => (n.lines(h.q).get(h.line).map(|l| l.bottom - l.top), n.line_texts.get(&h.q)),
        };
        let wrote = texts.and_then(|t| t.get(h.line)).map_or("", String::as_str);
        answer_em(wrote, &self.scene.text, tall.unwrap_or(48.0))
    }

    /// Lays out a typeset answer and its quiet words before any paper is
    /// put down, so the paper can cover the whole card. None when the
    /// corrected line will not typeset and the words must say it instead.
    fn answer_prep(&self, corr: &crate::insight::Correction, quiet: &str, [x, y, w]: [f32; 3], want: f32) -> Option<AnswerPrep> {
        let avail = w.min(PAGE_W - x - 20.0).max(80.0);
        let (rows, em) = answer_layouts(&corr.line, &self.scene.text, want, avail)?;
        let (baselines, bottom) = answer_baselines(&rows, em, y + 14.0);
        let near = self.near();
        let quiet = self.scene.text.wrap(Face::Regular, 18.0 * near, quiet, w);
        let first = bottom + 8.0 + 18.0 * near;
        let foot = first + quiet.len() as f32 * 23.0 * near;
        Some(AnswerPrep { rows, em, quiet, baselines, first, foot })
    }

    /// Draws laid-out answer rows: the changed stretch in the right
    /// green, the rest in the help ink, over the card's paper.
    fn draw_answer_rows(&mut self, corr: &crate::insight::Correction, prep: &AnswerPrep, x: f32, out: &dyn Fn(f32) -> f32, plum: Rgba, good: Rgba) {
        let t = &mut self.scene.text;
        for (row, baseline) in prep.rows.iter().zip(&prep.baselines) {
            let k = out(*baseline);
            let marks = [crate::mathtext::Mark { chars: chars_of(&corr.line, &corr.right), color: alpha(good, k) }];
            crate::mathtext::draw_marked(&mut self.scene.over, t, &row.lay, prep.em, x + row.x_off, *baseline, alpha(plum, k), &marks);
        }
    }

    /// How much larger help is set on a page shown small, as on a phone,
    /// so its words stay easy to read without zooming in first.
    pub(crate) fn near(&self) -> f32 {
        (0.75 / self.camera.zoom.max(0.05)).clamp(1.0, 1.5)
    }

    /// A small read-only explanation under a live handwritten line.
    fn draw_live_tip(&mut self) {
        let Some(h) = self.live_tip.clone() else { return };
        let k = self.hint_open.now(self.now);
        if k <= 0.0 {
            return;
        }
        let x = h.x;
        let y = h.bottom + 6.0;
        let w = h.w.clamp(180.0, 620.0);
        let near = self.near();
        let inks @ [paper, plum, _, _, rule] = self.help_inks(h.bottom);
        // Only a step the checker proved wrong itself may be explained
        // online, and only where that is set up; carried and grey lines
        // point at their root instead.
        let can_explain = self.tip_is_wrong(&h) && (h.explain.is_some() || self.can_explain());
        let at_answer = h.shown().is_some() && self.shows_answer(h.level, h.explain.is_some());
        // Lay the answer out first, so its paper covers the whole card.
        let prep = if at_answer {
            let corr = h.shown().unwrap();
            let quiet = crate::app::quiet_words(&h.message, &corr.line, h.answer.as_deref());
            self.answer_prep(corr, &quiet, [x, y, w], self.tip_em(&h))
        } else {
            None
        };
        let text = match (&prep, &h.answer) {
            (Some(_), _) => None,
            // The corrected line will not typeset: say it in words.
            (None, answer) if at_answer => {
                let target = answer.as_deref().or(h.shown().map(|c| c.line.as_str())).unwrap_or_default();
                Some(format!("{} Try {target}.", h.message))
            }
            (None, Some(answer)) if self.shelf.prefs.answers => Some(format!("{} Try {answer}.", h.message)),
            _ => Some(self.tip_words(&h).to_string()),
        };
        let lines = text.map_or_else(Vec::new, |text| self.scene.text.wrap(Face::Regular, 21.0 * near, &text, w));
        let content_foot = prep.as_ref().map_or(y + 19.0 + (21.0 + lines.len() as f32 * 27.0) * near, |p| p.foot);
        // Work written below must not show through the words. The consent
        // card and the answer lay down their own paper further on.
        let rest = match &h.explain {
            _ if !can_explain => 0.0,
            None => 34.0,
            Some(ExplainUi::Waiting { .. } | ExplainUi::Failed(_)) => 48.0,
            Some(_) => 10.0,
        };
        let reading_h = self.reading_row_h(&h, w);
        let tall = content_foot + reading_h + rest - y - 4.0;
        let out = |at: f32| comes_out(k, tall, at - y - 4.0);
        self.help_paper(rect(x - 8.0, y + 4.0, w + 16.0, tall * k), alpha(paper, (4.0 * k).min(1.0)));
        self.scene.over.fill(rect(x, y + 4.0, w, 1.0), alpha(rule, k));
        if let (Some(p), Some(corr)) = (&prep, h.shown()) {
            let (good, soft) = (self.mark_on(State::Right, paper), inks[3]);
            self.draw_answer_rows(corr, p, x, &out, plum, good);
            let (t, l) = (&mut self.scene.text, &mut self.scene.over);
            for (i, row) in p.quiet.iter().enumerate() {
                let at = p.first + i as f32 * 23.0 * near;
                l.text(t, Face::Regular, 18.0 * near, x, at, alpha(soft, out(at)), row.trim_end());
            }
        } else {
            let (t, l) = (&mut self.scene.text, &mut self.scene.over);
            for (i, line) in lines.iter().enumerate() {
                let at = y + 19.0 + (21.0 + i as f32 * 27.0) * near;
                l.text(t, Face::Regular, 21.0 * near, x, at, alpha(plum, out(at)), line.trim_end());
            }
        }
        // What is below the words comes last, once the card is nearly out.
        let k = out(content_foot + reading_h);
        if reading_h > 0.0 {
            self.draw_reading_row(&h, x, content_foot, w, k, inks);
        }
        match &h.explain {
            _ if !can_explain => {}
            None => _ = self.help_button(x, content_foot + reading_h + 22.0, "Explain online", k, inks, Hit::ExplainOnline),
            Some(explain) => self.draw_explain(explain, [x, content_foot + reading_h, w], k, inks, [Hit::ExplainSend, Hit::ExplainCancel]),
        }
    }

    /// An underlined text button on a help card, returning where it ends.
    fn help_button(&mut self, x: f32, baseline: f32, label: &str, k: f32, [_, _, plain, soft, _]: [Rgba; 5], hit: Hit) -> f32 {
        let face = if matches!(hit, Hit::ExplainSend | Hit::WordExplainSend) { Face::SemiBold } else { Face::Regular };
        let l = &mut self.scene.over;
        let end = l.text(&mut self.scene.text, face, 18.0, x, baseline, alpha(plain, k), label);
        l.fill(rect(x, baseline + 4.0, end - x, 1.0), alpha(soft, k));
        let r = self.camera.to_screen(rect(x - 6.0, baseline - 17.0, end - x + 12.0, 26.0));
        self.hit(r, hit);
        end
    }

    /// The online part of a help card, `at` its left, the foot of the
    /// checker's words and its width: what would be sent and where, then
    /// the answer, labelled as the model's own.
    fn draw_explain(&mut self, explain: &ExplainUi, [x, foot, w]: [f32; 3], k: f32, inks: [Rgba; 5], [send, cancel]: [Hit; 2]) {
        let [paper, _, plain, soft, _] = inks;
        let mut yy = foot;
        match explain {
            ExplainUi::Consent { host, preview, .. } => {
                let t = &mut self.scene.text;
                let rows: Vec<String> =
                    preview.split('\n').flat_map(|part| t.wrap(Face::Regular, 16.0, part, w)).collect();
                // The full destination (scheme, host, port and path),
                // wrapped like the payload, so the card names exactly
                // where Send will post.
                let dest = t.wrap(Face::SemiBold, 18.0, &format!("Send this to {host}?"), w);
                // The preview can run past the lines below; clear the
                // ink under it so what will be sent stays readable.
                let bottom = yy
                    + 14.0
                    + 21.0 * dest.len() as f32
                    + 21.0 * rows.len() as f32
                    + 24.0
                    + 30.0
                    + 8.0;
                self.help_paper(rect(x - 8.0, yy + 10.0, w + 16.0, bottom - yy - 10.0), alpha(paper, k));
                let (t, l) = (&mut self.scene.text, &mut self.scene.over);
                yy += 14.0;
                for line in &dest {
                    yy += 21.0;
                    l.text(t, Face::SemiBold, 18.0, x, yy, alpha(plain, k), line.trim_end());
                }
                for line in &rows {
                    yy += 21.0;
                    l.text(t, Face::Regular, 16.0, x, yy, alpha(plain, k), line.trim_end());
                }
                yy += 24.0;
                l.text(t, Face::Regular, 15.0, x, yy, alpha(soft, k), "Only the step above is sent.");
                yy += 30.0;
                let end = self.help_button(x, yy, "Send", k, inks, send);
                self.help_button(end + 40.0, yy, "Cancel", k, inks, cancel);
            }
            ExplainUi::Waiting { .. } => {
                yy += 18.0;
                let l = &mut self.scene.over;
                let t = &mut self.scene.text;
                l.text(t, Face::Regular, 18.0, x, yy + 22.0, alpha(soft, k), "Asking…");
            }
            ExplainUi::Done(text) => {
                let t = &mut self.scene.text;
                let rows = t.wrap(Face::Regular, 18.0, text, w);
                let bottom = yy + 16.0 + 28.0 + 24.0 * rows.len() as f32 + 8.0;
                self.help_paper(rect(x - 8.0, yy + 12.0, w + 16.0, bottom - yy - 12.0), alpha(paper, k));
                let (t, l) = (&mut self.scene.text, &mut self.scene.over);
                yy += 16.0;
                // The model's words, labelled as its own and kept apart
                // from the checker's witness above.
                l.text(t, Face::SemiBold, 17.0, x, yy + 22.0, alpha(plain, k), "From an AI, so it may be wrong:");
                yy += 28.0;
                for line in &rows {
                    yy += 24.0;
                    l.text(t, Face::Regular, 18.0, x, yy, alpha(plain, k), line.trim_end());
                }
            }
            ExplainUi::Failed(error) => {
                yy += 18.0;
                let l = &mut self.scene.over;
                let t = &mut self.scene.text;
                l.text(t, Face::Regular, 17.0, x, yy + 22.0, alpha(soft, k), &error.message());
            }
        }
    }

    /// A shape for right, wrong, carried, domain-only, pending or unavailable, independent of colour.
    fn live_marker(&mut self, mark: LiveMark, x: f32, y: f32, c: Rgba) {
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
        let [_, plum, _, soft, rule] = self.help_inks(y);
        let t = &mut self.scene.text;
        let l = &mut self.scene.over;
        let w = f.right() - x - 24.0;
        l.fill(rect(x, y + 4.0, w, 1.0), alpha(rule, k));
        l.fill(rect(x, y + gap.by - 8.0, w, 1.0), alpha(rule, k));
        let end = l.text(t, Face::Regular, 22.0, x, y + 53.0, alpha(plum, k), hint);
        let ix = end + 28.0;
        let e = l.text(t, Face::Regular, 18.0, ix, y + 53.0, alpha(soft, k), "Ignore");
        l.fill(rect(ix, y + 57.0, e - ix, 1.0), alpha(soft, k));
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
        if self.minis.get(&key).is_none_or(|m| (m.rev, m.width, m.tint, m.states) != stamp) {
            let k = w / PAGE_W;
            let top = page_rect(page).y;
            let paper = n.paper_at(top);
            let mut l = Layer::default();
            l.clear(1.0, false);
            let pt = |x: f32, y: f32| [x * k, (y - top) * k];
            for k in n.alive() {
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
                        let mut last = pt(points[0].x, points[0].y);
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
                        for r in words::runs(&self.scene.text, text, *size, look, 0, s.bounds.w, false).iter() {
                            let (x, y) = (s.bounds.x + r.x, s.bounds.y + r.y + r.base - 0.32 * size);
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
                cache_put(&mut self.minis, &mut self.minis_bytes, key, mini, bytes, |m| m.bytes(), MINI_LIMIT);
                return std::borrow::Cow::Borrowed(&self.minis[&key].ink);
            }
            return std::borrow::Cow::Owned(mini.ink);
        }
        std::borrow::Cow::Borrowed(&self.minis[&key].ink)
    }

    /// Draws page `page` of note `i` in `r`, which shows its top part.
    pub(crate) fn mini(&mut self, i: usize, page: usize, r: Rect, ui: bool) {
        let n = &self.notes[i];
        let paper = TINTS[n.tint as usize % TINTS.len()];
        let k = r.w / PAGE_W;
        // Only the page's picture number is needed here; cloning the page
        // would copy its whole text layer on every frame.
        let Some(back) = n.pages.get(page).map(|p| p.back) else { return };
        let pictures: Vec<(u64, Rect)> = n
            .live_items()
            .filter_map(|s| match s.body {
                Body::Picture(id) => Some((id, s.bounds)),
                _ => None,
            })
            .chain(back.map(|b| (b, page_rect(page))))
            .collect();
        let template = n.template;
        if n.locked && !ui {
            let l = &mut self.scene.under;
            l.fill(r, LINE);
            icon(&mut self.scene.mid, LOCK, r.x + r.w / 2.0, r.y + r.h / 2.0, (r.w / 60.0).min(1.8), TEXT);
            return;
        }
        let s = &mut self.scene;
        let l = if ui { &mut s.ui } else { &mut s.under };
        l.fill(r, if back.is_some() { PAPER } else { paper });
        // Too small to read as a pattern.
        if back.is_none() && r.w > 100.0 {
            rule(l, r, template, k, paper);
        }
        for (id, b) in pictures.into_iter().rev() {
            let b = rect(r.x + b.x * k, r.y + (b.y - page_rect(page).y) * k, b.w * k, b.h * k);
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
        let ink: Vec<Mark> = self
            .mini_ink(i, page, r.w)
            .iter()
            .filter(|m| m.a[1].max(m.a[3]) < r.h - 1.0 && m.a[1].min(m.a[3]) > 0.0 && m.a[0].max(m.a[2]) < r.w && m.a[0].min(m.a[2]) > 0.0)
            .copied()
            .collect();
        let l = if ui { &mut self.scene.ui } else { &mut self.scene.mid };
        l.stamp(&ink, r.x, r.y);
    }
}

#[cfg(test)]
mod tests {
    use super::{answer_em, answer_layouts, AnswerRow, Text, INK_LIMIT, MINI_LIMIT};
    use crate::app::App;
    use crate::model::{Body, Item, Nib, Note, Page, Point, Question, PAGE_H};
    use crate::theme::{INK, OK};

    #[test]
    fn a_question_is_grouped_when_it_is_first_drawn() {
        let mut n = Note::blank(986, "lazy rows", INK);
        // Forty boxes, one per screen-height, so only the first is drawn.
        for k in 0..40 {
            let y = 60.0 + k as f32 * 3000.0;
            n.questions.push(Question { frame: crate::draw::rect(60.0, y, 480.0, 560.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        n.questions.push(Question { frame: crate::draw::rect(60.0, 60.0, 480.0, 560.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        let job = crate::read::Job { note: note.id, question: 0, top: 0.0, bottom: 0.0, left: 0.0, right: 0.0, fingerprint: 0, stamp: crate::read::stamp(note, 0), auto: None };
        assert!(app.apply_read(&job, vec![crate::check::LineState::Proven]));
        let after = app.mini_ink(i, 0, 200.0).to_vec();
        assert!(after.iter().any(|m| m.fill == OK || m.edge == OK), "the cached page copy repaints the solved corner");
    }

    #[test]
    fn a_tint_change_rebuilds_the_page_copy() {
        let mut n = Note::blank(985, "tint copy", INK);
        n.questions.push(Question { frame: crate::draw::rect(60.0, 60.0, 480.0, 560.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
    fn an_answer_fits_at_its_size_then_scales_down() {
        let t = Text::default();
        let of = |want, avail| answer_layouts("x = 4", &t, want, avail).unwrap();
        let (roomy, em) = of(40.0, 500.0);
        assert_eq!((roomy.len(), em), (1, 40.0));
        let (tight, em) = of(40.0, 60.0);
        assert_eq!(tight.len(), 1, "a short line scales down on one row");
        assert!((18.0..40.0).contains(&em) && tight[0].lay.width * em <= 60.5, "and fits the room");
    }

    #[test]
    fn an_answer_is_sized_by_what_was_written() {
        let t = Text::default();
        assert!(answer_em("x = 8/3", &t, 60.0) < answer_em("x = 4", &t, 60.0), "a tall fraction at one height is smaller writing");
    }

    #[test]
    fn a_long_answer_breaks_at_its_signs() {
        let t = Text::default();
        for (text, avail, least) in [
            ("123x + 456789 = 987654321", 140.0, 2),
            ("123456789 + 987654321 + 5x + 77777 = 3(x + 123456) - 88888", 160.0, 4),
            ("(x + 1)/(x - 22222) = 1/2 + 33333x", 110.0, 2),
        ] {
            let (whole, _) = answer_layouts(text, &t, 24.0, 5000.0).unwrap();
            let (rows, em) = answer_layouts(text, &t, 24.0, avail).unwrap();
            assert!(rows.len() >= least, "{text}: {} rows", rows.len());
            assert!(em >= 17.9, "{text} stays readable: {em}");
            // Nothing is lost, doubled or out of order.
            let all = |rows: &[AnswerRow]| rows.iter().flat_map(|r| r.lay.glyphs.iter().map(|g| (g.ch, g.src))).collect::<Vec<_>>();
            assert_eq!(all(&rows).len(), all(&whole).len());
            assert_eq!(rows.iter().map(|r| r.lay.rules.len()).sum::<usize>(), whole[0].lay.rules.len());
            for (n, r) in rows.iter().enumerate() {
                assert!(r.x_off + r.lay.width * em <= avail + 0.5, "{text}: row {n} stays in the room");
                assert!(n == 0 || matches!(r.lay.glyphs[0].ch, '=' | '+' | '−'), "{text}: row {n} starts at a sign");
            }
        }
        // Nowhere to break: the line still fits the page on one row.
        let (plain, em) = answer_layouts("123456789987654321", &t, 24.0, 90.0).unwrap();
        assert!(plain.len() == 1 && plain[0].lay.width * em <= 90.5);
        // What will not typeset at all refuses, for the words fallback.
        assert!(answer_layouts("x₁₂", &t, 48.0, 500.0).is_none());
    }

    #[test]
    fn page_copies_stay_within_their_entry_and_byte_budgets() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.clear();
        // 5000 tiny copies fit the byte budget but not the entry budget.
        for k in 0..5000u64 {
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
    }
}
