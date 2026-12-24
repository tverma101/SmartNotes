//! Typeset math for one read line: the checker's transcript language laid
//! out the way TeX sets it, with the app's own fonts.
//!
//! Parsing is presentation only. It accepts the spellings the checker and
//! the transcript translator produce (and a few whole-word claims: givens,
//! applications, units), lays fractions, scripts, roots and big operators
//! out in two dimensions, and refuses anything it cannot lay out exactly.
//! A refused line keeps its ink; formatting never changes a verdict.
//!
//! Coordinates are in em (one unit is the line's font size), x right, y
//! down, the baseline at y = 0. Drawing scales them by the size matched to
//! the handwriting.

use crate::draw::{Face, Layer, Text};
use crate::theme::Rgba;
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Glyph {
    pub ch: char,
    /// Left edge in em, and the baseline in em (negative is above it).
    pub x: f32,
    pub y: f32,
    /// Size as a share of the line's font size.
    pub scale: f32,
    /// Character range (`start..end`) in the original input line.
    pub span: (usize, usize),
    /// Whether this glyph uses KaTeX math italic (variables / Greek letters).
    pub italic: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Rule {
    pub x1: f32,
    pub y1: f32,
    pub x2: f32,
    pub y2: f32,
    /// Stroke thickness in em.
    pub thick: f32,
    /// Character range (`start..end`) in the original input line.
    pub span: (usize, usize),
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Layout {
    pub glyphs: Vec<Glyph>,
    pub rules: Vec<Rule>,
    pub width: f32,
    /// Ink above and below the baseline, in em.
    pub ascent: f32,
    pub descent: f32,
}

/// Lays out one transcript line, or None when any part cannot be laid out
/// with the bundled fonts (an unknown command, a missing glyph, unbalanced
/// brackets, an empty stretch). Bounded: long or deeply nested lines fail.
pub(crate) fn layout(text: &str, fonts: &Text) -> Option<Layout> {
    let lead = text.chars().take_while(|c| c.is_whitespace()).count();
    let text = text.trim();
    if text.is_empty() || text.chars().count() > MAX_CHARS || text.contains(['\n', '\r']) {
        return None;
    }
    let mut p = Parser { s: text.chars().collect(), at: 0, depth: 0 };
    let node = p.parse_seq(&[])?;
    p.space();
    if p.at != p.s.len() {
        return None;
    }
    let mut f = Fonts { t: fonts, cache: HashMap::new() };
    let m = measure(&node, &mut f, 1.0)?;
    let mut out = Layout { width: m.w, ascent: m.asc, descent: m.desc, ..Default::default() };
    place(&node, &mut f, 1.0, 0.0, 0.0, (0, 0), &mut out)?;
    if lead > 0 {
        for g in &mut out.glyphs {
            if g.span.0 < g.span.1 {
                g.span = (g.span.0 + lead, g.span.1 + lead);
            }
        }
        for r in &mut out.rules {
            if r.span.0 < r.span.1 {
                r.span = (r.span.0 + lead, r.span.1 + lead);
            }
        }
    }
    if out.glyphs.is_empty() || !out.width.is_finite() || out.width <= 0.0 {
        return None;
    }
    Some(out)
}

/// Chooses the authentic KaTeX face for a laid-out math glyph, falling back to
/// `Face::Regular` only when KaTeX has no glyph for `ch` (never a tofu box).
pub(crate) fn math_face(fonts: &Text, ch: char, italic: bool) -> Face {
    if italic && fonts.has_glyph(Face::MathItalic, ch) {
        Face::MathItalic
    } else if fonts.has_glyph(Face::Math, ch) {
        Face::Math
    } else {
        Face::Regular
    }
}

/// Whether a `Node::Run` represents a math variable (set in italic serif)
/// rather than a number, operator, or upright function word (`sin`, `cos`, ...).
fn is_italic_var_char(chars: &[char], idx: usize) -> bool {
    let ch = chars[idx];
    if ch.is_ascii_alphabetic() {
        return chars.len() == 1;
    }
    matches!(ch, 'α'..='ω' | 'ϑ' | 'ϕ') && chars.len() == 1
}

/// Draws a layout with its left edge at `x` and its baseline at `baseline`,
/// scaled so one em is `em` points.
pub(crate) fn draw(layer: &mut Layer, fonts: &mut Text, lay: &Layout, em: f32, x: f32, baseline: f32, color: Rgba) {
    let mut buf = [0u8; 4];
    for g in &lay.glyphs {
        let it = g.ch.encode_utf8(&mut buf);
        let face = math_face(fonts, g.ch, g.italic);
        layer.text(fonts, face, em * g.scale, x + g.x * em, baseline + g.y * em, color, it);
    }
    for r in &lay.rules {
        layer.path(&[[x + r.x1 * em, baseline + r.y1 * em], [x + r.x2 * em, baseline + r.y2 * em]], r.thick * em, color);
    }
}

/// Character range (`start..end`) in a line's original transcript string.
pub(crate) type CharSpan = (usize, usize);

/// Colouring for a math row with an optional highlighted character span.
#[derive(Clone, Copy)]
pub(crate) struct SpanStyle {
    pub base: Rgba,
    pub highlight: Option<CharSpan>,
    pub color: Rgba,
}

/// Draws a layout highlighting glyphs and rules overlapping `style.highlight`
/// in `style.color` and all other glyphs/rules in `style.base`.
pub(crate) fn draw_span_highlight(
    layer: &mut Layer,
    fonts: &mut Text,
    lay: &Layout,
    em: f32,
    x: f32,
    baseline: f32,
    style: SpanStyle,
) {
    draw_span_highlight_inner(layer, fonts, lay, em, x, baseline, style, false);
}

fn span_hits(highlight: Option<CharSpan>, span: CharSpan) -> bool {
    highlight.is_some_and(|(s, e)| s < e && span.0 < e && span.1 > s)
}

#[allow(clippy::too_many_arguments)]
fn draw_span_highlight_inner(
    layer: &mut Layer,
    fonts: &mut Text,
    lay: &Layout,
    em: f32,
    x: f32,
    baseline: f32,
    style: SpanStyle,
    underline: bool,
) {
    let mut buf = [0u8; 4];
    let mut ul_x1 = f32::INFINITY;
    let mut ul_x2 = f32::NEG_INFINITY;
    let mut ul_y = f32::NEG_INFINITY;
    for g in &lay.glyphs {
        let hit = span_hits(style.highlight, g.span);
        let c = if hit { style.color } else { style.base };
        let it = g.ch.encode_utf8(&mut buf);
        let face = math_face(fonts, g.ch, g.italic);
        let end_x = layer.text(fonts, face, em * g.scale, x + g.x * em, baseline + g.y * em, c, it);
        if underline && hit {
            let gx1 = x + g.x * em;
            let gx2 = end_x.max(gx1 + em * 0.25 * g.scale);
            ul_x1 = ul_x1.min(gx1);
            ul_x2 = ul_x2.max(gx2);
            ul_y = ul_y.max(baseline + g.y * em + em * 0.16 * g.scale);
        }
    }
    for r in &lay.rules {
        let hit = span_hits(style.highlight, r.span);
        let c = if hit { style.color } else { style.base };
        let rx1 = x + r.x1 * em;
        let rx2 = x + r.x2 * em;
        let ry1 = baseline + r.y1 * em;
        let ry2 = baseline + r.y2 * em;
        layer.path(&[[rx1, ry1], [rx2, ry2]], r.thick * em, c);
        if underline && hit {
            ul_x1 = ul_x1.min(rx1);
            ul_x2 = ul_x2.max(rx2);
            ul_y = ul_y.max(ry1.max(ry2) + em * 0.18);
        }
    }
    if underline && ul_x1.is_finite() && ul_x2 > ul_x1 {
        let uy = ul_y.max(baseline + em * 0.18);
        layer.path(&[[ul_x1 - 1.5, uy], [ul_x2 + 1.5, uy]], (em * 0.09).max(1.8), style.color);
    }
}

/// Draws a ghost correction row: unchanged glyphs in softened `style.base`
/// (0.66 alpha) and changed glyphs overlapping `style.highlight` in
/// full-strength `style.color`.
pub(crate) fn draw_ghost_row(
    layer: &mut Layer,
    fonts: &mut Text,
    lay: &Layout,
    em: f32,
    x: f32,
    baseline: f32,
    style: SpanStyle,
) {
    let soft = SpanStyle { base: crate::theme::alpha(style.base, 0.66), ..style };
    draw_span_highlight(layer, fonts, lay, em, x, baseline, soft);
}

/// Computes the minimal differing character spans `(in_from, in_to)` between
/// two lines by trimming their common prefix and non-overlapping common suffix.
/// When the lines differ after ignoring whitespace, diffs in non-whitespace
/// space so formatting spaces (e.g. `"2x + 3 = 15"` vs `"2x+3=14"`) never
/// inflate the highlighted span across unchanged terms.
pub(crate) fn minimal_diff_spans(from: &str, to: &str) -> (Option<CharSpan>, Option<CharSpan>) {
    let a_ns: Vec<(usize, char)> = from.chars().enumerate().filter(|(_, c)| !c.is_whitespace()).collect();
    let b_ns: Vec<(usize, char)> = to.chars().enumerate().filter(|(_, c)| !c.is_whitespace()).collect();
    let mut pre = 0;
    while pre < a_ns.len() && pre < b_ns.len() && a_ns[pre].1 == b_ns[pre].1 {
        pre += 1;
    }
    if pre == a_ns.len() && pre == b_ns.len() {
        return (None, None);
    }
    let mut suf = 0;
    let max_suf = (a_ns.len() - pre).min(b_ns.len() - pre);
    while suf < max_suf && a_ns[a_ns.len() - 1 - suf].1 == b_ns[b_ns.len() - 1 - suf].1 {
        suf += 1;
    }
    let a_end = a_ns.len() - suf;
    let b_end = b_ns.len() - suf;
    let from_span = (pre < a_end).then(|| (a_ns[pre].0, a_ns[a_end - 1].0 + 1));
    let to_span = (pre < b_end).then(|| (b_ns[pre].0, b_ns[b_end - 1].0 + 1));
    (from_span, to_span)
}

const MAX_CHARS: usize = 240;
const MAX_DEPTH: usize = 20;
/// Numerator and denominator size inside a stacked fraction.
const FRAC_SCALE: f32 = 0.85;
/// Script size beside a base.
const SCRIPT_SCALE: f32 = 0.7;
/// The math axis height above the baseline, in em.
const AXIS: f32 = 0.25;

type GlyphMetrics = (f32, f32, f32);

struct Fonts<'a> {
    t: &'a Text,
    cache: HashMap<(Face, char), Option<GlyphMetrics>>,
}

impl Fonts<'_> {
    /// Advance, ink above the baseline and ink below it, at one em.
    fn glyph(&mut self, ch: char) -> Option<(f32, f32, f32)> {
        self.glyph_styled(ch, false)
    }
    fn glyph_styled(&mut self, ch: char, italic: bool) -> Option<(f32, f32, f32)> {
        let face = math_face(self.t, ch, italic);
        *self.cache.entry((face, ch)).or_insert_with(|| self.t.glyph_em(face, ch))
    }
    fn adv(&mut self, ch: char, scale: f32) -> Option<f32> {
        Some(self.glyph(ch)?.0 * scale)
    }
    /// Full ink height of a glyph at `scale`.
    fn tall(&mut self, ch: char, scale: f32) -> Option<f32> {
        let g = self.glyph(ch)?;
        Some((g.1 + g.2) * scale)
    }
}

#[derive(Clone, Copy)]
struct M {
    w: f32,
    asc: f32,
    desc: f32,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Cls {
    Ord,
    Bin,
    /// A unary sign or a tight postfix with no space before it.
    Tight,
    Rel,
    Punct,
    Text,
    Unit,
    Big,
    /// A `lim` or derivative operator whose scope is the rest of the
    /// stretch: a following fraction belongs to its body, never to it, so
    /// the `/` numerator pop stops here, exactly as the checker scopes it.
    Prefix,
}

struct Item {
    node: Node,
    cls: Cls,
}

/// Which script is being bound, for the checker's binding rules.
#[derive(Clone, Copy, PartialEq)]
enum ScriptKind {
    Sup,
    Sub,
    /// The base of `log_N(...)`, the one multi-digit subscript allowed.
    LogSub,
}

enum Node {
    /// Glyphs in a row at the node's scale: numbers, words, operators.
    Run(Vec<char>),
    Seq(Vec<Item>),
    Frac(Box<Node>, Box<Node>),
    Sqrt { body: Box<Node>, index: Option<Box<Node>> },
    Script { base: Box<Node>, sup: Option<Box<Node>>, sub: Option<Box<Node>> },
    /// A base with a centered subscript below it, as under `lim`.
    Under { base: Box<Node>, sub: Box<Node> },
    Delim { open: Option<char>, body: Box<Node>, close: Option<char> },
    /// Transparent wrapper carrying the source character range for highlighting.
    Span(Box<Node>, (usize, usize)),
}

fn peel(mut node: &Node) -> &Node {
    while let Node::Span(inner, _) = node {
        node = inner;
    }
    node
}

/// Space before an item, in em at the sequence's scale.
fn gap(prev: &Cls, cur: &Cls, scale: f32) -> f32 {
    use Cls::*;
    let mu = scale / 18.0;
    match (prev, cur) {
        (_, Punct) | (Tight, _) => 0.0,
        (Punct, _) => 2.0 * mu,
        (_, Prefix) => 4.0 * mu,
        (Prefix, _) => 2.0 * mu,
        (_, Bin) | (Bin, _) => 4.0 * mu,
        (_, Rel) | (Rel, _) => 5.0 * mu,
        (Text, Text) => 5.0 * mu,
        (_, Text) => 4.0 * mu,
        (Text, _) => 4.0 * mu,
        (_, Unit) => 3.0 * mu,
        (Unit, _) => 1.0 * mu,
        (_, Big) => 3.0 * mu,
        (Big, _) => 2.0 * mu,
        _ => 0.5 * mu,
    }
}

fn measure(node: &Node, f: &mut Fonts, scale: f32) -> Option<M> {
    match node {
        Node::Run(chars) => {
            let (mut w, mut asc, mut desc) = (0.0, 0.0f32, 0.0f32);
            for (i, &ch) in chars.iter().enumerate() {
                let g = f.glyph_styled(ch, is_italic_var_char(chars, i))?;
                w += g.0 * scale;
                asc = asc.max(g.1 * scale);
                desc = desc.max(g.2 * scale);
            }
            Some(M { w, asc, desc })
        }
        Node::Seq(items) => {
            let (mut w, mut asc, mut desc, mut prev) = (0.0, 0.0f32, 0.0f32, None::<&Cls>);
            for it in items {
                if let Some(p) = prev {
                    w += gap(p, &it.cls, scale);
                }
                let m = measure(&it.node, f, scale)?;
                w += m.w;
                asc = asc.max(m.asc);
                desc = desc.max(m.desc);
                prev = Some(&it.cls);
            }
            Some(M { w, asc, desc })
        }
        Node::Frac(num, den) => {
            let cs = scale * FRAC_SCALE;
            let n = measure(num, f, cs)?;
            let d = measure(den, f, cs)?;
            let side = 0.14 * scale;
            let w = n.w.max(d.w) + 2.0 * side;
            let asc = AXIS * scale + 0.10 * scale + n.desc + n.asc;
            let desc = d.asc + 0.10 * scale + d.desc - AXIS * scale;
            Some(M { w, asc, desc: desc.max(0.0) })
        }
        Node::Sqrt { body, index } => {
            let b = measure(body, f, scale)?;
            let want = b.asc + b.desc + 0.18 * scale;
            let tall1 = f.tall('√', 1.0)?;
            let gs = (want / tall1).max(scale);
            let w = f.adv('√', gs)? + b.w + 0.06 * scale;
            let root = f.glyph('√')?;
            let mut asc = (root.1 * gs).max(b.asc + 0.12 * scale);
            if let Some(i) = index {
                let im = measure(i, f, scale * 0.62)?;
                asc = asc.max(im.asc + im.desc + 0.30 * scale);
            }
            Some(M { w, asc, desc: b.desc.max(root.2 * gs) })
        }
        Node::Script { base, sup, sub } => {
            let b = measure(base, f, scale)?;
            let ss = scale * SCRIPT_SCALE;
            let (mut asc, mut desc, mut extra) = (b.asc, b.desc, 0.0f32);
            if let Some(s) = sup {
                let m = measure(s, f, ss)?;
                extra = extra.max(m.w);
                asc = asc.max(sup_raise(scale) + m.asc);
            }
            if let Some(s) = sub {
                let m = measure(s, f, ss)?;
                extra = extra.max(m.w);
                desc = desc.max(sub_drop(scale) + m.desc);
            }
            Some(M { w: b.w + extra + if extra > 0.0 { 0.03 * scale } else { 0.0 }, asc, desc })
        }
        Node::Under { base, sub } => {
            let b = measure(base, f, scale)?;
            let s = measure(sub, f, scale * SCRIPT_SCALE)?;
            let w = b.w.max(s.w + 0.10 * scale);
            let desc = b.desc + 0.06 * scale + s.asc + s.desc;
            Some(M { w, asc: b.asc, desc })
        }
        Node::Delim { open, body, close } => {
            let b = measure(body, f, scale)?;
            let mut w = b.w;
            let (mut asc, mut desc) = (b.asc, b.desc);
            for ch in [open, close].into_iter().flatten() {
                let g = delim_scale(f, *ch, scale, b.asc + b.desc)?;
                w += f.adv(*ch, g)?;
                let gi = f.glyph(*ch)?;
                asc = asc.max(gi.1 * g);
                desc = desc.max(gi.2 * g);
            }
            Some(M { w, asc, desc })
        }
        Node::Span(inner, _) => measure(inner, f, scale),
    }
}

/// How far a superscript's baseline sits above the base baseline.
fn sup_raise(scale: f32) -> f32 {
    0.44 * scale
}

/// How far a subscript's baseline sits below the base baseline.
fn sub_drop(scale: f32) -> f32 {
    0.20 * scale
}

/// The smallest delimiter size whose ink covers `need` of height.
fn delim_scale(f: &mut Fonts, ch: char, scale: f32, need: f32) -> Option<f32> {
    for step in [1.0, 1.35, 1.8, 2.5, 3.4, 4.6] {
        let g = scale * step;
        if f.tall(ch, g)? >= need * 0.92 {
            return Some(g);
        }
    }
    Some(scale * 4.6)
}

fn run_glyphs(chars: &[char], f: &mut Fonts, scale: f32, x: f32, y: f32, span: (usize, usize), out: &mut Layout) -> Option<f32> {
    let mut pen = x;
    let exact = chars.len() == span.1.saturating_sub(span.0);
    for (i, &ch) in chars.iter().enumerate() {
        let italic = is_italic_var_char(chars, i);
        let g = f.glyph_styled(ch, italic)?;
        let gspan = if exact { (span.0 + i, span.0 + i + 1) } else { span };
        out.glyphs.push(Glyph { ch, x: pen, y, scale, span: gspan, italic });
        pen += g.0 * scale;
    }
    Some(pen)
}

fn place(node: &Node, f: &mut Fonts, scale: f32, x: f32, y: f32, span: (usize, usize), out: &mut Layout) -> Option<()> {
    match node {
        Node::Span(inner, sp) => {
            place(inner, f, scale, x, y, *sp, out)?;
        }
        Node::Run(chars) => {
            run_glyphs(chars, f, scale, x, y, span, out)?;
        }
        Node::Seq(items) => {
            let (mut pen, mut prev) = (x, None::<&Cls>);
            for it in items {
                if let Some(p) = prev {
                    pen += gap(p, &it.cls, scale);
                }
                place(&it.node, f, scale, pen, y, span, out)?;
                pen += measure(&it.node, f, scale)?.w;
                prev = Some(&it.cls);
            }
        }
        Node::Frac(num, den) => {
            let cs = scale * FRAC_SCALE;
            let n = measure(num, f, cs)?;
            let d = measure(den, f, cs)?;
            let m = measure(node, f, scale)?;
            let side = 0.14 * scale;
            let num_y = y - AXIS * scale - 0.10 * scale - n.desc;
            let den_y = y - AXIS * scale + 0.10 * scale + d.asc;
            place(num, f, cs, x + (m.w - n.w) / 2.0, num_y, span, out)?;
            place(den, f, cs, x + (m.w - d.w) / 2.0, den_y, span, out)?;
            out.rules.push(Rule { x1: x + side * 0.4, y1: y - AXIS * scale, x2: x + m.w - side * 0.4, y2: y - AXIS * scale, thick: 0.05 * scale, span });
        }
        Node::Sqrt { body, index } => {
            let b = measure(body, f, scale)?;
            let want = b.asc + b.desc + 0.18 * scale;
            let tall1 = f.tall('√', 1.0)?;
            let gs = (want / tall1).max(scale);
            let root_w = f.adv('√', gs)?;
            if let Some(i) = index {
                let im = measure(i, f, scale * 0.62)?;
                place(i, f, scale * 0.62, x + root_w * 0.30, y - (b.asc + 0.12 * scale) * 0.55 - im.desc, span, out)?;
            }
            out.glyphs.push(Glyph { ch: '√', x, y, scale: gs, span, italic: false });
            let bx = x + root_w + 0.04 * scale;
            place(body, f, scale, bx, y, span, out)?;
            let top = y - b.asc - 0.10 * scale;
            out.rules.push(Rule { x1: x + root_w * 0.52, y1: top, x2: bx + b.w + 0.04 * scale, y2: top, thick: 0.05 * scale, span });
        }
        Node::Script { base, sup, sub } => {
            let b = measure(base, f, scale)?;
            place(base, f, scale, x, y, span, out)?;
            let ss = scale * SCRIPT_SCALE;
            let sx = x + b.w + 0.03 * scale;
            if let Some(s) = sup {
                place(s, f, ss, sx, y - sup_raise(scale), span, out)?;
            }
            if let Some(s) = sub {
                place(s, f, ss, sx, y + sub_drop(scale), span, out)?;
            }
        }
        Node::Under { base, sub } => {
            let b = measure(base, f, scale)?;
            let s = measure(sub, f, scale * SCRIPT_SCALE)?;
            let m = measure(node, f, scale)?;
            place(base, f, scale, x + (m.w - b.w) / 2.0, y, span, out)?;
            let sy = y + b.desc + 0.06 * scale + s.asc;
            place(sub, f, scale * SCRIPT_SCALE, x + (m.w - s.w) / 2.0, sy, span, out)?;
        }
        Node::Delim { open, body, close } => {
            let b = measure(body, f, scale)?;
            let mut pen = x;
            if let Some(ch) = open {
                let g = delim_scale(f, *ch, scale, b.asc + b.desc)?;
                out.glyphs.push(Glyph { ch: *ch, x: pen, y, scale: g, span: (span.0, span.0.saturating_add(1).min(span.1)), italic: false });
                pen += f.adv(*ch, g)?;
            }
            place(body, f, scale, pen, y, span, out)?;
            pen += b.w;
            if let Some(ch) = close {
                let g = delim_scale(f, *ch, scale, b.asc + b.desc)?;
                out.glyphs.push(Glyph { ch: *ch, x: pen, y, scale: g, span: (span.1.saturating_sub(1).max(span.0), span.1), italic: false });
            }
        }
    }
    Some(())
}

// ---- parsing the transcript into a layout tree ----

struct Parser {
    s: Vec<char>,
    at: usize,
    depth: usize,
}

fn run(chars: &[char]) -> Node {
    Node::Run(chars.to_vec())
}

fn run_str(s: &str) -> Node {
    Node::Run(s.chars().collect())
}

fn superscript_digit(c: char) -> Option<char> {
    Some(match c {
        '⁰' => '0',
        '¹' => '1',
        '²' => '2',
        '³' => '3',
        '⁴' => '4',
        '⁵' => '5',
        '⁶' => '6',
        '⁷' => '7',
        '⁸' => '8',
        '⁹' => '9',
        _ => return None,
    })
}

fn subscript_digit(c: char) -> Option<char> {
    Some(match c {
        '₀' => '0',
        '₁' => '1',
        '₂' => '2',
        '₃' => '3',
        '₄' => '4',
        '₅' => '5',
        '₆' => '6',
        '₇' => '7',
        '₈' => '8',
        '₉' => '9',
        _ => return None,
    })
}

/// Whether a factor's head is one maximal-munch word of two or more
/// letters, as `xx` is. The checker reads such a word letter by letter
/// (`(x+1)/xx` divides by the first `x` only), and a postfix on the word
/// binds to its last letter there (`x·x²`), so a word head must never be
/// taken as one checker factor: not under a bar, not under a script, and
/// not as a bare radical's body. Explicit groups (delimiters, braced
/// stretches, function calls) are not word heads.
fn bare_word(node: &Node) -> bool {
    match peel(node) {
        Node::Run(chars) => chars.len() > 1 && chars.iter().all(|c| c.is_ascii_alphabetic()),
        Node::Script { base, .. } => bare_word(base),
        Node::Seq(items) => {
            // A function call (`sin(x)`, `log_2(x)`) is one factor already.
            let func_call = items.len() == 2 && matches!(items[1].cls, Cls::Ord) && matches!(peel(&items[1].node), Node::Delim { open: Some('('), .. });
            if func_call {
                return false;
            }
            // A tight postfix (`xy!`) heads with its base item.
            if items.len() >= 2 && matches!(items.last().map(|i| &i.cls), Some(Cls::Tight)) {
                return bare_word(&items[0].node);
            }
            matches!(items.as_slice(), [only] if bare_word(&only.node))
        }
        Node::Under { base, .. } => bare_word(base),
        Node::Frac(..) | Node::Sqrt { .. } | Node::Delim { .. } => false,
        Node::Span(..) => unreachable!("peeled above"),
    }
}

/// The digits of a node that is digits alone, as either half of `2 1` is.
fn whole_number(node: &Node) -> Option<&[char]> {
    match peel(node) {
        Node::Run(chars) if chars.iter().all(char::is_ascii_digit) => Some(chars),
        _ => None,
    }
}

/// Whether digits after a gap and over `under` go on with the number before
/// the gap (`10 000/4`) rather than start the fraction of a mixed one. A
/// mixed number has less over the bar than under it.
fn thousands(digits: &[char], under: &[char]) -> bool {
    let under: Vec<char> =
        under.iter().skip_while(|c| c.is_whitespace()).take_while(|c| c.is_ascii_digit()).copied().collect();
    digits.len() == 3 && (digits[0] == '0' || under.len() < 3 || under.len() == 3 && digits >= under.as_slice())
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.at).copied()
    }

    fn peek_at(&self, k: usize) -> Option<char> {
        self.s.get(self.at + k).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += 1;
        Some(c)
    }

    fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(c) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t')) {
            self.at += 1;
        }
    }

    fn starts(&self, word: &str) -> bool {
        for (at, w) in (self.at..).zip(word.chars()) {
            if self.s.get(at) != Some(&w) {
                return false;
            }
        }
        true
    }

    fn word(&mut self) -> String {
        let mut w = String::new();
        while let Some(c) = self.peek() {
            if c.is_ascii_alphabetic() {
                w.push(c);
                self.at += 1;
            } else {
                break;
            }
        }
        w
    }

    /// Whether the next thing stops a sequence: the end, a listed bracket,
    /// or a `\right` closing a `\left` group.
    fn stopped(&self, stops: &[char]) -> bool {
        match self.peek() {
            None => true,
            Some(c) => stops.contains(&c) || (c == '\\' && self.starts("\\right")),
        }
    }

    fn enter(&mut self) -> Option<()> {
        self.depth += 1;
        (self.depth <= MAX_DEPTH).then_some(())
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    /// One run of items until a stop. Fractions stack the factors since the
    /// last operator over the next factor, which is how the checker reads
    /// `2x/3`, `1/2x` and `(x^2-1)/(x-1)`. A `lim`, derivative or big
    /// operator stops the pop: the checker scopes those over the whole
    /// following stretch, so the fraction belongs to their body.
    fn parse_seq(&mut self, stops: &[char]) -> Option<Node> {
        self.enter()?;
        let out = self.seq(stops);
        self.leave();
        out
    }

    fn seq(&mut self, stops: &[char]) -> Option<Node> {
        let mut items: Vec<Item> = Vec::new();
        let mut operand = true;
        loop {
            self.space();
            if self.stopped(stops) {
                break;
            }
            let tok_start = self.at;
            let c = self.peek()?;
            // Operators written as commands bind between factors.
            if c == '\\' {
                if let Some((node, cls)) = self.command_op()? {
                    items.push(Item { node: Node::Span(Box::new(node), (tok_start, self.at)), cls });
                    operand = matches!(cls, Cls::Bin | Cls::Rel);
                    continue;
                }
            }
            if operand {
                if matches!(c, '×' | '*' | '·' | '÷') {
                    return None;
                }
                if c == '+' {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("+")), (tok_start, self.at)), cls: Cls::Tight });
                    continue;
                }
                if matches!(c, '-' | '−' | '–') {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("−")), (tok_start, self.at)), cls: Cls::Tight });
                    continue;
                }
                if self.relation().is_some() {
                    return None;
                }
            } else if let Some(rel) = self.relation() {
                items.push(Item { node: Node::Span(Box::new(run_str(rel)), (tok_start, self.at)), cls: Cls::Rel });
                operand = true;
                continue;
            }
            match c {
                '+' if !operand => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("+")), (tok_start, self.at)), cls: Cls::Bin });
                    operand = true;
                }
                '-' | '−' | '–' if !operand => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("−")), (tok_start, self.at)), cls: Cls::Bin });
                    operand = true;
                }
                '×' | '*' => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("×")), (tok_start, self.at)), cls: Cls::Bin });
                    operand = true;
                }
                '·' => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("·")), (tok_start, self.at)), cls: Cls::Bin });
                    operand = true;
                }
                '÷' => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str("÷")), (tok_start, self.at)), cls: Cls::Bin });
                    operand = true;
                }
                '/' if !operand => {
                    let slash_start = self.at;
                    self.at += 1;
                    let mut num = Vec::new();
                    // Units pop with their number, as the unit lane reads
                    // `60 km/h` as (60 km)/h. Prefix and big operators stop
                    // the pop, so their body keeps the fraction.
                    while matches!(items.last().map(|i| &i.cls), Some(Cls::Ord | Cls::Tight | Cls::Unit)) {
                        let it = items.pop()?;
                        // `2 1/2` is a mixed number: the 2 stays outside.
                        let whole = whole_number(&it.node).is_some_and(|digits| !thousands(digits, &self.s[self.at..]))
                            && items.last().is_some_and(|i| whole_number(&i.node).is_some());
                        let tight = it.cls == Cls::Tight;
                        num.push(it);
                        if tight || whole {
                            break;
                        }
                    }
                    if num.is_empty() {
                        return None;
                    }
                    num.reverse();
                    // A word just before a popped argument group
                    // (`foo(x)/2`) would be left outside the bar while
                    // its argument goes over it, reading `foo(x/2)`.
                    // Refuse. A prose word before an ordinary numerator
                    // (`sequence 1/n`) is fine: the bar starts after it.
                    if matches!(items.last().map(|i| &i.cls), Some(Cls::Text))
                        && matches!(num.first().map(|i| peel(&i.node)), Some(Node::Delim { open: Some('('), .. }))
                    {
                        return None;
                    }
                    // The denominator is exactly one checker factor, with
                    // its optional sign (`1/-2`, `1/-x`): an implicit
                    // product after it stays outside the bar, as the
                    // checker reads `1/2x`. A word head (`/xx`), a scope
                    // operator, or a letter whose `(...)` is its argument
                    // (`/f(x)`, `/C(6,2)`) is not one such factor. The
                    // checker's own `x` and `e` are the exceptions: there
                    // a following group is an implicit product.
                    self.space();
                    let sign_start = self.at;
                    let sign = match self.peek() {
                        Some('+') => {
                            self.at += 1;
                            Some(Node::Span(Box::new(run_str("+")), (sign_start, self.at)))
                        }
                        Some('-' | '−' | '–') => {
                            self.at += 1;
                            Some(Node::Span(Box::new(run_str("−")), (sign_start, self.at)))
                        }
                        _ => None,
                    };
                    let (den, den_cls) = self.factor()?;
                    if matches!(den_cls, Cls::Prefix | Cls::Big) {
                        return None;
                    }
                    if den_cls != Cls::Unit && bare_word(&den) {
                        return None;
                    }
                    if matches!(peel(&den), Node::Run(chars) if chars.len() == 1 && chars[0].is_ascii_alphabetic() && chars[0] != 'x' && chars[0] != 'e') && self.peek() == Some('(') {
                        return None;
                    }
                    let den = match sign {
                        Some(s) => Node::Seq(vec![Item { node: s, cls: Cls::Tight }, Item { node: den, cls: Cls::Ord }]),
                        None => den,
                    };
                    items.push(Item {
                        node: Node::Span(
                            Box::new(Node::Frac(Box::new(Node::Seq(num)), Box::new(den))),
                            (slash_start, slash_start + 1),
                        ),
                        cls: Cls::Ord,
                    });
                    operand = false;
                }
                ',' | ';' => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run(&[c])), (tok_start, self.at)), cls: Cls::Punct });
                    operand = true;
                }
                ':' => {
                    self.at += 1;
                    items.push(Item { node: Node::Span(Box::new(run_str(":")), (tok_start, self.at)), cls: Cls::Punct });
                    operand = true;
                }
                ')' | ']' | '}' => return None,
                _ => {
                    let (node, cls) = self.factor()?;
                    items.push(Item { node, cls });
                    operand = false;
                }
            }
        }
        if items.is_empty() {
            return None;
        }
        Some(Node::Seq(items))
    }

    /// A relation at the cursor, in any spelling the transcripts use.
    fn relation(&mut self) -> Option<&'static str> {
        let two = match (self.peek()?, self.peek_at(1)) {
            ('<', Some('=')) => Some("≤"),
            ('>', Some('=')) => Some("≥"),
            ('!', Some('=')) => Some("≠"),
            ('-', Some('>')) => Some("→"),
            (':', Some('=')) => Some(":="),
            _ => None,
        };
        if let Some(r) = two {
            self.at += 2;
            return Some(r);
        }
        Some(match self.peek()? {
            '=' => {
                self.at += 1;
                "="
            }
            '<' => {
                self.at += 1;
                "<"
            }
            '>' => {
                self.at += 1;
                ">"
            }
            '≤' => {
                self.at += 1;
                "≤"
            }
            '≥' => {
                self.at += 1;
                "≥"
            }
            '≠' => {
                self.at += 1;
                "≠"
            }
            '→' => {
                self.at += 1;
                "→"
            }
            _ => return None,
        })
    }

    /// `\cdot`, `\times` and friends between factors, or None to let the
    /// factor parser treat the command as a primary.
    fn command_op(&mut self) -> Option<Option<(Node, Cls)>> {
        let save = self.at;
        self.at += 1;
        let name = self.word();
        let out = match name.as_str() {
            "cdot" => Some((run_str("·"), Cls::Bin)),
            "times" => Some((run_str("×"), Cls::Bin)),
            "div" => Some((run_str("÷"), Cls::Bin)),
            "le" | "leq" => Some((run_str("≤"), Cls::Rel)),
            "ge" | "geq" => Some((run_str("≥"), Cls::Rel)),
            "ne" | "neq" => Some((run_str("≠"), Cls::Rel)),
            _ => None,
        };
        if out.is_none() {
            self.at = save;
        }
        Some(out)
    }

    /// One factor with its powers, scripts, primes and tight postfix marks.
    fn factor(&mut self) -> Option<(Node, Cls)> {
        self.enter()?;
        let out = self.factor_inner();
        self.leave();
        out
    }

    fn factor_inner(&mut self) -> Option<(Node, Cls)> {
        // A derivative operator scopes over the whole following stretch,
        // like `lim`: it is a prefix, never part of a numerator.
        if let Some(node) = self.derivative().or_else(|| self.frac_derivative()) {
            return self.postfix(node, Cls::Prefix);
        }
        let (node, cls) = self.primary()?;
        self.postfix(node, cls)
    }

    fn postfix(&mut self, mut base: Node, cls: Cls) -> Option<(Node, Cls)> {
        loop {
            let save = self.at;
            self.space();
            let Some(c) = self.peek() else { break };
            // A postfix binds to the last letter of a word, not to the
            // whole word (`xx^2` is `x·x²` to the checker), so a word
            // head takes no postfix here. Units are the exception: `cm^2`
            // is the squared unit. Function calls already carry their
            // scripts inside `function`.
            let is_postfix = matches!(c, '^' | '_' | '\'' | '′' | '%' | '°')
                || superscript_digit(c).is_some()
                || subscript_digit(c).is_some()
                || (c == '!' && self.peek_at(1) != Some('='));
            if is_postfix && cls != Cls::Unit && bare_word(&base) {
                return None;
            }
            match c {
                '^' => {
                    // A second superscript on one base is a stack the
                    // checker refuses (`x^2^3`); refuse the layout too.
                    if matches!(peel(&base), Node::Script { sup: Some(_), .. }) {
                        return None;
                    }
                    self.at += 1;
                    let sup_start = self.at;
                    let sup = Node::Span(Box::new(self.script(ScriptKind::Sup)?), (sup_start, self.at));
                    base = match base {
                        Node::Script { base: b, sup: None, sub } => Node::Script { base: b, sup: Some(Box::new(sup)), sub },
                        other => Node::Script { base: Box::new(other), sup: Some(Box::new(sup)), sub: None },
                    };
                }
                '_' => {
                    if matches!(peel(&base), Node::Script { sub: Some(_), .. }) {
                        return None;
                    }
                    self.at += 1;
                    let sub_start = self.at;
                    let sub = Node::Span(Box::new(self.script(ScriptKind::Sub)?), (sub_start, self.at));
                    base = match base {
                        Node::Script { base: b, sup, sub: None } => Node::Script { base: b, sup, sub: Some(Box::new(sub)) },
                        other => Node::Script { base: Box::new(other), sup: None, sub: Some(Box::new(sub)) },
                    };
                }
                '\'' | '′' => {
                    let p_start = self.at;
                    let mut primes = Vec::new();
                    while matches!(self.peek(), Some('\'' | '′')) {
                        primes.push('′');
                        self.at += 1;
                    }
                    base = Node::Script { base: Box::new(base), sup: Some(Box::new(Node::Span(Box::new(run(&primes)), (p_start, self.at)))), sub: None };
                }
                '%' | '°' => {
                    let p_start = self.at;
                    let c = self.bump()?;
                    base = Node::Seq(vec![
                        Item { node: base, cls: Cls::Ord },
                        Item { node: Node::Span(Box::new(run(&[c])), (p_start, self.at)), cls: Cls::Tight },
                    ]);
                }
                // A factorial mark, unless it begins `!=`.
                '!' if self.peek_at(1) != Some('=') => {
                    let p_start = self.at;
                    self.at += 1;
                    base = Node::Seq(vec![
                        Item { node: base, cls: Cls::Ord },
                        Item { node: Node::Span(Box::new(run_str("!")), (p_start, self.at)), cls: Cls::Tight },
                    ]);
                }
                c if superscript_digit(c).is_some() => {
                    if matches!(peel(&base), Node::Script { sup: Some(_), .. }) {
                        return None;
                    }
                    let d_start = self.at;
                    let mut digits = Vec::new();
                    while let Some(d) = self.peek().and_then(superscript_digit) {
                        digits.push(d);
                        self.at += 1;
                    }
                    let sup_node = Node::Span(Box::new(run(&digits)), (d_start, self.at));
                    base = match base {
                        Node::Script { base: b, sup: None, sub } => Node::Script { base: b, sup: Some(Box::new(sup_node)), sub },
                        other => Node::Script { base: Box::new(other), sup: Some(Box::new(sup_node)), sub: None },
                    };
                }
                c if subscript_digit(c).is_some() => {
                    if matches!(peel(&base), Node::Script { sub: Some(_), .. }) {
                        return None;
                    }
                    let d_start = self.at;
                    let mut digits = Vec::new();
                    while let Some(d) = self.peek().and_then(subscript_digit) {
                        digits.push(d);
                        self.at += 1;
                    }
                    // As for ASCII `x_12`: an unbraced subscript is one
                    // digit here, many only as a log base.
                    if digits.len() > 1 {
                        return None;
                    }
                    let sub_node = Node::Span(Box::new(run(&digits)), (d_start, self.at));
                    base = match base {
                        Node::Script { base: b, sup, sub: None } => Node::Script { base: b, sup, sub: Some(Box::new(sub_node)) },
                        other => Node::Script { base: Box::new(other), sup: None, sub: Some(Box::new(sub_node)) },
                    };
                }
                _ => {
                    self.at = save;
                    break;
                }
            }
        }
        Some((base, cls))
    }

    /// `d/dx`, `dy/dx` and friends as one small stacked fraction, the way
    /// they are written. Only the exact `d…/d…` shape counts, with the
    /// parenthesised `(d/dx)` spelling the checker also admits.
    fn derivative(&mut self) -> Option<Node> {
        if self.starts("(d/dx)") {
            self.at += 6;
            return Some(Node::Frac(Box::new(run_str("d")), Box::new(run_str("dx"))));
        }
        if self.peek() != Some('d') {
            return None;
        }
        let mut at = self.at + 1;
        let mut num = vec!['d'];
        if matches!(self.s.get(at), Some(c) if c.is_ascii_alphabetic()) && self.s.get(at + 1) == Some(&'/') {
            num.push(self.s[at]);
            at += 1;
        }
        if self.s.get(at) != Some(&'/') || self.s.get(at + 1) != Some(&'d') {
            return None;
        }
        let var = *self.s.get(at + 2)?;
        if !var.is_ascii_alphabetic() || self.s.get(at + 3).is_some_and(|c| c.is_ascii_alphanumeric()) {
            return None;
        }
        self.at = at + 3;
        Some(Node::Frac(Box::new(run(&num)), Box::new(run_str(&format!("d{var}")))))
    }

    /// `\frac{d}{dx}` as the same small stacked fraction. Only that exact
    /// shape counts, and only at a derivative boundary, as the checker
    /// admits it; anything else leaves the cursor untouched.
    fn frac_derivative(&mut self) -> Option<Node> {
        if !self.starts("\\frac") {
            return None;
        }
        let save = self.at;
        let attempt = (|| -> Option<Node> {
            self.at += 5;
            if self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
                return None;
            }
            self.space();
            let braced = self.eat('{');
            if self.bump()? != 'd' {
                return None;
            }
            if braced && !self.eat('}') {
                return None;
            }
            self.space();
            let braced = self.eat('{');
            if self.bump()? != 'd' {
                return None;
            }
            let var = self.bump()?;
            if !var.is_ascii_alphabetic() {
                return None;
            }
            if braced && !self.eat('}') {
                return None;
            }
            let boundary = match self.peek() {
                None => true,
                Some(c) => c.is_whitespace() || "([{=".contains(c),
            };
            boundary.then(|| Node::Frac(Box::new(run_str("d")), Box::new(run_str(&format!("d{var}")))))
        })();
        if attempt.is_none() {
            self.at = save;
        }
        attempt
    }

    /// What a `^` or `_` binds: a braced or parenthesised stretch, a signed
    /// or plain number, one letter, a symbol, or one primary. An unbraced
    /// number binds exactly as the checker's exponent does: a letter, `(`
    /// or `^` touching it makes the checker refuse (`2^3x`), so the layout
    /// refuses too instead of showing `(2³)·x`. A multi-digit unbraced
    /// subscript (`x_12`) is likewise refused; `log_10` keeps its base.
    fn script(&mut self, kind: ScriptKind) -> Option<Node> {
        self.space();
        match self.peek()? {
            '{' => {
                self.at += 1;
                let body = self.parse_seq(&['}'])?;
                if !self.eat('}') {
                    return None;
                }
                Some(body)
            }
            '(' => {
                self.at += 1;
                let body = self.parse_seq(&[')'])?;
                if !self.eat(')') {
                    return None;
                }
                Some(body)
            }
            '+' => {
                self.at += 1;
                let node = self.script_term(kind)?;
                Some(Node::Seq(vec![Item { node: run_str("+"), cls: Cls::Tight }, Item { node, cls: Cls::Ord }]))
            }
            '-' | '−' | '–' => {
                self.at += 1;
                let node = self.script_term(kind)?;
                Some(Node::Seq(vec![Item { node: run_str("−"), cls: Cls::Tight }, Item { node, cls: Cls::Ord }]))
            }
            _ => self.script_term(kind),
        }
    }

    /// One unbraced script token, refused wherever the checker refuses its
    /// binding.
    fn script_term(&mut self, kind: ScriptKind) -> Option<Node> {
        let bare_word = self.peek().is_some_and(|c| c.is_alphabetic() || c == 'π' || c == '∞');
        let (node, number) = self.script_token()?;
        self.check_script(kind, &number)?;
        // The checker refuses a digit right after an unbraced letter or π
        // exponent (`e^x2`), so no grouping is drawn for it either.
        let digit_next = self.peek().is_some_and(|c| c.is_ascii_digit() || c == '.' || superscript_digit(c).is_some());
        if bare_word && kind == ScriptKind::Sup && digit_next {
            return None;
        }
        Some(node)
    }

    /// The checker-side binding check on one unbraced number script.
    fn check_script(&self, kind: ScriptKind, number: &Option<String>) -> Option<()> {
        let Some(text) = number.as_ref() else { return Some(()) };
        match kind {
            ScriptKind::Sup => match self.peek() {
                Some(c) if c.is_alphabetic() || matches!(c, '(' | '^' | '.') => None,
                _ => Some(()),
            },
            ScriptKind::Sub => {
                let digits = text.chars().filter(|c| c.is_ascii_digit()).count();
                (digits <= 1).then_some(())
            }
            ScriptKind::LogSub => Some(()),
        }
    }

    /// One script token with its number text when it is a number, so the
    /// caller can apply the checker's binding rules.
    fn script_token(&mut self) -> Option<(Node, Option<String>)> {
        match self.peek()? {
            c if c.is_ascii_digit() || c == '.' => {
                let n = self.number()?;
                Some((run_str(&n), Some(n)))
            }
            c if superscript_digit(c).is_some() || subscript_digit(c).is_some() => {
                let mut digits = Vec::new();
                while let Some(c) = self.peek() {
                    match superscript_digit(c).or_else(|| subscript_digit(c)) {
                        Some(d) => {
                            digits.push(d);
                            self.at += 1;
                        }
                        None => break,
                    }
                }
                let text: String = digits.iter().collect();
                Some((run(&digits), Some(text)))
            }
            'π' => {
                self.at += 1;
                Some((run_str("π"), None))
            }
            '∞' => {
                self.at += 1;
                Some((run_str("∞"), None))
            }
            c if c.is_ascii_alphabetic() => {
                let w = self.word();
                match w.as_str() {
                    "pi" => Some((run_str("π"), None)),
                    "inf" | "infinity" => Some((run_str("∞"), None)),
                    _ if w.chars().count() == 1 => Some((run_str(&w), None)),
                    _ => None,
                }
            }
            _ => {
                let (node, _) = self.primary()?;
                Some((node, None))
            }
        }
    }

    /// Digits with at most one dot, as the checker reads a number.
    fn number(&mut self) -> Option<String> {
        let mut out = String::new();
        let mut dot = false;
        let mut digits = 0;
        let mut after_dot = 0;
        while let Some(c) = self.peek() {
            match c {
                '0'..='9' => {
                    out.push(c);
                    digits += 1;
                    if dot {
                        after_dot += 1;
                    }
                    self.at += 1;
                }
                '.' if !dot => {
                    dot = true;
                    out.push(c);
                    self.at += 1;
                }
                _ => break,
            }
        }
        if digits == 0 || (dot && after_dot == 0) {
            None
        } else {
            Some(out)
        }
    }

    /// A bracketed stretch with its delimiters sized to the inside. A
    /// `\left…\right` pair counts, and its close may be the bare bracket.
    fn delimited(&mut self, open: char, close: char) -> Option<Node> {
        self.at += 1;
        let body = self.parse_seq(&[close])?;
        if self.starts("\\right") {
            self.at += "\\right".chars().count();
            self.space();
        }
        if !self.eat(close) {
            return None;
        }
        Some(Node::Delim { open: Some(open), body: Box::new(body), close: Some(close) })
    }

    /// The `√` after any index, over a group or one factor.
    fn radical(&mut self, index: Option<Node>) -> Option<Node> {
        self.enter()?;
        let out = self.radical_inner(index);
        self.leave();
        out
    }

    fn radical_inner(&mut self, index: Option<Node>) -> Option<Node> {
        self.space();
        let body = match self.peek()? {
            '(' => {
                self.at += 1;
                let body = self.parse_seq(&[')'])?;
                if !self.eat(')') {
                    return None;
                }
                body
            }
            '{' => {
                self.at += 1;
                let body = self.parse_seq(&['}'])?;
                if !self.eat('}') {
                    return None;
                }
                body
            }
            '[' => {
                let Node::Delim { body, .. } = self.delimited('[', ']')? else { return None };
                *body
            }
            _ => {
                let (node, _) = self.factor()?;
                // `√xy` would read as √(xy) over one maximal-munch word,
                // and `√xy^2` as √(xy²) over a word with its postfix; the
                // checker abstains on a bare root, so keep the ink.
                if bare_word(&node) {
                    return None;
                }
                node
            }
        };
        Some(Node::Sqrt { body: Box::new(body), index: index.map(Box::new) })
    }

    /// A bracketed root index, as in `sqrt[3](x)` or `√[3](x)`.
    fn root_index(&mut self) -> Option<Option<Node>> {
        let save = self.at;
        self.space();
        if !self.eat('[') {
            self.at = save;
            return Some(None);
        }
        let index = self.parse_seq(&[']'])?;
        if !self.eat(']') {
            return None;
        }
        Some(Some(index))
    }

    /// The inverse-trig marker after `sin`, `cos` or `tan`, exactly as
    /// the checker reads it: `^-1`, `^(-1)` or `⁻¹`, directly after the
    /// name (a space before it, as in the checker, is allowed).
    fn inverse_marker(&mut self) -> bool {
        let rest = &self.s[self.at..];
        let width = if rest.starts_with(&['⁻', '¹']) {
            2
        } else if rest.starts_with(&['^', '-', '1']) || rest.starts_with(&['^', '−', '1']) {
            3
        } else if rest.starts_with(&['^', '(', '-', '1', ')']) || rest.starts_with(&['^', '(', '−', '1', ')']) {
            5
        } else {
            return false;
        };
        self.at += width;
        true
    }

    /// A function name with its argument group, when one follows directly.
    fn function(&mut self, name: &str, cls: Cls) -> Option<(Node, Cls)> {
        let name_len = name.chars().count();
        let name_start = self.at.saturating_sub(name_len);
        let mut node = Node::Span(Box::new(run_str(name)), (name_start, self.at));
        let save = self.at;
        self.space();
        if matches!(name, "sin" | "cos" | "tan") && self.inverse_marker() {
            // Only the inverse reading, and only with its `(...)`
            // argument, exactly where the checker reads it so.
            let inv_span = (save, self.at);
            self.space();
            if self.peek() != Some('(') {
                return None;
            }
            node = Node::Script { base: Box::new(node), sup: Some(Box::new(Node::Span(Box::new(run_str("−1")), inv_span))), sub: None };
        } else if self.peek() == Some('^') && name != "log" {
            if matches!(name, "asin" | "acos" | "atan" | "arcsin" | "arccos" | "arctan") {
                return None;
            }
            // `^-1` on any other name is not the checker's inverse
            // marker; the parenthesised spelling would otherwise slip
            // through `script` as a plain superscript.
            if !matches!(name, "sin" | "cos" | "tan") {
                let at = self.at;
                if self.inverse_marker() {
                    return None;
                }
                self.at = at;
            }
            self.at += 1;
            let sup_start = self.at;
            let sup = Node::Span(Box::new(self.script(ScriptKind::Sup)?), (sup_start, self.at));
            node = Node::Script { base: Box::new(node), sup: Some(Box::new(sup)), sub: None };
        } else if self.peek() == Some('_') && name == "log" {
            self.at += 1;
            let sub_start = self.at;
            let sub = Node::Span(Box::new(self.script(ScriptKind::LogSub)?), (sub_start, self.at));
            node = Node::Script { base: Box::new(node), sup: None, sub: Some(Box::new(sub)) };
        } else {
            self.at = save;
        }
        self.space();
        if self.peek() == Some('(') {
            let (arg, _) = self.primary()?;
            node = Node::Seq(vec![Item { node, cls: Cls::Ord }, Item { node: arg, cls: Cls::Ord }]);
        }
        Some((node, cls))
    }

    fn primary(&mut self) -> Option<(Node, Cls)> {
        self.enter()?;
        self.space();
        let start = self.at;
        let out = self.primary_inner().map(|(node, cls)| {
            let node = if matches!(peel(&node), Node::Run(_) | Node::Delim { .. } | Node::Sqrt { .. }) && !matches!(node, Node::Span(..)) {
                Node::Span(Box::new(node), (start, self.at))
            } else {
                node
            };
            (node, cls)
        });
        self.leave();
        out
    }

    fn primary_inner(&mut self) -> Option<(Node, Cls)> {
        self.space();
        match self.peek()? {
            '(' => Some((self.delimited('(', ')')?, Cls::Ord)),
            '[' => Some((self.delimited('[', ']')?, Cls::Ord)),
            '{' => {
                // Standalone braces are set braces, as in `{1, 2}`: drawn,
                // never dropped. Braces that are only grouping syntax are
                // consumed by `script` and `tex_arg`, not here.
                self.at += 1;
                let body = self.parse_seq(&['}'])?;
                if !self.eat('}') {
                    return None;
                }
                Some((Node::Delim { open: Some('{'), body: Box::new(body), close: Some('}') }, Cls::Ord))
            }
            '|' => {
                let inner = self.delimited('|', '|')?;
                Some((inner, Cls::Ord))
            }
            '√' => {
                self.at += 1;
                let index = self.root_index()?;
                Some((self.radical(index)?, Cls::Ord))
            }
            c if superscript_digit(c).is_some() => {
                // A leading superscript only belongs to a root index: ³√x.
                let mut digits = Vec::new();
                while let Some(d) = self.peek().and_then(superscript_digit) {
                    digits.push(d);
                    self.at += 1;
                }
                if self.peek() != Some('√') {
                    return None;
                }
                self.at += 1;
                Some((self.radical(Some(run(&digits)))?, Cls::Ord))
            }
            c if c.is_ascii_digit() || c == '.' => {
                let n = self.number()?;
                Some((run_str(&n), Cls::Ord))
            }
            '\\' => self.backslash(),
            'π' => {
                self.at += 1;
                Some((run_str("π"), Cls::Ord))
            }
            '∞' => {
                self.at += 1;
                Some((run_str("∞"), Cls::Ord))
            }
            '∫' => {
                self.at += 1;
                Some((run_str("∫"), Cls::Big))
            }
            '∑' => {
                self.at += 1;
                Some((run_str("∑"), Cls::Big))
            }
            c if c.is_ascii_alphabetic() => {
                let w = self.word();
                self.named(&w)
            }
            c if c.is_alphabetic() => {
                self.at += 1;
                Some((run(&[c]), Cls::Ord))
            }
            _ => None,
        }
    }

    /// A word in a transcript: a function, a symbol, a unit, one variable,
    /// or a stretch of upright text (the claims spelled out in words).
    fn named(&mut self, w: &str) -> Option<(Node, Cls)> {
        match w {
            "sin" | "cos" | "tan" | "sec" | "csc" | "cot" | "ln" | "exp" | "log" | "asin" | "acos" | "atan" | "arcsin" | "arccos" | "arctan" => self.function(w, Cls::Ord),
            "sqrt" => {
                let index = self.root_index()?;
                self.space();
                match self.peek()? {
                    '(' | '{' => {
                        let close = if self.peek() == Some('(') { ')' } else { '}' };
                        self.at += 1;
                        let body = self.parse_seq(&[close])?;
                        if !self.eat(close) {
                            return None;
                        }
                        Some((Node::Sqrt { body: Box::new(body), index: index.map(Box::new) }, Cls::Ord))
                    }
                    _ => None,
                }
            }
            "abs" => {
                self.space();
                if !self.eat('(') {
                    return None;
                }
                let body = self.parse_seq(&[')'])?;
                if !self.eat(')') {
                    return None;
                }
                Some((Node::Delim { open: Some('|'), body: Box::new(body), close: Some('|') }, Cls::Ord))
            }
            "int" => Some((run_str("∫"), Cls::Big)),
            "sum" => Some((run_str("∑"), Cls::Big)),
            "lim" => {
                let mut node = run_str("lim");
                let save = self.at;
                self.space();
                if self.eat('_') {
                    let sub = self.script(ScriptKind::Sub)?;
                    node = Node::Under { base: Box::new(node), sub: Box::new(sub) };
                } else {
                    self.at = save;
                }
                // The checker scopes `lim` over the whole following claim,
                // so a fraction after it is its body, never its numerator.
                Some((node, Cls::Prefix))
            }
            "pi" => Some((run_str("π"), Cls::Ord)),
            "inf" | "infinity" => Some((run_str("∞"), Cls::Ord)),
            "deg" | "degree" | "degrees" => Some((run_str("°"), Cls::Tight)),
            "rad" | "radian" | "radians" => Some((run_str("rad"), Cls::Unit)),
            "cm" | "mm" | "km" | "dm" | "nm" | "ms" | "kg" | "mg" | "ml" | "min" | "hz" | "khz" | "mhz" | "pa" | "kpa" | "mpa" | "kj" | "kw" => Some((run_str(w), Cls::Unit)),
            _ if w.chars().count() == 1 => Some((run_str(w), Cls::Ord)),
            _ => Some((run_str(w), Cls::Text)),
        }
    }

    /// One `\command` primary. Operators were already taken by the sequence;
    /// what remains is fractions, roots, symbols and big operators.
    fn backslash(&mut self) -> Option<(Node, Cls)> {
        self.at += 1;
        let name = self.word();
        match name.as_str() {
            "frac" | "dfrac" | "tfrac" => {
                let num = self.tex_arg()?;
                let den = self.tex_arg()?;
                Some((Node::Frac(Box::new(num), Box::new(den)), Cls::Ord))
            }
            "sqrt" => {
                let index = self.root_index()?;
                let body = self.tex_arg()?;
                Some((Node::Sqrt { body: Box::new(body), index: index.map(Box::new) }, Cls::Ord))
            }
            "pi" => Some((run_str("π"), Cls::Ord)),
            "infty" => Some((run_str("∞"), Cls::Ord)),
            "int" => Some((run_str("∫"), Cls::Big)),
            "sum" => Some((run_str("∑"), Cls::Big)),
            "lim" => self.named("lim"),
            "sin" | "cos" | "tan" | "sec" | "csc" | "cot" | "ln" | "exp" | "log" | "asin" | "acos" | "atan" | "arcsin" | "arccos" | "arctan" => self.function(&name, Cls::Ord),
            "left" => {
                self.space();
                if self.peek() == Some('\\') && self.peek_at(1) == Some('{') {
                    self.at += 1;
                }
                match self.peek()? {
                    '(' => Some((self.delimited('(', ')')?, Cls::Ord)),
                    '[' => Some((self.delimited('[', ']')?, Cls::Ord)),
                    '|' => Some((self.delimited('|', '|')?, Cls::Ord)),
                    '{' => {
                        self.bump();
                        let body = self.parse_seq(&['}'])?;
                        if self.starts("\\right") {
                            self.at += "\\right".chars().count();
                            self.space();
                        }
                        if self.peek() == Some('\\') && self.peek_at(1) == Some('}') {
                            self.at += 1;
                        }
                        if !self.eat('}') {
                            return None;
                        }
                        Some((Node::Delim { open: Some('{'), body: Box::new(body), close: Some('}') }, Cls::Ord))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// A command argument: a braced stretch or one written token.
    fn tex_arg(&mut self) -> Option<Node> {
        self.space();
        let start = self.at;
        match self.peek()? {
            '{' => {
                self.at += 1;
                let body = self.parse_seq(&['}'])?;
                if !self.eat('}') {
                    return None;
                }
                Some(body)
            }
            c if c.is_ascii_digit() || c == '.' => {
                let n = self.number()?;
                Some(Node::Span(Box::new(run_str(&n)), (start, self.at)))
            }
            'π' => {
                self.at += 1;
                Some(Node::Span(Box::new(run_str("π")), (start, self.at)))
            }
            c if c.is_ascii_alphabetic() => {
                let w = self.word();
                match w.as_str() {
                    "pi" => Some(Node::Span(Box::new(run_str("π")), (start, self.at))),
                    "inf" | "infinity" => Some(Node::Span(Box::new(run_str("∞")), (start, self.at))),
                    _ if w.chars().count() == 1 => Some(Node::Span(Box::new(run_str(&w)), (start, self.at))),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lay(text: &str) -> Layout {
        let t = Text::default();
        layout(text, &t).unwrap_or_else(|| panic!("{text:?} should lay out"))
    }

    fn chars(l: &Layout) -> String {
        l.glyphs.iter().map(|g| g.ch).collect()
    }

    fn glyph(l: &Layout, ch: char) -> &Glyph {
        l.glyphs.iter().find(|g| g.ch == ch).unwrap()
    }

    #[test]
    fn numbers_and_variables_lay_out() {
        let l = lay("2x+6=14");
        assert_eq!(chars(&l), "2x+6=14");
        assert!(l.width > 0.0 && l.ascent > 0.4 && l.descent >= 0.0);
        assert_eq!(chars(&lay("1.5y")), "1.5y");
        assert_eq!(chars(&lay("−3")), "−3");
        assert_eq!(chars(&lay("-3")), "−3");
    }

    #[test]
    fn wrong_glyph_spans_stay_tight_for_delimiters_bars_and_whitespace() {
        // Parentheses carry their own single-char spans (never default 0..0).
        let l = lay("2(x+3)=14");
        let open = l.glyphs.iter().find(|g| g.ch == '(').unwrap();
        let close = l.glyphs.iter().find(|g| g.ch == ')').unwrap();
        assert_eq!(open.span, (1, 2));
        assert_eq!(close.span, (5, 6));

        // Fraction slash bar carries the `/` character span.
        let fl = lay("2x/3");
        assert_eq!(fl.rules.len(), 1);
        assert_eq!(fl.rules[0].span, (2, 3));

        // Insignificant spaces never inflate minimal_diff_spans across unchanged terms.
        let (ws, gs) = minimal_diff_spans("2x + 3 = 15", "2x+3=14");
        assert_eq!(ws, Some((10, 11)));
        assert_eq!(gs, Some((6, 7)));

        // Whitespace-only difference yields no highlight span.
        assert_eq!(minimal_diff_spans("2x + 3 = 14", "2x+3=14"), (None, None));
    }

    #[test]
    fn operators_and_relations() {
        assert_eq!(chars(&lay("a×b÷c·d")), "a×b÷c·d");
        assert_eq!(chars(&lay("a*b")), "a×b");
        assert_eq!(chars(&lay("x≤3")), "x≤3");
        assert_eq!(chars(&lay("x>=3")), "x≥3");
        assert_eq!(chars(&lay("x≠3")), "x≠3");
        assert_eq!(chars(&lay("x!=3")), "x≠3");
        assert_eq!(chars(&lay("-1<x<1")), "−1<x<1");
    }

    #[test]
    fn fractions_stack() {
        let l = lay("1/2");
        assert_eq!(l.rules.len(), 1);
        assert!(glyph(&l, '1').y < -0.2, "numerator above the axis: {:?}", glyph(&l, '1'));
        assert!(glyph(&l, '2').y > 0.1, "denominator below it: {:?}", glyph(&l, '2'));
        assert!(l.ascent > 0.5 && l.descent > 0.2);
        let l = lay("(x^2-1)/(x-1)");
        assert_eq!(l.rules.len(), 1);
        assert!(chars(&l).contains("(x−1)"), "{}", chars(&l));
        // The numerator is every factor since the last operator.
        let l = lay("2x/3+1");
        assert_eq!(l.rules.len(), 1);
        let bar = &l.rules[0];
        for ch in ['2', 'x'] {
            let g = glyph(&l, ch);
            assert!(g.y < bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "{ch} over the bar: {g:?} bar {bar:?}");
        }
        let g = glyph(&l, '3');
        assert!(g.y > bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "3 under the bar: {g:?}");
        assert_eq!(lay("1/2x").rules.len(), 1);
        assert!(lay("1/2").width < lay("(x^2-1)/(x-1)").width);
    }

    #[test]
    fn a_mixed_number_keeps_its_whole_part_off_the_bar() {
        for (text, whole) in [("x=2 1/3", '2'), ("x=-12 1/3+4", '2'), ("2 1/3 x", '2')] {
            let l = lay(text);
            assert_eq!(l.rules.len(), 1, "{text}");
            let (bar, whole) = (&l.rules[0], glyph(&l, whole));
            assert!(whole.x < bar.x1 && whole.y == 0.0, "{text}: {whole:?} bar {bar:?}");
            assert!(glyph(&l, '1').y <= 0.0 && glyph(&l, '3').y > bar.y1, "{text}");
        }
        // No gap, or one between thousands: every digit is over the bar.
        for text in ["21/3", "x=20 000/4", "2 500/3", "2 000 000/7"] {
            let l = lay(text);
            assert!(glyph(&l, '2').x >= l.rules[0].x1, "{l:?}");
        }
    }

    #[test]
    fn powers_and_subscripts() {
        let l = lay("x^2");
        assert!(glyph(&l, '2').y < glyph(&l, 'x').y - 0.2);
        assert!(glyph(&l, '2').scale < 1.0);
        let l = lay("x^(2x)");
        assert!(l.glyphs.iter().any(|g| g.ch == 'x' && g.y < 0.0), "the second x rides in the power");
        let l = lay("x_1");
        assert!(glyph(&l, '1').y > glyph(&l, 'x').y + 0.1);
        let l = lay("x_{n+1}");
        assert!(chars(&l).contains("n+1"), "{}", chars(&l));
        let l = lay("x²");
        assert!(glyph(&l, '2').y < 0.0, "written superscript stays raised");
        assert_eq!(chars(&lay("e^(2x)")), "e2x");
    }

    /// F1 witness: in `((x)/(2))^(2)` the power rides on the whole
    /// fraction (after it, raised), not on the denominator inside the
    /// bar, matching the checker's grouping of the same spelling.
    #[test]
    fn fraction_shapes_keep_their_grouping() {
        let l = lay("((x)/(2))^(2)");
        assert_eq!(l.rules.len(), 1, "one fraction bar: {l:?}");
        let bar = &l.rules[0];
        let base_y = 0.0;
        let den = l
            .glyphs
            .iter()
            .find(|g| g.ch == '2' && g.y > bar.y1 && g.x >= bar.x1 && g.x < bar.x2)
            .unwrap_or_else(|| panic!("denominator 2 under the bar: {:?}", l.glyphs));
        let _ = den;
        let raised = l
            .glyphs
            .iter()
            .find(|g| g.ch == '2' && g.y < base_y - 0.1 && g.x >= bar.x2)
            .unwrap_or_else(|| panic!("power 2 raised after the fraction: {:?}", l.glyphs));
        assert!(raised.scale < 1.0, "the power is a script: {raised:?}");
        // And the plain spelling still powers the denominator factor,
        // exactly as the checker reads `(x)/(2)^(2)`.
        let l = lay("(x)/(2)^(2)");
        assert_eq!(l.rules.len(), 1);
        let bar = &l.rules[0];
        assert!(
            l.glyphs.iter().filter(|g| g.ch == '2').all(|g| g.y > bar.y1),
            "both 2s stay under the bar in the ungrouped spelling: {:?}",
            l.glyphs
        );
        // A fraction subscript sits under the base, bar and all.
        let l = lay("x_{(1)/(2)}");
        assert_eq!(l.rules.len(), 1, "the subscript fraction bar: {l:?}");
        let bar = &l.rules[0];
        let one = glyph(&l, '1');
        assert!(one.x > glyph(&l, 'x').x && one.x >= bar.x1 && one.x < bar.x2, "1 in the subscript numerator: {one:?}");
        assert!(glyph(&l, '2').y > one.y, "2 below 1 in the subscript");
        // A fraction lower bound of an integral sits under the sign as
        // one bound, through the same parenthesized spelling.
        let l = lay("int_((1)/(2))^1 x dx");
        assert_eq!(l.rules.len(), 1, "the bound fraction bar: {l:?}");
        assert!(chars(&l).contains('∫'), "{}", chars(&l));
    }

    #[test]
    fn roots_carry_a_vinculum() {
        let l = lay("sqrt(x+1)");
        assert_eq!(l.rules.len(), 1);
        assert!(chars(&l).contains('√'), "{}", chars(&l));
        assert!(glyph(&l, 'x').x > glyph(&l, '√').x);
        let l = lay("sqrt[3](x)");
        assert!(glyph(&l, '3').scale < 0.8, "index is small: {:?}", glyph(&l, '3'));
        assert!(glyph(&l, '3').y < 0.0);
        let l = lay("³√x");
        assert!(glyph(&l, '3').y < 0.0);
        let l = lay("√(x^2)");
        assert!(l.ascent > 0.6);
    }

    #[test]
    fn brackets_and_bars_size_to_the_inside() {
        let l = lay("|x-1|=2");
        assert_eq!(chars(&l), "|x−1|=2");
        let plain = glyph(&lay("(x)"), '(').scale;
        let tall = glyph(&lay("((x^2)/(x))"), '(').scale;
        assert!(tall > plain, "taller inside, taller brackets: {plain} {tall}");
        assert_eq!(chars(&lay("[0,2]")), "[0,2]");
        assert_eq!(chars(&lay("{x}")), "{x}", "standalone braces are set braces and stay drawn");
        assert_eq!(chars(&lay("abs(x)")), "|x|");
    }

    #[test]
    fn symbols_and_words() {
        assert_eq!(chars(&lay("sin(pi/6)")), "sin(π6)");
        assert_eq!(chars(&lay("sin(π/6)")), "sin(π6)");
        assert_eq!(chars(&lay("log_10(x)")), "log10(x)");
        assert!(glyph(&lay("log_10(x)"), '1').y > 0.1, "base sits low");
        assert_eq!(chars(&lay("ln(2)")), "ln(2)");
        assert_eq!(chars(&lay("exp(x)")), "exp(x)");
        assert_eq!(chars(&lay("90°")), "90°");
        assert_eq!(chars(&lay("90 deg")), "90°");
        assert_eq!(chars(&lay("100 cm = 1 m")), "100cm=1m");
        assert_eq!(chars(&lay("x = 5 or x = 6")), "x=5orx=6");
        assert_eq!(chars(&lay("given f(x)=x^2+1")), "givenf(x)=x2+1");
    }

    #[test]
    fn calculus_shapes() {
        let l = lay("d/dx (x^2)=2x");
        assert_eq!(l.rules.len(), 1, "d/dx is one small fraction");
        assert!(glyph(&l, 'd').y < -0.1);
        let l = lay("int_0^1 x^2 dx");
        assert!(chars(&l).contains('∫'), "{}", chars(&l));
        assert!(glyph(&l, '0').y > 0.0 && glyph(&l, '1').y < 0.0, "bounds: {:?}", l.glyphs);
        let l = lay("int x^2 dx = x^3/3 + C");
        assert!(chars(&l).contains('∫'));
        let l = lay("lim_{x->1} (x^2-1)/(x-1) = 2");
        assert!(l.descent > 0.35, "the x→1 sits below lim: {:?}", l.descent);
        assert!(chars(&l).contains('→'), "{}", chars(&l));
        let l = lay("sum_{n=1}^inf 1/2^n = 1");
        assert!(chars(&l).contains('∑') && chars(&l).contains('∞'), "{}", chars(&l));
        let l = lay("f'(x)");
        assert!(glyph(&l, '′').y < 0.0, "prime rides high");
        assert_eq!(chars(&lay("x''")), "x′′");
    }

    #[test]
    fn tex_spellings() {
        let l = lay("\\frac{1}{2}=0.5");
        assert_eq!(l.rules.len(), 1);
        assert_eq!(chars(&lay("\\sqrt{9}=3")), "√9=3");
        // Glyph order is emission order; the index sits in the root's notch.
        let l = lay("\\sqrt[3]{x}");
        assert!(glyph(&l, '3').scale < 0.8, "index is small");
        assert!(glyph(&l, '√').x < glyph(&l, '3').x && glyph(&l, '3').x < glyph(&l, 'x').x, "index between root and radicand");
        assert_eq!(chars(&lay("2\\times x")), "2×x");
        assert_eq!(chars(&lay("\\pi")), "π");
        assert_eq!(lay("\\frac{d}{dx} (x^2)").rules.len(), 1);
    }

    #[test]
    fn whole_claims_lay_out() {
        for s in [
            "tangent of x^2 at x = 3 is y = 6x - 8",
            "area under x^2 from 0 to 1 = 1/3",
            "x^2 - 4x + 3 on [0, 2] has maximum 3 at x = 0",
            "sin(x) = 1/2 for 0 <= x <= 2pi",
            "sequence 1/n converges to 0",
            "power series for e^x has radius infinity",
            "1 m^2 = 10000 cm^2",
            "0.75 = 75%",
            "x + y = 3, x - y = 1",
            "lim_{x->0} sin(x)/x = 1",
            "d/dx (sin(x)) = cos(x)",
        ] {
            lay(s);
        }
    }

    #[test]
    fn what_cannot_lay_out_stays_ink() {
        let t = Text::default();
        for s in [
            "",
            "   ",
            "(x+1",
            "x+1)",
            "/2",
            "x/",
            "x^^2",
            "sqrt",
            "sqrt(x",
            "\\alpha",
            "x = = 3",
            "((x)",
            "x + * 2",
        ] {
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
    }

    // ---- agreement with the checker's own parse ----

    use crate::math::{parse as checker_parse, Expr};

    fn run_text(node: &Node) -> Option<String> {
        if let Node::Run(chars) = peel(node) {
            Some(chars.iter().collect())
        } else {
            None
        }
    }

    fn number_sexp(text: &str) -> Option<String> {
        match checker_parse(text) {
            Ok(Expr::Number(r)) => Some(format!("{}/{}", r.numer(), r.denom())),
            _ => None,
        }
    }

    /// A superscript that is one signed number, as the checker reads `x^-2`.
    fn script_number_sexp(node: &Node) -> Option<String> {
        match peel(node) {
            Node::Run(_) => run_text(node).and_then(|t| number_sexp(&t)),
            Node::Seq(items) if items.len() == 2 && matches!(items[0].cls, Cls::Tight) => {
                let sign = run_text(&items[0].node)?;
                let n = number_sexp(&run_text(&items[1].node)?)?;
                Some(match sign.as_str() {
                    "−" => format!("-{n}"),
                    _ => n,
                })
            }
            _ => None,
        }
    }

    fn func_name(node: &Node) -> Option<String> {
        const FUNCS: [&str; 9] = ["sin", "cos", "tan", "sec", "csc", "cot", "ln", "exp", "log"];
        match peel(node) {
            Node::Run(_) => {
                let t = run_text(node)?;
                match t.as_str() {
                    "arcsin" | "asin" => Some("asin".into()),
                    "arccos" | "acos" => Some("acos".into()),
                    "arctan" | "atan" => Some("atan".into()),
                    _ => FUNCS.contains(&t.as_str()).then_some(t),
                }
            }
            Node::Script { base, sup: None, sub: Some(s) } if run_text(base).as_deref() == Some("log") => Some(format!("log {}", mt_sexp(s))),
            // `sin^-1(x)` and friends, as the checker reads them.
            Node::Script { base, sup: Some(s), sub: None } if matches!(run_text(s).as_deref(), Some("−1")) => match run_text(base).as_deref() {
                Some("sin") => Some("asin".into()),
                Some("cos") => Some("acos".into()),
                Some("tan") => Some("atan".into()),
                _ => None,
            },
            _ => None,
        }
    }

    fn mt_sexp(node: &Node) -> String {
        match peel(node) {
            Node::Run(_) => {
                let t = run_text(node).unwrap();
                number_sexp(&t).unwrap_or(t)
            }
            Node::Seq(items) => mt_seq_sexp(items),
            Node::Frac(n, d) => format!("(/ {} {})", mt_sexp(n), mt_sexp(d)),
            Node::Sqrt { body, index } => match index {
                None => format!("(√ {})", mt_sexp(body)),
                Some(i) => format!("(√[{}] {})", mt_sexp(i), mt_sexp(body)),
            },
            Node::Script { base, sup, sub } => {
                let b = mt_sexp(base);
                match (sup, sub) {
                    (Some(s), None) => format!("(^ {b} {})", script_number_sexp(s).unwrap_or_else(|| mt_sexp(s))),
                    (None, Some(s)) => format!("(_ {b} {})", mt_sexp(s)),
                    (Some(s), Some(u)) => format!("(^/_ {b} {} {})", mt_sexp(s), mt_sexp(u)),
                    (None, None) => b,
                }
            }
            Node::Under { base, sub } => format!("(under {} {})", mt_sexp(base), mt_sexp(sub)),
            Node::Delim { body, .. } => mt_sexp(body),
            Node::Span(..) => unreachable!("peeled above"),
        }
    }

    fn mt_seq_sexp(items: &[Item]) -> String {
        if items.len() == 2 {
            if let Some(name) = func_name(&items[0].node) {
                return format!("({name} {})", mt_sexp(&items[1].node));
            }
        }
        // Collect operands with the operator before each, then fold by
        // precedence (· and / above + and − above relations), each level
        // left-associative, as the checker parses them.
        let mut terms: Vec<(Option<String>, String)> = Vec::new();
        let mut pending: Option<String> = None;
        let mut at = 0;
        while at < items.len() {
            let it = &items[at];
            match it.cls {
                Cls::Tight => {
                    let operand = items.get(at + 1).map_or_default(|n| mt_sexp(&n.node));
                    let wrapped = if run_text(&it.node).as_deref() == Some("−") {
                        format!("(− {operand})")
                    } else {
                        operand
                    };
                    let op = pending.take().or_else(|| (!terms.is_empty()).then(|| "·".to_string()));
                    terms.push((op, wrapped));
                    at += 2;
                }
                Cls::Bin | Cls::Rel => {
                    let glyph = run_text(&it.node).unwrap_or_default();
                    pending = Some(match glyph.as_str() {
                        "×" | "·" => "·".to_string(),
                        "÷" => "/".to_string(),
                        other => other.to_string(),
                    });
                    at += 1;
                }
                _ => {
                    let op = pending.take().or_else(|| (!terms.is_empty()).then(|| "·".to_string()));
                    terms.push((op, mt_sexp(&it.node)));
                    at += 1;
                }
            }
        }
        fn fold(terms: Vec<(Option<String>, String)>, tight: &[&str]) -> Vec<(Option<String>, String)> {
            let mut out: Vec<(Option<String>, String)> = Vec::new();
            for (op, operand) in terms {
                if op.as_deref().is_some_and(|o| tight.contains(&o)) {
                    let (prev_op, prev) = out.pop().unwrap_or_default();
                    out.push((prev_op, format!("({} {prev} {operand})", op.unwrap())));
                } else {
                    out.push((op, operand));
                }
            }
            out
        }
        let terms = fold(terms, &["·", "/"]);
        let terms = fold(terms, &["+", "−"]);
        let terms = fold(terms, &["=", "≤", "≥", "≠", "<", ">", "→", ":="]);
        terms.into_iter().next().map_or_default(|(_, s)| s)
    }

    fn ck_sexp(e: &Expr) -> String {
        match e {
            Expr::Number(r) => format!("{}/{}", r.numer(), r.denom()),
            Expr::X => "x".into(),
            Expr::Neg(a) => format!("(− {})", ck_sexp(a)),
            Expr::Add(a, b) => format!("(+ {} {})", ck_sexp(a), ck_sexp(b)),
            Expr::Sub(a, b) => format!("(− {} {})", ck_sexp(a), ck_sexp(b)),
            Expr::Mul(a, b) => format!("(· {} {})", ck_sexp(a), ck_sexp(b)),
            Expr::Div(a, b) => format!("(/ {} {})", ck_sexp(a), ck_sexp(b)),
            Expr::Pow(b, i) => format!("(^ {} {i}/1)", ck_sexp(b)),
            Expr::Exp(b, x) => format!("(^ {} {})", ck_sexp(b), ck_sexp(x)),
            Expr::Sqrt(a) => format!("(√ {})", ck_sexp(a)),
            Expr::Abs(a) => format!("(abs {})", ck_sexp(a)),
            Expr::Log { base, arg } => format!("(log {} {})", ck_sexp(base), ck_sexp(arg)),
            Expr::Sin(a) => format!("(sin {})", ck_sexp(a)),
            Expr::Cos(a) => format!("(cos {})", ck_sexp(a)),
            Expr::Tan(a) => format!("(tan {})", ck_sexp(a)),
            Expr::Sec(a) => format!("(sec {})", ck_sexp(a)),
            Expr::Csc(a) => format!("(csc {})", ck_sexp(a)),
            Expr::Cot(a) => format!("(cot {})", ck_sexp(a)),
            Expr::Asin(a) => format!("(asin {})", ck_sexp(a)),
            Expr::Acos(a) => format!("(acos {})", ck_sexp(a)),
            Expr::Atan(a) => format!("(atan {})", ck_sexp(a)),
            Expr::Pi => "π".into(),
            Expr::E => "e".into(),
            Expr::Angle(a, _) => format!("(angle {})", ck_sexp(a)),
        }
    }

    fn parse_mt(text: &str) -> Node {
        let mut p = Parser { s: text.chars().collect(), at: 0, depth: 0 };
        let node = p.parse_seq(&[]).unwrap_or_else(|| panic!("{text:?} should parse"));
        p.space();
        assert_eq!(p.at, p.s.len(), "{text:?} has a leftover tail");
        node
    }

    /// The layout tree must group exactly as the checker's parse tree does:
    /// the typeset line may never say something the checker did not judge.
    #[test]
    fn layout_agrees_with_checker_parse() {
        for text in [
            "2x/3",
            "1/2x",
            "1/2(x+1)",
            "x/2^2",
            "8/4/2",
            "-x^2",
            "x^-2",
            "x^(-2)",
            "(1/2)^2",
            "((x)/(2))^(2)",
            "sin(x)/x",
            "cos(x)^2",
            "2^3 x",
            "2^x",
            "e^x",
            "e^(2x)",
            "x^12",
            "sqrt(x+1)",
            "log_2(x)",
            "2(x+1)",
            "(x+1)(x-2)",
            "x^2+2x+1",
            "3x^-2",
            "1/(x+1)",
            "(x^2-1)/(x-1)",
            "2pi",
            "1/-2",
            "1/-x",
            "x/-2",
            "1/-x^2",
            "asin(x)",
            "acos(x)/2",
            "1/asin(x)",
            "arcsin(x)",
            "sin^-1(x)",
            "sin⁻¹(x)",
            "cos^(-1)(x)",
            "tan^-1(x)",
            "sin(x)^-1",
            "1/2sin(x)",
            "1/x(x+1)",
            "1/e(x+1)",
        ] {
            let expr = checker_parse(text).unwrap_or_else(|e| panic!("checker refuses {text:?}: {e:?}"));
            assert_eq!(mt_sexp(&parse_mt(text)), ck_sexp(&expr), "{text:?}");
        }
    }

    /// Shapes the checker refuses or abstains on must stay ink, never gain
    /// a typeset reading of their own.
    #[test]
    fn checker_refusals_stay_ink() {
        let t = Text::default();
        for s in [
            "2^3x", "e^2x", "x^2y", "2^-2x", "x_12", "x₁₂", "x^2^3", "√xy", "√xy^2", "√xy!", "e^x2", "2^x2", "x^x2", "x^π2",
            "e^-x2",
        ] {
            assert!(checker_parse(s).is_err(), "the checker now parses {s:?}; move it to the agreement corpus");
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
        // The spaced exponent and the log base the checker does parse lay out.
        lay("2^3 x");
        lay("log_10(x)");
    }

    #[test]
    fn lim_and_derivative_scope_over_the_fraction() {
        let l = lay("lim_{x->0} sin(x)/x=1");
        assert_eq!(l.rules.len(), 1);
        let bar = &l.rules[0];
        let head: String = l.glyphs[..3].iter().map(|g| g.ch).collect();
        assert_eq!(head, "lim");
        for g in &l.glyphs[..3] {
            assert!(g.x < bar.x1 && g.y > bar.y1, "lim stays out of the numerator: {g:?} bar {bar:?}");
        }
        for ch in ['s', 'n'] {
            let g = glyph(&l, ch);
            assert!(g.y < bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "{ch} in the numerator: {g:?}");
        }

        let l = lay("lim_(x->0) (x^2-1)/(x-1)=2");
        assert_eq!(l.rules.len(), 1);
        let bar = &l.rules[0];
        for g in &l.glyphs[..3] {
            assert!(g.x < bar.x1 && g.y > bar.y1, "lim stays out of the numerator: {g:?} bar {bar:?}");
        }

        for text in ["d/dx sin(x)/x", "\\frac{d}{dx} sin(x)/x", "(d/dx) sin(x)/x"] {
            let l = lay(text);
            assert_eq!(l.rules.len(), 2, "{text:?}: the derivative bar and the body bar");
            let outer = &l.rules[1];
            let g = glyph(&l, 's');
            assert!(g.y < outer.y1 && g.x >= outer.x1 && g.x < outer.x2, "{text:?}: sin in the outer numerator: {g:?}");
        }

        let l = lay("int_0^1 x^2/3 dx");
        assert_eq!(l.rules.len(), 1);
        let g = l.glyphs.iter().find(|g| g.ch == '∫').unwrap();
        assert!(g.x < l.rules[0].x1, "the integral sign stays out of the numerator: {g:?}");

        let l = lay("sum_{n=1}^inf 1/2^n = 1");
        assert_eq!(l.rules.len(), 1);
        assert!(
            l.glyphs.iter().filter(|g| g.ch == '1').any(|g| g.y < l.rules[0].y1),
            "the summand keeps its fraction: {:?}",
            l.glyphs
        );
    }

    #[test]
    fn prefixed_compound_units_stack() {
        let l = lay("60 km/h = 50 m/s");
        assert_eq!(l.rules.len(), 2);
        let bar = &l.rules[0];
        for ch in ['6', '0', 'k'] {
            let g = glyph(&l, ch);
            assert!(g.y < bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "{ch} over the bar: {g:?} bar {bar:?}");
        }
        let g = l.glyphs.iter().find(|g| g.ch == 'm').unwrap();
        assert!(g.y < bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "km over the bar: {g:?}");
    }

    /// The bar covers exactly one checker factor below it. A multi-letter
    /// word there is read by the checker letter by letter (`(x+1)/xx=3`
    /// divides by the first `x` only), so it must stay ink, as must a word
    /// whose argument would be popped over the bar from under it.
    #[test]
    fn denominator_is_one_checker_factor() {
        let t = Text::default();
        for s in ["(x+1)/xx=3", "2/xx=1/2", "1/xy", "x/xx", "1/xx^2", "1/xy!", "1/xx'", "1/-xx", "1/sin", "1/log_10", "1/C(6,2)", "1/O(n^2)", "1/f(x)", "1/P(x)", "foo(x)/2"] {
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
        // The checker does judge `(x+1)/xx`, by its first letter only.
        assert!(checker_parse("(x+1)/xx").is_ok());
        // An implicit product after the denominator stays outside the bar.
        let l = lay("1/2x");
        assert_eq!(l.rules.len(), 1);
        let bar = &l.rules[0];
        let g = glyph(&l, 'x');
        assert!(g.x >= bar.x2, "x stays outside the bar: {g:?} bar {bar:?}");
        // Function and factorial denominators stay whole under the bar.
        for (text, ch) in [("1/asin(x)", 'a'), ("1/n!", '!')] {
            let l = lay(text);
            assert_eq!(l.rules.len(), 1, "{text:?}");
            let bar = &l.rules[0];
            let g = glyph(&l, ch);
            assert!(g.y > bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "{text:?}: {g:?} under {bar:?}");
        }
        let l = lay("asin(x)/2");
        let bar = &l.rules[0];
        let g = glyph(&l, 'a');
        assert!(g.y < bar.y1 && g.x >= bar.x1 && g.x < bar.x2, "asin(x) over the bar: {g:?}");
        lay("1/12x");
        lay("1/km");
        lay("1/x(x+1)");
        assert!(layout("xx/2", &t).is_none(), "a numerator word is not popped over the bar either");
    }

    /// A postfix binds to a word's last letter in the checker, never to
    /// the whole maximal-munch word, so word heads take no postfix here.
    /// Units keep theirs (`cm^2` is the squared unit).
    #[test]
    fn postfix_on_a_word_stays_ink() {
        let t = Text::default();
        for s in ["xx^2", "xy^2", "xx!", "xx'", "xx_1", "xx²", "xx₁", "xx^2/2", "sinx^2"] {
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
        lay("x^2");
        lay("cm^2");
        lay("sin(x)^2");
        lay("n!");
        assert!(layout("√(xy^2)", &t).is_none(), "a word postfix refuses even inside a group");
        lay("√(x^2)");
    }

    #[test]
    fn unicode_subscripts_match_ascii() {
        let l = lay("x₁");
        assert!(glyph(&l, '1').y > glyph(&l, 'x').y + 0.1, "one unicode subscript digit sits low");
        assert!(layout("x₁₂", &Text::default()).is_none(), "two unicode subscript digits refuse, as x_12 does");
    }

    /// `sin^-1(x)` typesets as the inverse function exactly where the
    /// checker reads the marker as one; elsewhere it stays ink.
    #[test]
    fn inverse_trig_typesets_where_the_checker_reads_it() {
        let l = lay("sin^-1(1/2)=pi/6");
        assert_eq!(chars(&l), "sin−1(12)=π6");
        assert!(glyph(&l, '1').y < glyph(&l, 'n').y - 0.1, "the −1 rides as a superscript");
        for s in ["cos^-1(x)", "tan⁻¹(x)", "sin^(-1)(x)", "asin(x)", "acos(x)", "atan(x)", "arcsin(x)", "arccos(x)", "arctan(x)", "sin(x)^-1"] {
            lay(s);
        }
        let t = Text::default();
        for s in ["sin^-1", "sin^-1x", "sin^-2(x)", "sec^-1(x)", "csc^(-1)(x)", "asin^-1(x)", "asin^2(x)"] {
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
    }

    /// The discrete lanes' notation is drawn faithfully (set braces,
    /// binomial `C(6,2)`, factorial) or not at all; operators with no
    /// exact rendering here keep the whole line as ink.
    #[test]
    fn discrete_notation_never_misrenders() {
        assert_eq!(chars(&lay("S={1,2}")), "S={1,2}");
        lay("C(6,2)=15");
        lay("5!=120");
        let t = Text::default();
        for s in ["{1,2}⊆{1,2,3}", "A∪B", "A∩B", "p∧q", "p∨q", "¬p", "17≡5 (mod 6)", "n∈O(n^2)"] {
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
    }

    #[test]
    fn left_delimiters_keep_their_first_character_and_frac_derivative_parses() {
        assert_eq!(chars(&lay(r"\left|x-1\right|<2")), "|x−1|<2");
        assert_eq!(chars(&lay(r"\left(2x+1\right)=5")), "(2x+1)=5");
        assert_eq!(chars(&lay(r"\left[0,3\right]")), "[0,3]");
        assert_eq!(chars(&lay(r"\left\{1,2\right\}")), "{1,2}");

        let d = lay(r"\frac{d}{dx} sin(x)/x");
        assert_eq!(d.rules.len(), 2, "both d/dx and sin(x)/x render as fraction bars");
        let left_bar = if d.rules[0].x1 < d.rules[1].x1 { &d.rules[0] } else { &d.rules[1] };
        let right_bar = if d.rules[0].x1 < d.rules[1].x1 { &d.rules[1] } else { &d.rules[0] };
        assert!(left_bar.x2 < right_bar.x1, "d/dx sits strictly left of sin(x)/x");
        let t = Text::default();
        assert!(layout(r"\fraction{d}{dx}", &t).is_none(), "alphabetic continuation after \\frac must refuse");
    }

    #[test]
    fn glyph_spans_track_exact_char_offsets_and_minimal_diffs() {
        let l = lay("2x+6=14");
        let plus = glyph(&l, '+');
        assert_eq!(plus.span, (2, 3));
        assert_eq!(glyph(&l, '6').span, (3, 4));
        assert_eq!(glyph(&l, '1').span, (5, 6));
        assert_eq!(glyph(&l, '4').span, (6, 7));

        // Leading whitespace shifts glyph spans to match the original string.
        let padded = lay("  2x=8");
        assert_eq!(glyph(&padded, '8').span, (5, 6));

        // Minimal diff finds only the changed characters.
        assert_eq!(minimal_diff_spans("2x+6=14", "2x-6=14"), (Some((2, 3)), Some((2, 3))));
        assert_eq!(minimal_diff_spans("2x=10", "2x=8"), (Some((3, 5)), Some((3, 4))));
        assert_eq!(minimal_diff_spans("x=4", "x=4"), (None, None));
    }
}
