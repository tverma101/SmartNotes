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
    pub face: Face,
    /// Which character of the text given to `layout` this glyph came from,
    /// so a caller can mark part of the line. None for a glyph that stands
    /// for no single character.
    pub src: Option<usize>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Rule {
    pub x1: f32,
    pub y1: f32,
    pub x2: f32,
    pub y2: f32,
    /// Stroke thickness in em.
    pub thick: f32,
    /// The source stretch the rule stands for (a whole fraction or
    /// radical), so a mark colours it when the whole stretch is marked.
    pub src: Option<std::ops::Range<usize>>,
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

/// A stretch of the laid-out text to draw in its own colour, as character
/// offsets into the text given to `layout`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Mark {
    pub chars: std::ops::Range<usize>,
    pub color: Rgba,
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
    // A line that carries on from the one above starts with its sign.
    let opening = p.relation();
    let mut node = p.parse_seq(&[])?;
    p.space();
    if p.at != p.s.len() {
        return None;
    }
    if let (Some(sign), Node::Seq(items)) = (opening, &mut node) {
        items.insert(0, Item { node: word_run(sign, Pref::Math, 0), cls: Cls::Rel });
    }
    let mut f = Fonts { t: fonts, cache: HashMap::new() };
    // A single line's top-level fractions are display style.
    let style = Style::DISPLAY;
    let m = measure(&node, &mut f, style)?;
    let mut out = Layout { width: m.w, ascent: m.asc, descent: m.desc, ..Default::default() };
    place(&node, &mut f, style, 0.0, 0.0, &mut out)?;
    if out.glyphs.is_empty() || !out.width.is_finite() || out.width <= 0.0 {
        return None;
    }
    // The parser tracked every glyph (and rule) back to its source
    // character; only the leading-space offset is still to add.
    for g in &mut out.glyphs {
        if let Some(s) = &mut g.src {
            *s += lead;
        }
    }
    for r in &mut out.rules {
        if let Some(s) = &mut r.src {
            s.start += lead;
            s.end += lead;
        }
    }
    Some(out)
}

/// Draws a layout with its left edge at `x` and its baseline at `baseline`,
/// scaled so one em is `em` points.
pub(crate) fn draw(layer: &mut Layer, fonts: &mut Text, lay: &Layout, em: f32, x: f32, baseline: f32, color: Rgba) {
    draw_marked(layer, fonts, lay, em, x, baseline, color, &[]);
}

/// `draw`, with some stretches of the text in colours of their own.
#[allow(clippy::too_many_arguments)]
pub(crate) fn draw_marked(layer: &mut Layer, fonts: &mut Text, lay: &Layout, em: f32, x: f32, baseline: f32, color: Rgba, marks: &[Mark]) {
    let mut buf = [0u8; 4];
    for g in &lay.glyphs {
        let it = g.ch.encode_utf8(&mut buf);
        let c = g.src.and_then(|s| marks.iter().find(|m| m.chars.contains(&s))).map_or(color, |m| m.color);
        layer.text(fonts, g.face, em * g.scale, x + g.x * em, baseline + g.y * em, c, it);
    }
    for r in &lay.rules {
        // A rule takes a mark's colour only when the whole stretch it
        // stands for (the fraction, the radical) sits inside the mark.
        let c = r
            .src
            .as_ref()
            .and_then(|s| marks.iter().find(|m| m.chars.start <= s.start && s.end <= m.chars.end))
            .map_or(color, |m| m.color);
        layer.path(&[[x + r.x1 * em, baseline + r.y1 * em], [x + r.x2 * em, baseline + r.y2 * em]], r.thick * em, c);
    }
}

const MAX_CHARS: usize = 240;
const MAX_DEPTH: usize = 20;

/// A TeX style: display, text, script or scriptscript, cramped or not.
/// Scales are absolute against the line's font size, as in KaTeX.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Style {
    /// 0 display, 1 text, 2 script, 3 scriptscript.
    level: u8,
    cramped: bool,
}

impl Style {
    const DISPLAY: Style = Style { level: 0, cramped: false };
    fn scale(self) -> f32 {
        [1.0, 1.0, 0.7, 0.5][self.level as usize]
    }
    fn is_tight(self) -> bool {
        self.level >= 2
    }
    fn cramp(self) -> Style {
        Style { cramped: true, ..self }
    }
    fn sup(self) -> Style {
        match self.level {
            0 | 1 => Style { level: 2, cramped: self.cramped },
            2 => Style { level: 3, cramped: self.cramped },
            _ => self,
        }
    }
    fn sub(self) -> Style {
        match self.level {
            0 | 1 => Style { level: 2, cramped: true },
            _ => Style { level: 3, cramped: true },
        }
    }
    /// Rule 15 styles: numerator and denominator share a size one step
    /// down (text for a display fraction), and only the denominator is
    /// always cramped.
    fn frac_num(self) -> Style {
        Style { level: (self.level + 1).min(3), cramped: self.cramped }
    }
    fn frac_den(self) -> Style {
        self.frac_num().cramp()
    }
    /// Index into the three-row TeX parameter tables (text, script,
    /// scriptscript sizes), as KaTeX counts font sizes.
    fn metric_idx(self) -> usize {
        match self.level {
            0 | 1 => 0,
            2 => 1,
            _ => 2,
        }
    }
}

/// TeX parameters (sigma and xi values, as published in KaTeX's font
/// metrics): rows are text, script and scriptscript sizes, in em of
/// that size. Absolute values multiply by the style's scale.
const AXIS_H: [f32; 3] = [0.25, 0.25, 0.25];
const RULE_THICK: [f32; 3] = [0.04, 0.049, 0.049];
const NUM1: [f32; 3] = [0.677, 0.732, 0.925];
const NUM2: [f32; 3] = [0.394, 0.384, 0.387];
const DENOM1: [f32; 3] = [0.686, 0.752, 1.025];
const DENOM2: [f32; 3] = [0.345, 0.344, 0.532];
const SUP1: [f32; 3] = [0.413, 0.503, 0.504];
const SUP2: [f32; 3] = [0.363, 0.431, 0.404];
const SUP3: [f32; 3] = [0.289, 0.286, 0.294];
const SUP_DROP: [f32; 3] = [0.386, 0.353, 0.494];
const SUB1: [f32; 3] = [0.15, 0.143, 0.2];
const SUB2: [f32; 3] = [0.247, 0.286, 0.4];
const SUB_DROP: [f32; 3] = [0.05, 0.071, 0.1];
const X_HEIGHT: [f32; 3] = [0.431, 0.431, 0.431];
const QUAD: [f32; 3] = [1.0, 1.171, 1.472];
/// Spacing around big-operator limits, in em of the current size.
const BIG_OP_1: [f32; 3] = [0.111; 3];
const BIG_OP_2: [f32; 3] = [0.166; 3];
const BIG_OP_3: [f32; 3] = [0.2; 3];
const BIG_OP_4: [f32; 3] = [0.6, 0.611, 0.611];
const BIG_OP_5: [f32; 3] = [0.1, 0.143, 0.143];
/// Space on each side of a fraction, in em of the line, scripts included.
const FRAC_SIDE: f32 = 0.12;
/// Space left after a script group, in em of the line's size.
const SCRIPT_SPACE: f32 = 0.05;

impl Style {
    /// One table entry, absolute (already times this style's scale).
    fn param(self, row: [f32; 3]) -> f32 {
        row[self.metric_idx()] * self.scale()
    }
    /// One mu: a quad (sigma6) over eighteen, at this style's size.
    fn mu(self) -> f32 {
        QUAD[self.metric_idx()] * self.scale() / 18.0
    }
    fn axis(self) -> f32 {
        self.param(AXIS_H)
    }
    fn rule(self) -> f32 {
        self.param(RULE_THICK)
    }
    fn x_height(self) -> f32 {
        self.param(X_HEIGHT)
    }
}

/// Which maths face a written glyph wants; the concrete face is chosen
/// against the bundled fonts at layout time, with the text font last.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Pref {
    /// Upright maths: digits, operators, brackets, names, units, prose.
    Math,
    /// Variables and lowercase Greek.
    Italic,
    /// A big operator, sized by style (Size2 in display, else Size1).
    Op,
}

/// One written character and where it came from.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Rune {
    ch: char,
    pref: Pref,
    src: Option<usize>,
}

/// How far a glyph leans past its advance, in em of its own size, as
/// published in KaTeX's font metrics. What follows starts after it; a
/// subscript tucks under it.
fn italic_corr(face: Face, ch: char) -> f32 {
    match (face, ch) {
        (Face::Math, 'f') => 0.07778,
        (Face::Math, 'g') => 0.01389,
        (Face::MathSize1, '∫') => 0.19445,
        (Face::MathSize2, '∫') => 0.44445,
        (Face::MathItalic, _) => match ch {
            'α' => 0.0037,
            'R' => 0.00773,
            'l' => 0.01968,
            'w' => 0.02691,
            'D' | 'O' | 'r' | 'Θ' | 'θ' | 'ϖ' => 0.02778,
            'k' => 0.03148,
            'g' | 'q' | 'v' | 'y' | 'η' | 'π' | 'σ' | 'υ' | 'ψ' | 'ω' => 0.03588,
            'δ' => 0.03785,
            'z' => 0.04398,
            'ξ' => 0.04601,
            'B' | 'Ω' => 0.05017,
            'β' => 0.05278,
            'γ' => 0.05556,
            'j' => 0.05724,
            'E' | 'S' | 'Σ' => 0.05764,
            'ν' => 0.06366,
            'C' | 'K' | 'Z' => 0.07153,
            'ζ' => 0.07378,
            'Ξ' => 0.07569,
            'I' | 'X' => 0.07847,
            'ς' => 0.07986,
            'H' | 'Π' => 0.08125,
            'J' => 0.09618,
            'f' => 0.10764,
            'M' | 'N' | 'U' => 0.10903,
            'Ψ' => 0.11,
            'τ' => 0.1132,
            'F' | 'P' | 'T' | 'W' | 'Γ' | 'Υ' => 0.13889,
            'V' | 'Y' => 0.22222,
            _ => 0.0,
        },
        _ => 0.0,
    }
}

/// Glyph metrics by face and character: advance, ink above, ink below.
type GlyphCache = HashMap<(Face, char), Option<(f32, f32, f32)>>;

struct Fonts<'a> {
    t: &'a Text,
    cache: GlyphCache,
}

impl Fonts<'_> {
    /// Advance, ink above the baseline and ink below it, at one em.
    fn glyph(&mut self, face: Face, ch: char) -> Option<(f32, f32, f32)> {
        *self.cache.entry((face, ch)).or_insert_with(|| self.t.glyph_em(face, ch))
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
    /// A function name or call (`sin`, `log_2(x)`): a TeX Op atom.
    Op,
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

/// One written delimiter and where it was written.
#[derive(Clone, Copy, Debug, PartialEq)]
struct DelimGlyph {
    ch: char,
    src: Option<usize>,
}

enum Node {
    /// Glyphs in a row at the node's style: numbers, words, operators.
    Run(Vec<Rune>),
    Seq(Vec<Item>),
    Frac { num: Box<Node>, den: Box<Node>, src: Option<std::ops::Range<usize>> },
    Sqrt { body: Box<Node>, index: Option<Box<Node>>, src: Option<usize>, range: Option<std::ops::Range<usize>> },
    Script { base: Box<Node>, sup: Option<Box<Node>>, sub: Option<Box<Node>> },
    /// A base with a centered subscript below it, as under `lim`.
    Under { base: Box<Node>, sub: Box<Node> },
    Delim { open: Option<DelimGlyph>, body: Box<Node>, close: Option<DelimGlyph> },
}

/// A TeX atom class, for spacing between items.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Atom {
    Ord,
    Op,
    Bin,
    Rel,
    Open,
    Close,
    Punct,
}

/// Whether a node is a lone big operator (`∫` or `∑`).
fn big_op(node: &Node) -> Option<char> {
    match node {
        Node::Run(runes) if runes.len() == 1 && runes[0].pref == Pref::Op => Some(runes[0].ch),
        _ => None,
    }
}

/// The atoms an item presents to what is before it and after it: a
/// bracketed group opens and closes, and a called function starts as an
/// operator and ends as its closing bracket.
fn atoms_of(it: &Item) -> (Atom, Atom) {
    use Cls::*;
    let one = match it.cls {
        Big | Prefix => Atom::Op,
        Op if matches!(&it.node, Node::Seq(items) if matches!(items.last().map(|i| &i.node), Some(Node::Delim { .. }))) => return (Atom::Op, Atom::Close),
        Op => Atom::Op,
        Bin => Atom::Bin,
        Rel => Atom::Rel,
        Punct => Atom::Punct,
        Tight => Atom::Close,
        Text | Unit => Atom::Ord,
        Ord => match &it.node {
            Node::Delim { .. } => return (Atom::Open, Atom::Close),
            Node::Script { base, .. } if big_op(base).is_some() => Atom::Op,
            _ => Atom::Ord,
        },
    };
    (one, one)
}

/// Whether an item is variables written together, as `dx` or `xy`, which
/// the checker reads as one word.
fn product(it: &Item) -> bool {
    it.cls == Cls::Text && matches!(&it.node, Node::Run(runes) if runes[0].pref == Pref::Italic)
}

/// Whether a node is a lone `+`/`−` sign, or a signed group starting
/// with one.
fn node_starts_with_sign(n: &Node) -> bool {
    let sign = |c: char| matches!(c, '+' | '−' | '-');
    match n {
        Node::Run(runes) => runes.len() == 1 && sign(runes[0].ch),
        Node::Seq(items) => items.first().is_some_and(|it| node_starts_with_sign(&it.node)),
        _ => false,
    }
}

/// TeX's inter-atom spacing (Appendix G): thin, medium and thick are
/// 3, 4 and 5 mu. In script styles the tight table leaves only the
/// thin spaces around Op atoms.
fn tex_gap(prev: Atom, cur: Atom, tight: bool, mu: f32) -> f32 {
    use Atom::*;
    let (thin, med, thick) = (3.0 * mu, 4.0 * mu, 5.0 * mu);
    if tight {
        return match (prev, cur) {
            (Ord, Op) | (Op, Ord) | (Op, Op) | (Close, Op) => thin,
            _ => 0.0,
        };
    }
    match (prev, cur) {
        (Ord, Op) | (Op, Ord) | (Op, Op) | (Close, Op) | (Punct, Ord) | (Punct, Op) | (Punct, Rel) | (Punct, Open) | (Punct, Close) | (Punct, Punct) => thin,
        (Ord, Bin) | (Bin, Ord) | (Bin, Op) | (Bin, Open) | (Close, Bin) => med,
        (Ord, Rel) | (Op, Rel) | (Rel, Ord) | (Rel, Op) | (Rel, Open) | (Close, Rel) => thick,
        _ => 0.0,
    }
}

/// The space before each item of a sequence at `style`, in em. A Bin
/// turned Ord by TeX's unary rule (after a Bin, Rel, Open or Punct, or
/// at the start) spaces as an Ord. Prose words and units keep the
/// app's word spacing around the maths table.
fn seq_gaps(items: &[Item], style: Style) -> Vec<f32> {
    let mu = style.mu();
    let mut gaps = vec![0.0; items.len()];
    let mut prev: Option<(Cls, Atom)> = None;
    for (i, it) in items.iter().enumerate() {
        let (mut atom, mut after) = atoms_of(it);
        let cls = if product(it) { Cls::Ord } else { it.cls };
        if it.cls == Cls::Bin {
            let unary = matches!(prev, None | Some((_, Atom::Bin | Atom::Rel | Atom::Open | Atom::Punct)));
            if unary {
                (atom, after) = (Atom::Ord, Atom::Ord);
            }
        }
        if let Some((pcls, patom)) = prev {
            // A lone tight sign is a unary plus or minus: it hugs what
            // follows but keeps its Ord spacing from what precedes
            // (`x*-1` has a medium space before the minus). Other
            // tight items (`!`, `°`) hug both sides.
            let unary_sign = it.cls == Cls::Tight && node_starts_with_sign(&it.node);
            gaps[i] = if unary_sign {
                tex_gap(patom, Atom::Ord, style.is_tight(), mu)
            } else if cls == Cls::Tight {
                0.0
            } else if cls == Cls::Punct {
                if pcls == Cls::Punct { 3.0 * mu } else { 0.0 }
            } else if pcls == Cls::Punct {
                3.0 * mu
            } else if pcls == Cls::Text && cls == Cls::Text {
                5.0 * mu
            } else if cls == Cls::Text || pcls == Cls::Text {
                4.0 * mu
            } else if cls == Cls::Unit {
                3.0 * mu
            } else if pcls == Cls::Unit {
                1.0 * mu
            } else if cls != it.cls && patom != Atom::Rel && matches!(&it.node, Node::Run(runes) if runes[0].ch == 'd') {
                // A differential stands off what it follows.
                3.0 * mu
            } else {
                tex_gap(patom, atom, style.is_tight(), mu)
            };
        }
        prev = Some((cls, after));
    }
    gaps
}

fn measure(node: &Node, f: &mut Fonts, style: Style) -> Option<M> {
    match node {
        Node::Run(runes) => measure_run(runes, f, style),
        Node::Seq(items) => {
            let gaps = seq_gaps(items, style);
            let (mut w, mut asc, mut desc) = (0.0, 0.0f32, 0.0f32);
            for (i, it) in items.iter().enumerate() {
                let m = measure(&it.node, f, style)?;
                w += gaps[i] + m.w;
                asc = asc.max(m.asc);
                desc = desc.max(m.desc);
            }
            Some(M { w, asc, desc })
        }
        Node::Frac { num, den, .. } => frac_layout(num, den, f, style).map(|l| l.m),
        Node::Sqrt { body, index, .. } => sqrt_layout(body, index, f, style).map(|l| l.m),
        Node::Script { base, sup, sub } => script_layout(base, sup, sub, f, style).map(|l| l.m),
        Node::Under { base, sub } => under_layout(base, sub, f, style).map(|l| l.m),
        Node::Delim { open, body, close } => {
            let b = measure(body, f, style)?;
            let (mut w, mut asc, mut desc) = (b.w, b.asc, b.desc);
            for dg in [open, close].into_iter().flatten() {
                let c = delim_choice(f, dg.ch, style, b.asc, b.desc)?;
                w += c.adv;
                asc = asc.max(c.asc_rel);
                desc = desc.max(c.desc_rel);
            }
            Some(M { w, asc, desc })
        }
    }
}

/// A written glyph resolved against the bundled fonts: the glyphs to
/// draw (one, or two for a built `≠`), its advance with its lean, the
/// lean alone, and its ink extents, at one em.
struct Resolved {
    glyphs: Vec<(Face, char)>,
    adv: f32,
    lean: f32,
    asc: f32,
    desc: f32,
}

/// The face a rune wants, with the text face as the last resort. `≠`
/// has no single glyph in the maths faces, so it is built from `=`
/// under the not overlay, as KaTeX builds it; `·` is drawn with the
/// dot operator the maths face carries.
fn resolve(f: &mut Fonts, pref: Pref, ch: char, style: Style) -> Option<Resolved> {
    if ch == '≠' && pref != Pref::Op {
        if let Some(eq) = f.glyph(Face::Math, '=') {
            if let Some(not) = f.glyph(Face::Math, '\u{E020}') {
                return Some(Resolved { glyphs: vec![(Face::Math, '='), (Face::Math, '\u{E020}')], adv: eq.0, lean: 0.0, asc: eq.1.max(not.1), desc: eq.2.max(not.2) });
            }
        }
    }
    if ch == '·' && pref != Pref::Op {
        if let Some(g) = f.glyph(Face::Math, '⋅') {
            return Some(Resolved { glyphs: vec![(Face::Math, '⋅')], adv: g.0, lean: 0.0, asc: g.1, desc: g.2 });
        }
    }
    let faces: &[Face] = match pref {
        Pref::Math => &[Face::Math, Face::MathItalic, Face::Regular],
        Pref::Italic => &[Face::MathItalic, Face::Math, Face::Regular],
        Pref::Op => {
            if style.level == 0 {
                &[Face::MathSize2, Face::MathSize1, Face::Math, Face::Regular]
            } else {
                &[Face::MathSize1, Face::Math, Face::Regular]
            }
        }
    };
    for &face in faces {
        if let Some(g) = f.glyph(face, ch) {
            let lean = italic_corr(face, ch);
            return Some(Resolved { glyphs: vec![(face, ch)], adv: g.0 + lean, lean, asc: g.1, desc: g.2 });
        }
    }
    None
}

/// The Greek letter a word spells.
fn greek(word: &str) -> Option<char> {
    Some(match word {
        "pi" => 'π',
        "theta" => 'θ',
        "alpha" => 'α',
        "beta" => 'β',
        "phi" => 'φ',
        _ => return None,
    })
}

/// A big operator's ink centred on the math axis: its extent above and
/// below the baseline at `style`, and how far its own baseline drops.
fn big_op_extent(res: &Resolved, style: Style) -> (f32, f32, f32) {
    let s = style.scale();
    // TeX keeps a little room around the sum sign, so its limits stand
    // clear of the ink.
    match res.glyphs.first() {
        Some((Face::MathSize2, '∑')) => return (res.adv * s, 1.05 * s, 0.55 * s),
        Some((Face::MathSize1, '∑')) => return (res.adv * s, 0.75 * s, 0.25 * s),
        _ => {}
    }
    let dy = -style.axis() - (res.desc - res.asc) * s / 2.0;
    (res.adv * s, res.asc * s - dy, res.desc * s + dy)
}

fn measure_run(runes: &[Rune], f: &mut Fonts, style: Style) -> Option<M> {
    let s = style.scale();
    let (mut w, mut asc, mut desc) = (0.0, 0.0f32, 0.0f32);
    for r in runes {
        let res = resolve(f, r.pref, r.ch, style)?;
        if r.pref == Pref::Op {
            let (adv, a, d) = big_op_extent(&res, style);
            w += adv;
            asc = asc.max(a);
            desc = desc.max(d);
        } else {
            w += res.adv * s;
            asc = asc.max(res.asc * s);
            desc = desc.max(res.desc * s);
        }
    }
    Some(M { w, asc, desc })
}

/// Whether a script base is one character box (so TeX Rule 18 starts
/// its shifts from zero, not from the base's own height or depth).
fn is_char_box(node: &Node) -> bool {
    matches!(node, Node::Run(runes) if runes.len() == 1 && runes[0].pref != Pref::Op)
}

/// TeX Rule 18 shifts: how far the superscript baseline rises and the
/// subscript baseline drops from the base baseline.
fn script_shifts(style: Style, base_asc: f32, base_desc: f32, is_char: bool, sup: Option<M>, sub: Option<M>) -> (f32, f32) {
    let sup_style = style.sup();
    let sub_style = style.sub();
    let xh = style.x_height();
    let mut sup_shift = match (sup, is_char) {
        (Some(_), true) | (None, _) => 0.0,
        (Some(_), false) => base_asc - sup_style.param(SUP_DROP),
    };
    let mut sub_shift = match (sub, is_char) {
        (Some(_), true) | (None, _) => 0.0,
        (Some(_), false) => base_desc + sub_style.param(SUB_DROP),
    };
    let min_sup = if style.level == 0 {
        style.param(SUP1)
    } else if style.cramped {
        style.param(SUP3)
    } else {
        style.param(SUP2)
    };
    match (sup, sub) {
        (Some(s), Some(b)) => {
            sup_shift = sup_shift.max(min_sup).max(s.desc + 0.25 * xh);
            sub_shift = sub_shift.max(style.param(SUB2));
            let max_width = 4.0 * style.rule();
            if (sup_shift - s.desc) - (b.asc - sub_shift) < max_width {
                sub_shift = max_width - (sup_shift - s.desc) + b.asc;
                let psi = 0.8 * xh - (sup_shift - s.desc);
                if psi > 0.0 {
                    sup_shift += psi;
                    sub_shift -= psi;
                }
            }
        }
        (Some(s), None) => sup_shift = sup_shift.max(min_sup).max(s.desc + 0.25 * xh),
        (None, Some(b)) => sub_shift = sub_shift.max(style.param(SUB1)).max(b.asc - 0.8 * xh),
        (None, None) => {}
    }
    (sup_shift, sub_shift)
}

struct ScriptLayout {
    m: M,
    base_off: (f32, f32),
    sup_off: Option<(f32, f32)>,
    sub_off: Option<(f32, f32)>,
}

/// A base with its scripts laid out: side scripts by Rule 18, or, for
/// a display-style `∑`, limits centred over and under the operator.
fn script_layout(base: &Node, sup: &Option<Box<Node>>, sub: &Option<Box<Node>>, f: &mut Fonts, style: Style) -> Option<ScriptLayout> {
    let b = measure(base, f, style)?;
    let sup_style = style.sup();
    let sub_style = style.sub();
    let sup_m = match sup.as_ref() {
        Some(s) => Some(measure(s, f, sup_style)?),
        None => None,
    };
    let sub_m = match sub.as_ref() {
        Some(s) => Some(measure(s, f, sub_style)?),
        None => None,
    };
    if style.level == 0 && big_op(base) == Some('∑') {
        let bos5 = style.param(BIG_OP_5);
        let (mut asc, mut desc) = (b.asc, b.desc);
        let mut sup_off = None;
        let mut sub_off = None;
        if let Some(s) = sup_m {
            let kern = style.param(BIG_OP_1).max(style.param(BIG_OP_3) - s.desc);
            let up = b.asc + kern + s.desc;
            asc = (up + s.asc + bos5).max(asc);
            sup_off = Some((0.0, -up));
        }
        if let Some(s) = sub_m {
            let kern = style.param(BIG_OP_2).max(style.param(BIG_OP_4) - s.asc);
            let down = b.desc + kern + s.asc;
            desc = (down + s.desc + bos5).max(desc);
            sub_off = Some((0.0, down));
        }
        let w = [b.w, sup_m.map_or(0.0, |m| m.w), sub_m.map_or(0.0, |m| m.w)].into_iter().fold(0.0f32, f32::max);
        let centre = |off: &Option<(f32, f32)>, mw: f32| off.map(|(dx, dy)| (dx + (w - mw) / 2.0, dy));
        let sup_c = centre(&sup_off, sup_m.map_or(0.0, |m| m.w));
        let sub_c = centre(&sub_off, sub_m.map_or(0.0, |m| m.w));
        return Some(ScriptLayout { m: M { w, asc, desc }, base_off: ((w - b.w) / 2.0, 0.0), sup_off: sup_c, sub_off: sub_c });
    }
    let is_char = is_char_box(base);
    let (sup_shift, sub_shift) = script_shifts(style, b.asc, b.desc, is_char, sup_m, sub_m);
    // A superscript clears the base's lean; a subscript tucks under it.
    let lean = match base {
        Node::Run(runes) if runes.len() == 1 => resolve(f, runes[0].pref, runes[0].ch, style)?.lean * style.scale(),
        _ => 0.0,
    };
    let sup_off = sup_m.map(|_| (b.w, -sup_shift));
    let sub_off = sub_m.map(|_| (b.w - lean, sub_shift));
    let (mut asc, mut desc) = (b.asc, b.desc);
    if let Some(s) = sup_m {
        asc = asc.max(sup_shift + s.asc);
    }
    if let Some(s) = sub_m {
        desc = desc.max(sub_shift + s.desc);
    }
    let extra = [sup_m.map_or(0.0, |m| m.w), sub_m.map_or(0.0, |m| m.w - lean)].into_iter().fold(0.0f32, f32::max);
    let trail = if sup_m.is_some() || sub_m.is_some() { SCRIPT_SPACE * style.scale() } else { 0.0 };
    Some(ScriptLayout { m: M { w: b.w + extra + trail, asc, desc }, base_off: (0.0, 0.0), sup_off, sub_off })
}

struct UnderLayout {
    m: M,
    sub_dy: f32,
}

/// `lim` with its limit centred below, kerned as a big operator's
/// lower limit.
fn under_layout(base: &Node, sub: &Node, f: &mut Fonts, style: Style) -> Option<UnderLayout> {
    let b = measure(base, f, style)?;
    let s = measure(sub, f, style.sub())?;
    let kern = style.param(BIG_OP_2).max(style.param(BIG_OP_4) - s.asc);
    let sub_dy = b.desc + kern + s.asc;
    Some(UnderLayout {
        m: M { w: b.w.max(s.w), asc: b.asc, desc: sub_dy + s.desc + style.param(BIG_OP_5) },
        sub_dy,
    })
}

struct FracLayout {
    m: M,
    n: M,
    d: M,
    num_shift: f32,
    den_shift: f32,
    rule_w: f32,
}

/// A fraction by TeX Rule 15: shifts from the sigma table, widened
/// until the clearance around the bar is met. The bar is centred on
/// the math axis and spans the widest of numerator and denominator, with
/// a little air at each end of the whole.
fn frac_layout(num: &Node, den: &Node, f: &mut Fonts, style: Style) -> Option<FracLayout> {
    let n = measure(num, f, style.frac_num())?;
    let d = measure(den, f, style.frac_den())?;
    let rule_w = style.rule();
    let axis = style.axis();
    let display = style.level == 0;
    let mut num_shift = if display { style.param(NUM1) } else { style.param(NUM2) };
    let mut den_shift = if display { style.param(DENOM1) } else { style.param(DENOM2) };
    let clearance = if display { 3.0 * rule_w } else { rule_w };
    let gap_num = (num_shift - n.desc) - (axis + 0.5 * rule_w);
    if gap_num < clearance {
        num_shift += clearance - gap_num;
    }
    let gap_den = (axis - 0.5 * rule_w) - (d.asc - den_shift);
    if gap_den < clearance {
        den_shift += clearance - gap_den;
    }
    let w = n.w.max(d.w) + 2.0 * FRAC_SIDE;
    Some(FracLayout {
        m: M { w, asc: num_shift + n.asc, desc: (den_shift + d.desc).max(0.0) },
        n,
        d,
        num_shift,
        den_shift,
        rule_w,
    })
}

/// Small-delimiter scales to try, from the current style up to text
/// size (KaTeX's small sequence before the large sizes).
fn small_scales(style: Style) -> Vec<f32> {
    let s = style.scale();
    let mut v = vec![s];
    if s < 0.7 {
        v.push(0.7);
    }
    if s < 1.0 {
        v.push(1.0);
    }
    v
}

/// The style of a root's index.
const INDEX_STYLE: Style = Style { level: 3, cramped: false };

struct SqrtLayout {
    m: M,
    face: Face,
    /// Glyph scale (share of the line size) for the surd.
    surd_scale: f32,
    surd_x: f32,
    /// Where the surd's own baseline sits below the node's baseline.
    surd_dy: f32,
    /// Where the vinculum joins the surd, from its left edge.
    join: f32,
    /// Vinculum centre, below the node baseline (negative is above).
    rule_y: f32,
    thick: f32,
    body_x: f32,
    index_off: Option<(f32, f32)>,
}

/// A radical by TeX Rule 11: the body cramped, clearance over it, and
/// the first surd (Main, then Size1 to Size4) big enough for the whole
/// height; taller bodies scale the largest surd.
fn sqrt_layout(body: &Node, index: &Option<Box<Node>>, f: &mut Fonts, style: Style) -> Option<SqrtLayout> {
    let b = measure(body, f, style.cramp())?;
    let theta = style.rule();
    let phi = if style.level == 0 { style.x_height() } else { theta };
    let clearance = theta + phi / 4.0;
    let want_total = b.asc + b.desc + clearance + theta;
    let mut pick: Option<(Face, f32, (f32, f32, f32))> = None;
    for sc in small_scales(style) {
        if let Some(g) = f.glyph(Face::Math, '√') {
            if (g.1 + g.2) * sc >= want_total {
                pick = Some((Face::Math, sc, g));
                break;
            }
        }
    }
    if pick.is_none() {
        for face in [Face::MathSize1, Face::MathSize2, Face::MathSize3, Face::MathSize4] {
            if let Some(g) = f.glyph(face, '√') {
                if g.1 + g.2 >= want_total {
                    pick = Some((face, 1.0, g));
                    break;
                }
            }
        }
    }
    let (face, surd_scale, g) = match pick {
        Some(p) => p,
        None => {
            let g4 = f.glyph(Face::MathSize4, '√')?;
            let sc = want_total / (g4.1 + g4.2);
            (Face::MathSize4, sc, g4)
        }
    };
    // The vinculum's top is the surd's top; it starts where the surd's
    // top arm begins (measured from the font outlines, as KaTeX's
    // surd drawings do).
    let join_per_em = if face == Face::Math { 0.834 } else { 1.001 };
    let thick = RULE_THICK[0] * surd_scale;
    // A surd taller than it needs to be centres what is under it.
    let spare = (g.1 + g.2) * surd_scale - thick - b.asc - b.desc - clearance;
    let top_up = b.asc + clearance + spare.max(0.0) / 2.0 + thick;
    let surd_dy = -top_up + g.1 * surd_scale;
    // As much room again as the rule is thick is kept above it.
    let asc = (top_up + thick).max(b.asc);
    let desc = b.desc.max((g.1 + g.2) * surd_scale - top_up);
    let em = style.scale();
    let mut surd_x = 0.0;
    let mut up = asc;
    let mut index_off = None;
    if let Some(i) = index {
        // The index sits in the crook of the surd, which moves over to
        // suit its width.
        let im = measure(i, f, INDEX_STYLE)?;
        let shift = 0.6 * (asc - desc);
        up = up.max(shift + im.asc);
        index_off = Some((5.0 / 18.0 * em, -shift));
        surd_x = im.w - 5.0 / 18.0 * em;
    }
    let body_x = surd_x + g.0 * surd_scale;
    Some(SqrtLayout {
        m: M { w: body_x + b.w, asc: up, desc },
        surd_x,
        face,
        surd_scale,
        surd_dy,
        join: join_per_em * surd_scale,
        rule_y: -(top_up - thick / 2.0),
        thick,
        body_x,
        index_off,
    })
}

/// A chosen delimiter: a glyph at some face and scale, centred on the
/// axis, or a plain bar for a tall `|`.
struct DelimChoice {
    face: Face,
    ch: char,
    scale: f32,
    adv: f32,
    asc_rel: f32,
    desc_rel: f32,
    /// Vertical bar thickness when `ch` is drawn as a rule (`face`
    /// unused then); zero for a glyph.
    bar_thick: f32,
}

/// The first delimiter (Main, then Size1 to Size4, each from the small
/// scales up) whose ink covers the body centred on the axis; taller
/// bodies scale Size4, and a tall `|` is a rule.
fn delim_choice(f: &mut Fonts, ch: char, style: Style, body_asc: f32, body_desc: f32) -> Option<DelimChoice> {
    let axis = style.axis();
    let max_dist = (body_asc - axis).max(body_desc + axis);
    // TeX lets a delimiter fall a little short. A body with no more than a
    // script on it keeps plain brackets, as `(x^2)` is set by hand.
    let target = (2.0 * max_dist * 0.901).max(2.0 * max_dist - 0.5);
    let centred = |face: Face, gch: char, sc: f32, g: (f32, f32, f32)| DelimChoice {
        face,
        ch: gch,
        scale: sc,
        adv: g.0 * sc,
        asc_rel: axis + (g.1 + g.2) * sc / 2.0,
        desc_rel: (g.1 + g.2) * sc / 2.0 - axis,
        bar_thick: 0.0,
    };
    if target <= 1.25 * style.scale() {
        let g = f.glyph(Face::Math, ch)?;
        return Some(centred(Face::Math, ch, style.scale(), g));
    }
    if ch != '|' {
        for sc in small_scales(style) {
            if let Some(g) = f.glyph(Face::Math, ch) {
                if (g.1 + g.2) * sc >= target {
                    return Some(centred(Face::Math, ch, sc, g));
                }
            }
        }
        for face in [Face::MathSize1, Face::MathSize2, Face::MathSize3, Face::MathSize4] {
            if let Some(g) = f.glyph(face, ch) {
                if g.1 + g.2 >= target {
                    return Some(centred(face, ch, 1.0, g));
                }
            }
        }
        let g = f.glyph(Face::MathSize4, ch)?;
        let sc = target / (g.1 + g.2);
        return Some(centred(Face::MathSize4, ch, sc, g));
    }
    for sc in small_scales(style) {
        if let Some(g) = f.glyph(Face::Math, '|') {
            if (g.1 + g.2) * sc >= target {
                return Some(centred(Face::Math, '|', sc, g));
            }
        }
    }
    let main = f.glyph(Face::Math, '|')?;
    Some(DelimChoice {
        face: Face::Math,
        ch: '|',
        scale: style.scale(),
        adv: main.0 * style.scale(),
        asc_rel: axis + target / 2.0,
        desc_rel: target / 2.0 - axis,
        bar_thick: RULE_THICK[0] * style.scale(),
    })
}

fn place(node: &Node, f: &mut Fonts, style: Style, x: f32, y: f32, out: &mut Layout) -> Option<()> {
    match node {
        Node::Run(runes) => {
            let s = style.scale();
            let mut pen = x;
            for r in runes {
                let res = resolve(f, r.pref, r.ch, style)?;
                let mut gy = y;
                if r.pref == Pref::Op {
                    gy = y - style.axis() - (res.desc - res.asc) * s / 2.0;
                }
                for &(face, gch) in &res.glyphs {
                    out.glyphs.push(Glyph { ch: gch, x: pen, y: gy, scale: s, face, src: r.src });
                }
                pen += res.adv * s;
            }
        }
        Node::Seq(items) => {
            let gaps = seq_gaps(items, style);
            let mut pen = x;
            for (i, it) in items.iter().enumerate() {
                pen += gaps[i];
                place(&it.node, f, style, pen, y, out)?;
                pen += measure(&it.node, f, style)?.w;
            }
        }
        Node::Frac { num, den, src } => {
            let l = frac_layout(num, den, f, style)?;
            place(num, f, style.frac_num(), x + (l.m.w - l.n.w) / 2.0, y - l.num_shift, out)?;
            place(den, f, style.frac_den(), x + (l.m.w - l.d.w) / 2.0, y + l.den_shift, out)?;
            let by = y - style.axis();
            out.rules.push(Rule { x1: x + FRAC_SIDE, y1: by, x2: x + l.m.w - FRAC_SIDE, y2: by, thick: l.rule_w, src: src.clone() });
        }
        Node::Sqrt { body, index, src, range } => {
            let l = sqrt_layout(body, index, f, style)?;
            if let (Some(i), Some((dx, dy))) = (index, l.index_off) {
                place(i, f, INDEX_STYLE, x + dx, y + dy, out)?;
            }
            out.glyphs.push(Glyph { ch: '√', x: x + l.surd_x, y: y + l.surd_dy, scale: l.surd_scale, face: l.face, src: *src });
            place(body, f, style.cramp(), x + l.body_x, y, out)?;
            out.rules.push(Rule { x1: x + l.surd_x + l.join, y1: y + l.rule_y, x2: x + l.m.w, y2: y + l.rule_y, thick: l.thick, src: range.clone() });
        }
        Node::Script { base, sup, sub } => {
            let l = script_layout(base, sup, sub, f, style)?;
            place(base, f, style, x + l.base_off.0, y + l.base_off.1, out)?;
            if let (Some(s), Some((dx, dy))) = (sup, l.sup_off) {
                place(s, f, style.sup(), x + dx, y + dy, out)?;
            }
            if let (Some(s), Some((dx, dy))) = (sub, l.sub_off) {
                place(s, f, style.sub(), x + dx, y + dy, out)?;
            }
        }
        Node::Under { base, sub } => {
            let l = under_layout(base, sub, f, style)?;
            let b = measure(base, f, style)?;
            let s = measure(sub, f, style.sub())?;
            place(base, f, style, x + (l.m.w - b.w) / 2.0, y, out)?;
            place(sub, f, style.sub(), x + (l.m.w - s.w) / 2.0, y + l.sub_dy, out)?;
        }
        Node::Delim { open, body, close } => {
            let b = measure(body, f, style)?;
            let mut pen = x;
            let emit = |dg: &DelimGlyph, pen: f32, out: &mut Layout, f: &mut Fonts| -> Option<f32> {
                let c = delim_choice(f, dg.ch, style, b.asc, b.desc)?;
                if c.bar_thick > 0.0 {
                    let cx = pen + c.adv / 2.0;
                    out.rules.push(Rule { x1: cx, y1: y - c.asc_rel, x2: cx, y2: y + c.desc_rel, thick: c.bar_thick, src: Some(dg.src.unwrap_or(0)..dg.src.unwrap_or(0) + 1) });
                } else {
                    let g = f.glyph(c.face, c.ch)?;
                    let gy = y - c.asc_rel + g.1 * c.scale;
                    out.glyphs.push(Glyph { ch: c.ch, x: pen, y: gy, scale: c.scale, face: c.face, src: dg.src });
                }
                Some(pen + c.adv)
            };
            if let Some(dg) = open {
                pen = emit(dg, pen, out, f)?;
            }
            place(body, f, style, pen, y, out)?;
            pen += b.w;
            if let Some(dg) = close {
                emit(dg, pen, out, f)?;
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

/// One written glyph with its face wish and source character.
fn one(ch: char, pref: Pref, src: usize) -> Node {
    Node::Run(vec![Rune { ch, pref, src: Some(src) }])
}

/// Written glyphs of `text` in a row, the first from `start`, each next
/// character one further along, as the source has them.
fn word_run(text: &str, pref: Pref, start: usize) -> Node {
    Node::Run(text.chars().enumerate().map(|(i, ch)| Rune { ch, pref, src: Some(start + i) }).collect())
}

/// Whether a short word is variables written together (`dx`, `xy`, `abc`)
/// rather than English.
fn letters(w: &str) -> bool {
    const WORDS: [&str; 26] = ["am", "an", "as", "at", "be", "by", "do", "go", "he", "if", "in", "is", "it", "me", "my", "no", "of", "on", "or", "so", "to", "up", "us", "we", "vs", "ok"];
    w == "abc" || w == "xyz" || w.len() == 2 && !WORDS.contains(&w.to_ascii_lowercase().as_str())
}

/// What a pair of round brackets holds when they are all there is: the
/// fraction bar already groups it.
fn unwrapped(node: Node) -> Node {
    match node {
        Node::Delim { open: Some(DelimGlyph { ch: '(', .. }), body, close: Some(DelimGlyph { ch: ')', .. }) } => *body,
        other => other,
    }
}

/// Written glyphs with a source index per glyph (converted digits keep
/// the index of the character they were converted from).
fn run_srcs(glyphs: &[(char, usize)], pref: Pref) -> Node {
    Node::Run(glyphs.iter().map(|&(ch, src)| Rune { ch, pref, src: Some(src) }).collect())
}

/// The first source character of a node, for a fraction bar's range.
fn node_start(node: &Node) -> Option<usize> {
    match node {
        Node::Run(runes) => runes.first().and_then(|r| r.src),
        Node::Seq(items) => items.first().and_then(|i| node_start(&i.node)),
        Node::Frac { src, .. } => src.as_ref().map(|r| r.start),
        Node::Sqrt { range, src, .. } => range.as_ref().map(|r| r.start).or(*src),
        Node::Script { base, .. } => node_start(base),
        Node::Under { base, .. } => node_start(base),
        Node::Delim { open, .. } => open.and_then(|d| d.src),
    }
}

/// One past the last source character of a node.
fn node_end(node: &Node) -> Option<usize> {
    match node {
        Node::Run(runes) => runes.last().and_then(|r| r.src).map(|s| s + 1),
        Node::Seq(items) => items.last().and_then(|i| node_end(&i.node)),
        Node::Frac { src, .. } => src.as_ref().map(|r| r.end),
        Node::Sqrt { range, .. } => range.as_ref().map(|r| r.end),
        Node::Script { base, sup, sub } => [node_end(base), sup.as_deref().and_then(node_end), sub.as_deref().and_then(node_end)].into_iter().flatten().max(),
        Node::Under { base, sub } => [node_end(base), node_end(sub)].into_iter().flatten().max(),
        Node::Delim { close, body, .. } => close.and_then(|d| d.src).map(|s| s + 1).or_else(|| node_end(body)),
    }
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
    match node {
        Node::Run(runes) => runes.len() > 1 && runes.iter().all(|r| r.ch.is_ascii_alphabetic()),
        Node::Script { base, .. } => bare_word(base),
        Node::Seq(items) => {
            // A function call (`sin(x)`, `log_2(x)`) is one factor already.
            let func_call = items.len() == 2 && matches!(items[1].cls, Cls::Ord) && matches!(&items[1].node, Node::Delim { open: Some(dg), .. } if dg.ch == '(');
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
        Node::Frac { .. } | Node::Sqrt { .. } | Node::Delim { .. } => false,
    }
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

    /// Whether a typed `*` here is better left out, as a book would: `2*x` is
    /// `2x` and `2x*(x+1)` is `2x(x+1)`. It stays before a digit, where
    /// `2 3` would be another number, between two of one letter, and between
    /// a function's letter and a bracket, which would read as its value.
    fn star_unsaid(&self) -> bool {
        let near = |mut at: usize, step: isize| loop {
            at = at.checked_add_signed(step)?;
            match self.s.get(at)? {
                ' ' => {}
                c => break Some((at, *c)),
            }
        };
        let (Some((at, before)), Some((_, after))) = (near(self.at, -1), near(self.at, 1)) else { return false };
        let lone = before.is_alphabetic() && at.checked_sub(1).and_then(|i| self.s.get(i)).is_none_or(|c| !c.is_alphabetic());
        (after.is_alphabetic() || after == '(') && !(lone && (after == before || after == '(' && "fghFGH".contains(before)))
    }

    fn seq(&mut self, stops: &[char]) -> Option<Node> {
        let mut items: Vec<Item> = Vec::new();
        let mut operand = true;
        loop {
            self.space();
            if self.stopped(stops) {
                break;
            }
            let c = self.peek()?;
            // Operators written as commands bind between factors.
            if c == '\\' {
                if let Some((node, cls)) = self.command_op()? {
                    items.push(Item { node, cls });
                    operand = matches!(cls, Cls::Bin | Cls::Rel);
                    continue;
                }
            }
            if operand {
                if matches!(c, '×' | '*' | '·' | '÷') {
                    return None;
                }
                if c == '+' {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('+', Pref::Math, pos), cls: Cls::Tight });
                    continue;
                }
                if matches!(c, '-' | '−' | '–') {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('−', Pref::Math, pos), cls: Cls::Tight });
                    continue;
                }
                if self.relation().is_some() {
                    return None;
                }
            } else {
                let before = self.at;
                if let Some(rel) = self.relation() {
                    // A rewritten relation (`<=` as `≤`) sources its one
                    // glyph from its first written character.
                    items.push(Item { node: word_run(rel, Pref::Math, before), cls: Cls::Rel });
                    operand = true;
                    continue;
                }
            }
            match c {
                '+' if !operand => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('+', Pref::Math, pos), cls: Cls::Bin });
                    operand = true;
                }
                '-' | '−' | '–' if !operand => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('−', Pref::Math, pos), cls: Cls::Bin });
                    operand = true;
                }
                '*' if self.star_unsaid() => {
                    self.at += 1;
                    operand = true;
                }
                '×' | '*' => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('×', Pref::Math, pos), cls: Cls::Bin });
                    operand = true;
                }
                '·' => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('·', Pref::Math, pos), cls: Cls::Bin });
                    operand = true;
                }
                '÷' => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one('÷', Pref::Math, pos), cls: Cls::Bin });
                    operand = true;
                }
                '/' if !operand => {
                    self.at += 1;
                    let mut num = Vec::new();
                    // Units pop with their number, as the unit lane reads
                    // `60 km/h` as (60 km)/h, and a function call pops whole.
                    // Prefix and big operators stop the pop, so their body
                    // keeps the fraction. A leading sign stays outside, level
                    // with the bar, as `-x/y` is written by hand.
                    while matches!(items.last(), Some(i) if matches!(i.cls, Cls::Ord | Cls::Tight | Cls::Unit | Cls::Op) && !node_starts_with_sign(&i.node)) {
                        num.push(items.pop()?);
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
                        && matches!(num.first().map(|i| &i.node), Some(Node::Delim { open: Some(dg), .. }) if dg.ch == '(')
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
                    let sign = match self.peek() {
                        Some('+') => {
                            let pos = self.at;
                            self.at += 1;
                            Some(one('+', Pref::Math, pos))
                        }
                        Some('-' | '−' | '–') => {
                            let pos = self.at;
                            self.at += 1;
                            Some(one('−', Pref::Math, pos))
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
                    if matches!(&den, Node::Run(runes) if runes.len() == 1 && runes[0].ch.is_ascii_alphabetic() && runes[0].ch != 'x' && runes[0].ch != 'e') && self.peek() == Some('(') {
                        return None;
                    }
                    // A letter under a unit is a unit: the `h` of `60 km/h`.
                    let den = match den {
                        Node::Run(mut runes) if matches!(num.last().map(|i| &i.cls), Some(Cls::Unit)) => {
                            runes.iter_mut().for_each(|r| r.pref = Pref::Math);
                            Node::Run(runes)
                        }
                        other => other,
                    };
                    let den = match sign {
                        Some(s) => Node::Seq(vec![Item { node: s, cls: Cls::Tight }, Item { node: den, cls: Cls::Ord }]),
                        None => den,
                    };
                    let range = match (num.first().and_then(|i| node_start(&i.node)), node_end(&den)) {
                        (Some(a), Some(b)) => Some(a..b),
                        _ => None,
                    };
                    let num = match num.len() {
                        1 => num.remove(0).node,
                        _ => Node::Seq(num),
                    };
                    items.push(Item { node: Node::Frac { num: Box::new(unwrapped(num)), den: Box::new(unwrapped(den)), src: range }, cls: Cls::Ord });
                    operand = false;
                }
                ',' | ';' => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one(c, Pref::Math, pos), cls: Cls::Punct });
                    operand = true;
                }
                ':' => {
                    let pos = self.at;
                    self.at += 1;
                    items.push(Item { node: one(':', Pref::Math, pos), cls: Cls::Punct });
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
            '≈' => {
                self.at += 1;
                "≈"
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
            "cdot" => Some((one('·', Pref::Math, save), Cls::Bin)),
            "times" => Some((one('×', Pref::Math, save), Cls::Bin)),
            "div" => Some((one('÷', Pref::Math, save), Cls::Bin)),
            "le" | "leq" => Some((one('≤', Pref::Math, save), Cls::Rel)),
            "ge" | "geq" => Some((one('≥', Pref::Math, save), Cls::Rel)),
            "ne" | "neq" => Some((one('≠', Pref::Math, save), Cls::Rel)),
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
                    if matches!(&base, Node::Script { sup: Some(_), .. }) {
                        return None;
                    }
                    self.at += 1;
                    let sup = self.script(ScriptKind::Sup)?;
                    base = match base {
                        Node::Script { base: b, sup: None, sub } => Node::Script { base: b, sup: Some(Box::new(sup)), sub },
                        other => Node::Script { base: Box::new(other), sup: Some(Box::new(sup)), sub: None },
                    };
                }
                '_' => {
                    if matches!(&base, Node::Script { sub: Some(_), .. }) {
                        return None;
                    }
                    self.at += 1;
                    let sub = self.script(ScriptKind::Sub)?;
                    base = match base {
                        Node::Script { base: b, sup, sub: None } => Node::Script { base: b, sup, sub: Some(Box::new(sub)) },
                        other => Node::Script { base: Box::new(other), sup: None, sub: Some(Box::new(sub)) },
                    };
                }
                '\'' | '′' => {
                    let mut primes = Vec::new();
                    while matches!(self.peek(), Some('\'' | '′')) {
                        primes.push(('′', self.at));
                        self.at += 1;
                    }
                    base = Node::Script { base: Box::new(base), sup: Some(Box::new(run_srcs(&primes, Pref::Math))), sub: None };
                }
                '%' | '°' => {
                    let pos = self.at;
                    let c = self.bump()?;
                    base = Node::Seq(vec![
                        Item { node: base, cls: Cls::Ord },
                        Item { node: one(c, Pref::Math, pos), cls: Cls::Tight },
                    ]);
                }
                // A factorial mark, unless it begins `!=`.
                '!' if self.peek_at(1) != Some('=') => {
                    let pos = self.at;
                    self.at += 1;
                    base = Node::Seq(vec![
                        Item { node: base, cls: Cls::Ord },
                        Item { node: one('!', Pref::Math, pos), cls: Cls::Tight },
                    ]);
                }
                c if superscript_digit(c).is_some() => {
                    if matches!(&base, Node::Script { sup: Some(_), .. }) {
                        return None;
                    }
                    let mut digits = Vec::new();
                    while let Some(d) = self.peek().and_then(superscript_digit) {
                        digits.push((d, self.at));
                        self.at += 1;
                    }
                    base = match base {
                        Node::Script { base: b, sup: None, sub } => Node::Script { base: b, sup: Some(Box::new(run_srcs(&digits, Pref::Math))), sub },
                        other => Node::Script { base: Box::new(other), sup: Some(Box::new(run_srcs(&digits, Pref::Math))), sub: None },
                    };
                }
                c if subscript_digit(c).is_some() => {
                    if matches!(&base, Node::Script { sub: Some(_), .. }) {
                        return None;
                    }
                    let mut digits = Vec::new();
                    while let Some(d) = self.peek().and_then(subscript_digit) {
                        digits.push((d, self.at));
                        self.at += 1;
                    }
                    // As for ASCII `x_12`: an unbraced subscript is one
                    // digit here, many only as a log base.
                    if digits.len() > 1 {
                        return None;
                    }
                    base = match base {
                        Node::Script { base: b, sup, sub: None } => Node::Script { base: b, sup, sub: Some(Box::new(run_srcs(&digits, Pref::Math))) },
                        other => Node::Script { base: Box::new(other), sup: None, sub: Some(Box::new(run_srcs(&digits, Pref::Math))) },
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
            let start = self.at;
            self.at += 6;
            let num = Node::Run(vec![Rune { ch: 'd', pref: Pref::Italic, src: Some(start + 1) }]);
            let den = Node::Run(vec![
                Rune { ch: 'd', pref: Pref::Italic, src: Some(start + 3) },
                Rune { ch: 'x', pref: Pref::Italic, src: Some(start + 4) },
            ]);
            return Some(Node::Frac { num: Box::new(num), den: Box::new(den), src: Some(start..start + 6) });
        }
        if self.peek() != Some('d') {
            return None;
        }
        let start = self.at;
        let mut at = start + 1;
        let mut num = vec![('d', start)];
        if matches!(self.s.get(at), Some(c) if c.is_ascii_alphabetic()) && self.s.get(at + 1) == Some(&'/') {
            num.push((self.s[at], at));
            at += 1;
        }
        if self.s.get(at) != Some(&'/') || self.s.get(at + 1) != Some(&'d') {
            return None;
        }
        let var = *self.s.get(at + 2)?;
        if !var.is_ascii_alphabetic() || self.s.get(at + 3).is_some_and(|c| c.is_ascii_alphanumeric()) {
            return None;
        }
        let den = Node::Run(vec![
            Rune { ch: 'd', pref: Pref::Italic, src: Some(at + 1) },
            Rune { ch: var, pref: Pref::Italic, src: Some(at + 2) },
        ]);
        self.at = at + 3;
        Some(Node::Frac { num: Box::new(run_srcs(&num, Pref::Italic)), den: Box::new(den), src: Some(start..at + 3) })
    }

    /// `\frac{d}{dx}` (or `\frac{dy}{dx}`) as the same small stacked
    /// fraction. Only that exact shape counts, and only at a derivative
    /// boundary, as the checker admits it; anything else leaves the
    /// cursor untouched.
    fn frac_derivative(&mut self) -> Option<Node> {
        if !self.starts("\\frac") {
            return None;
        }
        let save = self.at;
        let attempt = (|| -> Option<Node> {
            self.at += 6;
            self.space();
            let braced = self.eat('{');
            let d1 = self.at;
            if self.bump()? != 'd' {
                return None;
            }
            // An optional dependent letter in the numerator: `\frac{dy}{dx}`.
            let mut dep: Option<(char, usize)> = None;
            if braced {
                if let Some(c) = self.peek() {
                    if c.is_ascii_alphabetic() {
                        let pos = self.at;
                        self.bump()?;
                        dep = Some((c, pos));
                    }
                }
            }
            if braced && !self.eat('}') {
                return None;
            }
            self.space();
            let braced = self.eat('{');
            let d2 = self.at;
            if self.bump()? != 'd' {
                return None;
            }
            let var_pos = self.at;
            let var = self.bump()?;
            if !var.is_ascii_alphabetic() {
                return None;
            }
            if braced && !self.eat('}') {
                return None;
            }
            let end = self.at;
            let boundary = match self.peek() {
                None => true,
                Some(c) => c.is_whitespace() || "([{=".contains(c),
            };
            boundary.then(|| {
                let mut num_runes = vec![Rune { ch: 'd', pref: Pref::Italic, src: Some(d1) }];
                if let Some((c, pos)) = dep {
                    num_runes.push(Rune { ch: c, pref: Pref::Italic, src: Some(pos) });
                }
                let num = Node::Run(num_runes);
                let den = Node::Run(vec![
                    Rune { ch: 'd', pref: Pref::Italic, src: Some(d2) },
                    Rune { ch: var, pref: Pref::Italic, src: Some(var_pos) },
                ]);
                Node::Frac { num: Box::new(num), den: Box::new(den), src: Some(save..end) }
            })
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
                let pos = self.at;
                self.at += 1;
                let node = self.script_term(kind)?;
                Some(Node::Seq(vec![Item { node: one('+', Pref::Math, pos), cls: Cls::Tight }, Item { node, cls: Cls::Ord }]))
            }
            '-' | '−' | '–' => {
                let pos = self.at;
                self.at += 1;
                let node = self.script_term(kind)?;
                Some(Node::Seq(vec![Item { node: one('−', Pref::Math, pos), cls: Cls::Tight }, Item { node, cls: Cls::Ord }]))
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
                let start = self.at;
                let n = self.number()?;
                Some((word_run(&n, Pref::Math, start), Some(n)))
            }
            c if superscript_digit(c).is_some() || subscript_digit(c).is_some() => {
                let mut digits = Vec::new();
                while let Some(c) = self.peek() {
                    match superscript_digit(c).or_else(|| subscript_digit(c)) {
                        Some(d) => {
                            digits.push((d, self.at));
                            self.at += 1;
                        }
                        None => break,
                    }
                }
                let text: String = digits.iter().map(|(d, _)| *d).collect();
                Some((run_srcs(&digits, Pref::Math), Some(text)))
            }
            'π' => {
                let pos = self.at;
                self.at += 1;
                Some((one('π', Pref::Italic, pos), None))
            }
            '∞' => {
                let pos = self.at;
                self.at += 1;
                Some((one('∞', Pref::Math, pos), None))
            }
            c if c.is_ascii_alphabetic() => {
                let start = self.at;
                let w = self.word();
                match w.as_str() {
                    _ if greek(&w).is_some() => Some((one(greek(&w)?, Pref::Italic, start), None)),
                    "inf" | "infinity" => Some((one('∞', Pref::Math, start), None)),
                    _ if w.chars().count() == 1 => Some((one(w.chars().next().unwrap(), Pref::Italic, start), None)),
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
        let open_pos = self.at;
        self.at += 1;
        let body = self.parse_seq(&[close])?;
        if self.starts("\\right") {
            self.at += "\\right".chars().count();
            self.space();
        }
        let close_pos = self.at;
        if !self.eat(close) {
            return None;
        }
        Some(Node::Delim {
            open: Some(DelimGlyph { ch: open, src: Some(open_pos) }),
            body: Box::new(body),
            close: Some(DelimGlyph { ch: close, src: Some(close_pos) }),
        })
    }

    /// The `√` after any index, over a group or one factor. `src` is
    /// where the sign was written (its first character, for a word or
    /// a leading index digit).
    fn radical(&mut self, index: Option<Node>, src: Option<usize>) -> Option<Node> {
        self.enter()?;
        let out = self.radical_inner(index, src);
        self.leave();
        out
    }

    fn radical_inner(&mut self, index: Option<Node>, src: Option<usize>) -> Option<Node> {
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
        let range = src.map(|a| a..self.at);
        Some(Node::Sqrt { body: Box::new(body), index: index.map(Box::new), src, range })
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
    /// The source spots of the marker's `-` and `1` glyphs, if the
    /// inverse marker is here: the `-` glyph stands for the whole
    /// marker's first character, the `1` for its own character.
    fn inverse_marker(&mut self) -> Option<(usize, usize)> {
        let rest = &self.s[self.at..];
        let (width, one_at) = if rest.starts_with(&['⁻', '¹']) {
            (2, 1)
        } else if rest.starts_with(&['^', '-', '1']) || rest.starts_with(&['^', '−', '1']) {
            (3, 2)
        } else if rest.starts_with(&['^', '(', '-', '1', ')']) || rest.starts_with(&['^', '(', '−', '1', ')']) {
            (5, 3)
        } else {
            return None;
        };
        let out = (self.at, self.at + one_at);
        self.at += width;
        Some(out)
    }

    /// A function name with its argument group, when one follows directly.
    /// `name_start` is where the name's first letter was written.
    fn function(&mut self, name: &str, cls: Cls, name_start: usize) -> Option<(Node, Cls)> {
        let mut node = word_run(name, Pref::Math, name_start);
        let save = self.at;
        self.space();
        if matches!(name, "sin" | "cos" | "tan") {
            if let Some((minus_src, one_src)) = self.inverse_marker() {
                // Only the inverse reading, and only with its `(...)`
                // argument, exactly where the checker reads it so.
                self.space();
                if self.peek() != Some('(') {
                    return None;
                }
                let sup = Node::Run(vec![
                    Rune { ch: '−', pref: Pref::Math, src: Some(minus_src) },
                    Rune { ch: '1', pref: Pref::Math, src: Some(one_src) },
                ]);
                node = Node::Script { base: Box::new(node), sup: Some(Box::new(sup)), sub: None };
                self.space();
                if self.peek() == Some('(') {
                    let (arg, _) = self.primary()?;
                    node = Node::Seq(vec![Item { node, cls: Cls::Ord }, Item { node: arg, cls: Cls::Ord }]);
                }
                return Some((node, cls));
            }
        }
        if self.peek() == Some('^') && name != "log" {
            if matches!(name, "asin" | "acos" | "atan" | "arcsin" | "arccos" | "arctan") {
                return None;
            }
            // `^-1` on any other name is not the checker's inverse
            // marker; the parenthesised spelling would otherwise slip
            // through `script` as a plain superscript.
            if !matches!(name, "sin" | "cos" | "tan") {
                let at = self.at;
                if self.inverse_marker().is_some() {
                    return None;
                }
                self.at = at;
            }
            self.at += 1;
            let sup = self.script(ScriptKind::Sup)?;
            node = Node::Script { base: Box::new(node), sup: Some(Box::new(sup)), sub: None };
        } else if self.peek() == Some('_') && name == "log" {
            self.at += 1;
            let sub = self.script(ScriptKind::LogSub)?;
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
        let out = self.primary_inner();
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
                let open_pos = self.at;
                self.at += 1;
                let body = self.parse_seq(&['}'])?;
                let close_pos = self.at;
                if !self.eat('}') {
                    return None;
                }
                Some((Node::Delim { open: Some(DelimGlyph { ch: '{', src: Some(open_pos) }), body: Box::new(body), close: Some(DelimGlyph { ch: '}', src: Some(close_pos) }) }, Cls::Ord))
            }
            '|' => {
                // An evaluation bar (`F|_a^b`) against an absolute
                // value (`|x|`): a bar whose script starts right
                // after it closes a preceding value, so it stands
                // alone and the script wrapper sets its bounds.
                let start = self.at;
                let mut probe = start + 1;
                while self.s.get(probe).is_some_and(|c| *c == ' ' || *c == '\t') {
                    probe += 1;
                }
                if matches!(self.s.get(probe), Some('_' | '^')) {
                    self.at += 1;
                    return Some((Node::Delim {
                        open: None,
                        body: Box::new(Node::Seq(Vec::new())),
                        close: Some(DelimGlyph { ch: '|', src: Some(start) }),
                    }, Cls::Ord));
                }
                let inner = self.delimited('|', '|')?;
                Some((inner, Cls::Ord))
            }
            '√' => {
                let pos = self.at;
                self.at += 1;
                let index = self.root_index()?;
                Some((self.radical(index, Some(pos))?, Cls::Ord))
            }
            c if superscript_digit(c).is_some() => {
                // A leading superscript only belongs to a root index: ³√x.
                let mut digits = Vec::new();
                while let Some(d) = self.peek().and_then(superscript_digit) {
                    digits.push((d, self.at));
                    self.at += 1;
                }
                if self.peek() != Some('√') {
                    return None;
                }
                self.at += 1;
                let start = digits.first().map(|d| d.1);
                Some((self.radical(Some(run_srcs(&digits, Pref::Math)), start)?, Cls::Ord))
            }
            c if c.is_ascii_digit() || c == '.' => {
                let start = self.at;
                let n = self.number()?;
                Some((word_run(&n, Pref::Math, start), Cls::Ord))
            }
            '\\' => self.backslash(),
            'π' => {
                let pos = self.at;
                self.at += 1;
                Some((one('π', Pref::Italic, pos), Cls::Ord))
            }
            '∞' => {
                let pos = self.at;
                self.at += 1;
                Some((one('∞', Pref::Math, pos), Cls::Ord))
            }
            '∫' => {
                let pos = self.at;
                self.at += 1;
                Some((one('∫', Pref::Op, pos), Cls::Big))
            }
            '∑' => {
                let pos = self.at;
                self.at += 1;
                Some((one('∑', Pref::Op, pos), Cls::Big))
            }
            c if c.is_ascii_alphabetic() => {
                let start = self.at;
                let w = self.word();
                self.named(&w, start)
            }
            c if c.is_alphabetic() => {
                let pos = self.at;
                self.at += 1;
                let pref = if c.is_lowercase() { Pref::Italic } else { Pref::Math };
                Some((one(c, pref, pos), Cls::Ord))
            }
            _ => None,
        }
    }

    /// A word in a transcript: a function, a symbol, a unit, one variable,
    /// or a stretch of upright text (the claims spelled out in words).
    fn named(&mut self, w: &str, start: usize) -> Option<(Node, Cls)> {
        match w {
            "sin" | "cos" | "tan" | "sec" | "csc" | "cot" | "ln" | "exp" | "log" | "asin" | "acos" | "atan" | "arcsin" | "arccos" | "arctan" => self.function(w, Cls::Op, start),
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
                        Some((Node::Sqrt { body: Box::new(body), index: index.map(Box::new), src: Some(start), range: Some(start..self.at) }, Cls::Ord))
                    }
                    _ => None,
                }
            }
            "abs" => {
                self.space();
                let paren = self.at;
                if !self.eat('(') {
                    return None;
                }
                let body = self.parse_seq(&[')'])?;
                if !self.eat(')') {
                    return None;
                }
                Some((Node::Delim { open: Some(DelimGlyph { ch: '|', src: Some(start) }), body: Box::new(body), close: Some(DelimGlyph { ch: '|', src: Some(paren) }) }, Cls::Ord))
            }
            "int" => Some((one('∫', Pref::Op, start), Cls::Big)),
            "sum" => Some((one('∑', Pref::Op, start), Cls::Big)),
            "lim" => {
                let mut node = word_run("lim", Pref::Math, start);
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
            w if greek(w).is_some() => Some((one(greek(w)?, Pref::Italic, start), Cls::Ord)),
            "inf" | "infinity" => Some((one('∞', Pref::Math, start), Cls::Ord)),
            "deg" | "degree" | "degrees" => Some((one('°', Pref::Math, start), Cls::Tight)),
            "rad" | "radian" | "radians" => Some((word_run("rad", Pref::Math, start), Cls::Unit)),
            "cm" | "mm" | "km" | "dm" | "nm" | "ms" | "kg" | "mg" | "ml" | "min" | "hz" | "khz" | "mhz" | "pa" | "kpa" | "mpa" | "kj" | "kw" => Some((word_run(w, Pref::Math, start), Cls::Unit)),
            _ if w.chars().count() == 1 => Some((one(w.chars().next().unwrap(), Pref::Italic, start), Cls::Ord)),
            // Letters side by side are a product; anything else is a word.
            _ if letters(w) => Some((word_run(w, Pref::Italic, start), Cls::Text)),
            _ => Some((word_run(w, Pref::Math, start), Cls::Text)),
        }
    }

    /// One `\command` primary. Operators were already taken by the sequence;
    /// what remains is fractions, roots, symbols and big operators.
    fn backslash(&mut self) -> Option<(Node, Cls)> {
        let start = self.at;
        self.at += 1;
        let name = self.word();
        match name.as_str() {
            "frac" | "dfrac" | "tfrac" => {
                let num = self.tex_arg()?;
                let den = self.tex_arg()?;
                Some((Node::Frac { num: Box::new(num), den: Box::new(den), src: Some(start..self.at) }, Cls::Ord))
            }
            "sqrt" => {
                let index = self.root_index()?;
                let body = self.tex_arg()?;
                Some((Node::Sqrt { body: Box::new(body), index: index.map(Box::new), src: Some(start), range: Some(start..self.at) }, Cls::Ord))
            }
            w if greek(w).is_some() => Some((one(greek(w)?, Pref::Italic, start), Cls::Ord)),
            "infty" => Some((one('∞', Pref::Math, start), Cls::Ord)),
            "int" => Some((one('∫', Pref::Op, start), Cls::Big)),
            "sum" => Some((one('∑', Pref::Op, start), Cls::Big)),
            "lim" => self.named("lim", start + 1),
            "sin" | "cos" | "tan" | "sec" | "csc" | "cot" | "ln" | "exp" | "log" | "asin" | "acos" | "atan" | "arcsin" | "arccos" | "arctan" => self.function(&name, Cls::Op, start + 1),
            "left" => {
                self.space();
                let open_pos = self.at;
                match self.bump()? {
                    '(' | '[' | '|' => {
                        // Put the bracket back: `delimited` expects the
                        // cursor on it, and sizes both delimiters.
                        self.at -= 1;
                        let close = match self.peek()? {
                            '(' => ')',
                            '[' => ']',
                            _ => '|',
                        };
                        Some((self.delimited(self.peek()?, close)?, Cls::Ord))
                    }
                    '{' => {
                        let body = self.parse_seq(&['}'])?;
                        if self.starts("\\right") {
                            self.at += "\\right".chars().count();
                            self.space();
                        }
                        let close_pos = self.at;
                        if !self.eat('}') {
                            return None;
                        }
                        Some((Node::Delim { open: Some(DelimGlyph { ch: '{', src: Some(open_pos) }), body: Box::new(body), close: Some(DelimGlyph { ch: '}', src: Some(close_pos) }) }, Cls::Ord))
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
                let start = self.at;
                let n = self.number()?;
                Some(word_run(&n, Pref::Math, start))
            }
            'π' => {
                let pos = self.at;
                self.at += 1;
                Some(one('π', Pref::Italic, pos))
            }
            c if c.is_ascii_alphabetic() => {
                let start = self.at;
                let w = self.word();
                match w.as_str() {
                    _ if greek(&w).is_some() => Some(one(greek(&w)?, Pref::Italic, start)),
                    "inf" | "infinity" => Some(one('∞', Pref::Math, start)),
                    _ if w.chars().count() == 1 => Some(one(w.chars().next().unwrap(), Pref::Italic, start)),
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

    /// Advance width of one laid-out glyph, in em.
    fn adv_of(t: &Text, g: &Glyph) -> f32 {
        let mut f = Fonts { t, cache: HashMap::new() };
        f.glyph(g.face, g.ch).map(|m| m.0 * g.scale).unwrap_or(0.0)
    }

    /// The gap between glyph `i` and the one after it, in em.
    fn gap_after(text: &str, i: usize) -> f32 {
        let t = Text::default();
        let l = layout(text, &t).unwrap();
        l.glyphs[i + 1].x - (l.glyphs[i].x + adv_of(&t, &l.glyphs[i]))
    }

    fn near(a: f32, b: f32) -> bool {
        (a - b).abs() < 0.02
    }

    /// Every character stands where KaTeX puts it. The table was measured
    /// in a browser with `tests/katex/measure.html`, which says how to make
    /// it again. Delimiters and root signs KaTeX draws as pictures are not
    /// in it, and are passed over here.
    #[test]
    fn a_postfix_sign_goes_over_the_bar() {
        let t = Text::default();
        for (text, n) in [("90°/2", 4), ("3!/2", 3)] {
            let l = layout(text, &t).unwrap();
            assert_eq!(l.glyphs.len(), n, "{text}");
            assert!(l.glyphs[..n - 1].iter().all(|g| g.y < -0.5), "{text}: all of it is the numerator");
        }
    }

    #[test]
    fn characters_stand_where_katex_puts_them() {
        const FAR: f32 = 0.03;
        let t = Text::default();
        let mut off = Vec::new();
        for line in include_str!("../tests/katex/positions.tsv").lines() {
            let mut cells = line.split('\t');
            let text = cells.next().unwrap();
            let mut theirs: Vec<(char, f32, f32)> = cells
                .map(|c| {
                    let mut c = c.split(' ');
                    (c.next().unwrap().chars().next().unwrap(), c.next().unwrap().parse().unwrap(), c.next().unwrap().parse().unwrap())
                })
                .collect();
            let lay = layout(text, &t).unwrap_or_else(|| panic!("{text} typesets"));
            let mut ours: Vec<(char, f32, f32)> = lay.glyphs.iter().map(|g| (if g.ch == '|' { '∣' } else { g.ch }, g.x, g.y)).collect();
            let order = |a: &(char, f32, f32), b: &(char, f32, f32)| a.0.cmp(&b.0).then(a.1.total_cmp(&b.1)).then(a.2.total_cmp(&b.2));
            theirs.sort_by(order);
            ours.sort_by(order);
            let known = |c: char| theirs.iter().any(|t| t.0 == c);
            ours.retain(|g| known(g.0));
            if ours.len() != theirs.len() {
                off.push(format!("{text}: {} characters, KaTeX has {}", ours.len(), theirs.len()));
                continue;
            }
            for (a, b) in ours.iter().zip(&theirs) {
                let (dx, dy) = (a.1 - b.1, a.2 - b.2);
                if dx.abs() > FAR || dy.abs() > FAR {
                    off.push(format!("{text}: {} is {dx:+.3} across and {dy:+.3} down from KaTeX", a.0));
                }
            }
        }
        assert!(off.is_empty(), "{}", off.join("\n"));
    }

    #[test]
    fn a_glyph_knows_which_character_it_came_from() {
        let text = " 2x/3 = 12";
        for g in &lay(text).glyphs {
            assert_eq!(text.chars().nth(g.src.unwrap()), Some(g.ch));
        }
        assert_eq!(lay(text).glyphs.last().unwrap().src, Some(9));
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
    fn operators_and_relations() {
        // `·` is drawn with the maths face's dot operator.
        assert_eq!(chars(&lay("a×b÷c·d")), "a×b÷c⋅d");
        assert_eq!(chars(&lay("3*4")), "3×4");
        assert_eq!(chars(&lay("x≤3")), "x≤3");
        assert_eq!(chars(&lay("x>=3")), "x≥3");
        // `≠` is built from `=` under the not overlay, both glyphs
        // sourced from the one written character.
        let l = lay("x≠3");
        assert_eq!(chars(&l), "x=\u{E020}3");
        assert!(l.glyphs[1..3].iter().all(|g| g.src == Some(1)), "{:?}", l.glyphs);
        let l = lay("x!=3");
        assert_eq!(chars(&l), "x=\u{E020}3");
        assert!(l.glyphs[1..3].iter().all(|g| g.src == Some(1)), "{:?}", l.glyphs);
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
        assert_eq!(chars(&l), "x2−1x−1");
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
        // The bar groups, so brackets round a whole side go; others stay.
        assert_eq!(chars(&lay("(x+1)/(x-1)")), "x+1x−1");
        assert_eq!(chars(&lay("1/(x+1)^2")), "1(x+1)2");
        assert_eq!(chars(&lay("2(x+1)/3")), "2(x+1)3");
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
        // The tall bracket is a larger size face, not a stretched small
        // one: compare full ink heights, not glyph scales.
        let ink = |g: &Glyph| {
            let t = Text::default();
            let m = t.glyph_em(g.face, g.ch).unwrap();
            (m.1 + m.2) * g.scale
        };
        let plain_l = lay("(x)");
        let tall_l = lay("((x^2)/(x))");
        let plain = glyph(&plain_l, '(');
        let tall = glyph(&tall_l, '(');
        assert!(ink(tall) > ink(plain), "taller inside, taller brackets: {plain:?} {tall:?}");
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
        // A typed star is left out where a book would leave it out.
        for (typed, set) in [("2*x", "2x"), ("2x*(x+1)", "2x(x+1)"), ("x * sin(x)", "xsin(x)"), ("3*2", "3×2"), ("x*x", "x×x"), ("f*(x)", "f×(x)"), ("2*2^3", "2×23")] {
            assert_eq!(chars(&lay(typed)), set, "{typed}");
        }
        assert_eq!(chars(&lay("\\pi")), "π");
        assert_eq!(lay("\\frac{d}{dx} (x^2)").rules.len(), 1);
        // A derivative with a dependent letter lays out as the same
        // stacked fraction, letter included.
        let l = lay("\\frac{dy}{dx} = -x/y");
        assert_eq!(l.rules.len(), 2);
        // Glyphs in emission order: numerator letters, then denominator.
        assert_eq!(chars(&lay("\\frac{dV}{dt}")), "dVdt");
        assert_eq!(chars(&lay("\\frac{dy}{dx}")), "dydx");
        assert_eq!(lay("\\frac{dV}{dt}").rules.len(), 1);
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
            // Merely not refusing is not enough: the layout must be
            // real, and every glyph must know its source character,
            // or ink matching could never be sure of it.
            let l = lay(s);
            assert!(!l.glyphs.is_empty() && l.width > 0.0 && l.ascent > 0.0, "{s}");
            assert!(l.glyphs.iter().all(|g| g.src.is_some()), "{s}: unsourced glyph");
        }
    }

    /// A line that carries on from the one above opens with its sign.
    #[test]
    fn a_continued_line_opens_with_its_sign() {
        let l = lay("= lim_{x->0} 1/(sqrt(x + 4) + 2)");
        assert_eq!(l.glyphs[0].src, Some(0));
        assert!(chars(&l).starts_with("=lim"), "{}", chars(&l));
        let (sign, l) = (glyph(&l, '='), glyph(&l, 'l'));
        assert!(l.x > sign.x + sign.scale * 0.9, "room after the sign");
        assert_eq!(chars(&lay("= [sin(x)]_0^{pi/2}")), "=[sin(x)]π20");
        assert_eq!(chars(&lay("<= 4")), "≤4");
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
            "\\gamma",
            "x = = 3",
            "=",
            "= = 3",
            "((x)",
            "x + * 2",
        ] {
            assert!(layout(s, &t).is_none(), "{s:?} must refuse");
        }
    }

    // ---- agreement with the checker's own parse ----

    use crate::math::{parse as checker_parse, Expr};

    fn run_text(node: &Node) -> Option<String> {
        if let Node::Run(runes) = node {
            Some(runes.iter().map(|r| r.ch).collect())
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
        match node {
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
        match node {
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
        match node {
            Node::Run(_) => {
                let t = run_text(node).unwrap();
                number_sexp(&t).unwrap_or(t)
            }
            Node::Seq(items) => mt_seq_sexp(items),
            Node::Frac { num: n, den: d, .. } => format!("(/ {} {})", mt_sexp(n), mt_sexp(d)),
            Node::Sqrt { body, index, .. } => match index {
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

    /// Variables and Greek take the italic face; digits, operators,
    /// brackets, function names and units stay upright.
    #[test]
    fn faces_follow_the_variables() {
        let l = lay("2x");
        assert_eq!(glyph(&l, '2').face, Face::Math);
        assert_eq!(glyph(&l, 'x').face, Face::MathItalic);
        let l = lay("sin(x)+θ");
        for c in ['s', 'i', 'n', '(', '+', ')'] {
            assert_eq!(glyph(&l, c).face, Face::Math, "{c}");
        }
        assert_eq!(glyph(&l, 'x').face, Face::MathItalic);
        assert_eq!(glyph(&l, 'θ').face, Face::MathItalic);
        assert_eq!(glyph(&lay("π"), 'π').face, Face::MathItalic);
        assert_eq!(glyph(&lay("pi"), 'π').face, Face::MathItalic);
        assert_eq!(glyph(&lay("α"), 'α').face, Face::MathItalic);
        assert_eq!(glyph(&lay("x≤3"), '≤').face, Face::Math);
        assert_eq!(glyph(&lay("int_1^2 1/x dx ≈ 0.693"), '≈').face, Face::Math);
        assert_eq!(glyph(&lay("60 km"), 'k').face, Face::Math);
        assert_eq!(glyph(&lay("60 km/h"), 'h').face, Face::Math);
        // Letters side by side are variables; words stay upright.
        assert_eq!(glyph(&lay("d/dx x"), 'd').face, Face::MathItalic);
        assert_eq!(glyph(&lay("xy=1"), 'y').face, Face::MathItalic);
        assert_eq!(glyph(&lay("x=1 or x=2"), 'o').face, Face::Math);
        assert_eq!(glyph(&lay("lim f(x)"), 'l').face, Face::Math);
        assert_eq!(glyph(&lay("x<∞"), '∞').face, Face::Math);
        // Big operators come from the size-2 face in display style.
        assert_eq!(lay("∑x").glyphs[0].face, Face::MathSize2);
        assert_eq!(lay("∫f(x)dx").glyphs[0].face, Face::MathSize2);
    }

    /// Inter-atom gaps are TeX's mu table at display size (1 quad is
    /// 1 em, so a mu is 1/18 em): thick 5, medium 4, thin 3.
    #[test]
    fn spacing_is_the_tex_mu_table() {
        let mu = 1.0 / 18.0;
        assert!(near(gap_after("x=1", 0), 5.0 * mu), "Ord-Rel thick");
        assert!(near(gap_after("x=1", 1), 5.0 * mu), "Rel-Ord thick");
        assert!(near(gap_after("x+1", 0), 4.0 * mu), "Ord-Bin medium");
        assert!(near(gap_after("x+1", 1), 4.0 * mu), "Bin-Ord medium");
        assert!(near(gap_after("x1", 0), 0.0), "Ord-Ord none");
        assert!(near(gap_after("(x,y)", 1), 0.0), "no space before a comma");
        assert!(near(gap_after("(x,y)", 2), 3.0 * mu), "Punct-Ord thin");
        assert!(near(gap_after("-x", 0), 0.0), "a unary minus hugs its operand");
        assert!(near(gap_after("x*-1", 1), 4.0 * mu), "Bin then unary: medium");
        assert!(near(gap_after("x*-1", 2), 0.0), "the unary minus hugs");
        // A bracket closes to what follows it, a called function too.
        assert!(near(gap_after("(x)+1", 2), 4.0 * mu), "Close-Bin medium");
        assert!(near(gap_after("f(x)=1", 3), 5.0 * mu), "Close-Rel thick");
        assert!(near(gap_after("sin(x)+1", 5), 4.0 * mu), "a call then +: medium");
        // A differential stands a thin space off the integrand.
        assert!(near(gap_after("∫3dx", 1), 3.0 * mu), "3 then dx: thin");
        // In script styles the tight table leaves binary operators bare.
        let l = lay("x^(a+b)");
        let plus = l.glyphs.iter().position(|g| g.ch == '+').unwrap();
        assert!(near(gap_after("x^(a+b)", plus - 1), 0.0), "tight before +");
        assert!(near(gap_after("x^(a+b)", plus), 0.0), "tight after +");
    }

    /// A top-level fraction is display style: its bar sits on the axis
    /// (a quarter em up), one rule thick, with the numerator baseline
    /// num1 above the axis and the denominator baseline denom1 below.
    #[test]
    fn fraction_bar_sits_on_the_axis() {
        let l = lay("1/2");
        assert_eq!(l.rules.len(), 1);
        let r = &l.rules[0];
        assert!(near(r.y1, -0.25) && near(r.y2, -0.25), "bar on the axis: {} {}", r.y1, r.y2);
        assert!(near(r.thick, 0.04), "one default rule thick: {}", r.thick);
        assert!(near(glyph(&l, '1').y, -0.677), "num1 up: {}", glyph(&l, '1').y);
        assert!(near(glyph(&l, '2').y, 0.686), "denom1 down: {}", glyph(&l, '2').y);
        assert_eq!(r.src, Some(0..3), "the bar knows the whole fraction");
        assert!((r.x1 - 0.12).abs() < 1e-3 && (l.width - r.x2 - 0.12).abs() < 1e-3, "air at both ends of the bar");
        // In a superscript the fraction is script style: smaller, and
        // its rule is the script rule thickness times the scale.
        let l = lay("x^(1/2)");
        assert!(near(glyph(&l, '1').scale, 0.5), "scriptscript numerator: {}", glyph(&l, '1').scale);
        assert!(l.rules[0].thick < 0.04, "script rule is thinner: {}", l.rules[0].thick);
    }

    /// Superscript baselines rise by sup1, subscripts drop by sub1;
    /// a superscript starts past the base's italic correction, a
    /// subscript does not.
    #[test]
    fn script_baselines_follow_the_constants() {
        let l = lay("x^2");
        assert!(near(glyph(&l, '2').y, -0.413), "sup1 up: {}", glyph(&l, '2').y);
        assert!(near(glyph(&l, '2').scale, 0.7), "script scale");
        let l = lay("x_2");
        assert!(near(glyph(&l, '2').y, 0.15), "sub1 down: {}", glyph(&l, '2').y);
        let t = Text::default();
        let l = lay("f^2");
        let adv_f = adv_of(&t, glyph(&l, 'f'));
        assert!((glyph(&l, '2').x - adv_f - 0.10764).abs() < 1e-3, "f's lean comes before its superscript");
        let l = lay("f_2");
        assert!((glyph(&l, '2').x - adv_f).abs() < 1e-3, "and not before its subscript");
        // An integral's upper limit clears the sign it leans into.
        let l = lay("∫_0^1 x");
        assert!((glyph(&l, '1').x - glyph(&l, '0').x - 0.44445).abs() < 1e-3);
        // Scriptscript is half size again.
        assert!(near(glyph(&lay("x^(y^2)"), '2').scale, 0.5));
    }

    /// Every vinculum starts inside its surd, never before it and
    /// never past its ink, and runs to the end of the body.
    #[test]
    fn the_vinculum_joins_the_surd() {
        let t = Text::default();
        for text in ["sqrt(x)", "sqrt(1/2)", "sqrt(sqrt(x+1)+2)", "sqrt[3](x)"] {
            let l = lay(text);
            let surds: Vec<&Glyph> = l.glyphs.iter().filter(|g| g.ch == '√').collect();
            assert!(!surds.is_empty(), "{text}");
            // Only the radicals' own rules: a rule whose source range
            // starts where a surd's does (fraction bars start inside).
            for r in l.rules.iter().filter(|r| (r.y1 - r.y2).abs() < 1e-6 && r.x2 > r.x1
                && surds.iter().any(|s| r.src.as_ref().is_some_and(|rg| rg.start == s.src.unwrap_or(usize::MAX)))) {
                let s = surds.iter().find(|s| r.x1 >= s.x && r.x1 < s.x + adv_of(&t, s) + 0.01)
                    .unwrap_or_else(|| panic!("{text}: rule at {} joins no surd", r.x1));
                let adv = adv_of(&t, s);
                assert!(r.x1 > s.x + 0.1 * adv, "{text}: rule starts at the glyph edge");
                // The join sits at the surd's top-right, at (or a hair
                // past) its advance; the body starts after it.
                assert!(r.x1 < s.x + adv + 0.05, "{text}: rule starts past the surd");
            }
        }
        // The rule knows the whole radical it stands for.
        assert_eq!(lay("sqrt(x)").rules[0].src, Some(0..7));
    }

    /// Delimiters and surds grow with their bodies; a tall `|` is a
    /// plain vertical rule.
    #[test]
    fn delimiters_grow_with_their_bodies() {
        let small_l = lay("(x)");
        let tall_l = lay("(1/2)");
        let (small, tall) = (glyph(&small_l, '('), glyph(&tall_l, '('));
        assert!(tall.face != small.face || tall.scale > small.scale,
            "a fraction needs taller brackets: {:?}/{} then {:?}/{}", small.face, small.scale, tall.face, tall.scale);
        assert_eq!(glyph(&lay("(x^2)"), '(').face, Face::Math, "a script alone keeps plain brackets");
        let outer = lay("((1/2))").glyphs.iter().filter(|g| g.ch == '(').map(|g| g.scale).collect::<Vec<_>>();
        assert!(outer[0] >= outer[1], "outer brackets at least inner: {outer:?}");
        let s1_l = lay("sqrt(x)");
        let s2_l = lay("sqrt(sqrt(x))");
        let (s1, s2) = (glyph(&s1_l, '√'), glyph(&s2_l, '√'));
        assert!(s2.face != s1.face || s2.scale >= s1.scale, "nested surds grow");
        let l = lay("sqrt(|1/2|)");
        assert!(l.rules.iter().any(|r| (r.x2 - r.x1).abs() < 1e-4 && (r.y2 - r.y1).abs() > 0.5),
            "a tall bar is a vertical rule: {:?}", l.rules);
    }

    /// Every drawn glyph sources to the first written character it
    /// stands for, through rewrites and scripts alike.
    #[test]
    fn src_is_exact_through_every_construct() {
        let srcs = |text: &str| lay(text).glyphs.iter().map(|g| g.src).collect::<Vec<_>>();
        assert_eq!(srcs("x<=3"), [Some(0), Some(1), Some(3)]);
        assert_eq!(srcs("a×b"), [Some(0), Some(1), Some(2)]);
        assert_eq!(srcs("sqrt(x)"), [Some(0), Some(5)]);
        assert_eq!(srcs("pi"), [Some(0)]);
        assert_eq!(srcs("x^2"), [Some(0), Some(2)]);
        assert_eq!(srcs("x²"), [Some(0), Some(1)]);
        assert_eq!(srcs("x^12"), [Some(0), Some(2), Some(3)]);
        // The index is placed before the surd it annotates.
        assert_eq!(srcs("sqrt[3](x)"), [Some(5), Some(0), Some(8)]);
        let l = lay("lim_{x->0} f(x)");
        assert!(l.glyphs.iter().any(|g| g.ch == 'x' && g.src == Some(5)), "limit x: {:?}", l.glyphs.iter().map(|g| (g.ch, g.src)).collect::<Vec<_>>());
        assert!(l.glyphs.iter().any(|g| g.ch == '→' && g.src == Some(6)), "the arrow sources to '-'");
        // No glyph is left sourceless in these lines.
        for text in ["∫_0^1 x^2 dx", "lim_{x->0} sin(x)/x = 1", "d/dx (x^2) = 2x"] {
            assert!(lay(text).glyphs.iter().all(|g| g.src.is_some()), "{text}");
        }
    }

    /// Limits sit centred: under `lim`, and over and under a display
    /// `∑`.
    #[test]
    fn limits_are_centred() {
        let t = Text::default();
        let l = lay("lim_{x->0} f(x)");
        let m = glyph(&l, 'm');
        let lim_w = m.x + adv_of(&t, m);
        let sub: Vec<&Glyph> = l.glyphs.iter().filter(|g| g.src.is_some_and(|s| (5..9).contains(&s))).collect();
        assert!(!sub.is_empty());
        let centre = (sub[0].x + sub.last().unwrap().x + adv_of(&t, sub.last().unwrap())) / 2.0;
        assert!(near(centre, lim_w / 2.0), "limit centred under lim: {centre} vs {}", lim_w / 2.0);
        let l = lay("∑_{i=1}^n x");
        let s = glyph(&l, '∑');
        let adv = adv_of(&t, s);
        let sup = l.glyphs.iter().find(|g| g.ch == 'n').unwrap();
        assert!(near(sup.x + adv_of(&t, sup) / 2.0, adv / 2.0), "superscript centred over ∑");
        let sub1 = l.glyphs.iter().find(|g| g.ch == 'i').unwrap();
        assert!(sub1.x >= 0.0 && sub1.x < adv, "subscript under the ∑");
    }

    /// Evaluation brackets and bars set with their bounds as scripts
    /// on the closing delimiter, while an absolute value keeps its
    /// pair.
    #[test]
    fn evaluation_brackets_are_set() {
        for (text, close) in [("[x^3/3]_0^2", ']'), ("x^3/3|_0^2", '|')] {
            let l = lay(text);
            let bar = glyph(&l, close);
            let lo = l.glyphs.iter().find(|g| g.ch == '0').unwrap();
            let hi = l.glyphs.iter().find(|g| g.ch == '2').unwrap();
            assert!(lo.x >= bar.x && hi.x >= bar.x, "{text}: bounds sit past the {close}");
            assert!(hi.y < lo.y, "{text}: the upper bound sits above the lower");
            assert!(l.glyphs.iter().all(|g| g.src.is_some()), "{text}: every glyph sourced");
        }
        let l = lay("|x-1|");
        assert_eq!(l.glyphs.iter().filter(|g| g.ch == '|').count(), 2, "an absolute value keeps its pair");
        // Both spellings also set inside a judged line, bounds sourced
        // to their own characters.
        for text in ["[x^3/3]_0^2 = 8/3", "x^3/3|_0^2 = 8/3"] {
            let l = lay(text);
            let lo = l.glyphs.iter().find(|g| g.ch == '0').unwrap();
            assert_eq!(lo.src, Some(text.find("_0").unwrap() + 1), "{text}");
        }
    }

}
