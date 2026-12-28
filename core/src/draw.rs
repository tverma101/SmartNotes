//! What the GPU draws: one flat list of shapes, plus the glyph atlas.
use crate::theme::{alpha, dim, Rgba, CARD, INK, PICK, TEXT};
use crate::model::Id;
use crate::store::Bitmap;
use bytemuck::{Pod, Zeroable};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::OnceLock;

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug)]
pub struct Shape {
    pub a: [f32; 4],
    pub b: [f32; 4],
    pub fill: Rgba,
    pub edge: Rgba,
    pub kind: u32,
    pub pad: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Default, Serialize, Deserialize)]
pub struct Rect {
    pub x: f32,
    pub y: f32,
    pub w: f32,
    pub h: f32,
}

pub const fn rect(x: f32, y: f32, w: f32, h: f32) -> Rect {
    Rect { x, y, w, h }
}

impl Rect {
    pub fn right(&self) -> f32 {
        self.x + self.w
    }
    pub fn bottom(&self) -> f32 {
        self.y + self.h
    }
    pub fn has(&self, x: f32, y: f32) -> bool {
        x >= self.x && x < self.right() && y >= self.y && y < self.bottom()
    }
    pub fn grow(&self, d: f32) -> Rect {
        rect(self.x - d, self.y - d, self.w + 2.0 * d, self.h + 2.0 * d)
    }
    pub fn union(&self, o: &Rect) -> Rect {
        let (x, y) = (self.x.min(o.x), self.y.min(o.y));
        rect(x, y, self.right().max(o.right()) - x, self.bottom().max(o.bottom()) - y)
    }
    pub fn overlaps(&self, o: &Rect) -> bool {
        self.x < o.right() && o.x < self.right() && self.y < o.bottom() && o.y < self.bottom()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Face {
    Regular,
    SemiBold,
    /// KaTeX Main upright serif (digits, operators, delimiters, function names).
    Math,
    /// KaTeX Math italic serif (variables and Greek math symbols).
    MathItalic,
}

/// How thick outlines are, and how far blocks peek out.
pub const EDGE: f32 = 1.5;
pub const POP: f32 = 7.0;

/// A list of shapes sharing one coordinate system.
#[derive(Default)]
pub struct Layer {
    pub shapes: Vec<Shape>,
    /// Device pixels per unit.
    pub scale: f32,
    /// Land rectangles and text on whole pixels.
    pub snap: bool,
    /// How many times centered text measured its own width, for tests.
    #[cfg(test)]
    pub(crate) measured: usize,
}

impl Layer {
    pub fn clear(&mut self, scale: f32, snap: bool) {
        self.shapes.clear();
        self.scale = scale;
        self.snap = snap;
    }
    /// Swaps the app's own colours for their dark ones.
    pub fn dim(&mut self) {
        for s in &mut self.shapes {
            (s.fill, s.edge) = (dim(s.fill), dim(s.edge));
        }
    }
    fn px(&self, v: f32) -> f32 {
        if self.snap { (v * self.scale).round() / self.scale } else { v }
    }
    fn snapped(&self, r: Rect) -> [f32; 4] {
        let (x, y) = (self.px(r.x), self.px(r.y));
        [x, y, self.px(r.right()) - x, self.px(r.bottom()) - y]
    }
    fn push(&mut self, kind: u32, a: [f32; 4], b: [f32; 4], fill: Rgba, edge: Rgba) {
        self.shapes.push(Shape { a, b, fill, edge, kind, pad: 0 });
    }
    pub fn fill(&mut self, r: Rect, c: Rgba) {
        let a = self.snapped(r);
        self.push(0, a, [0.0; 4], c, c);
    }
    pub fn round(&mut self, r: Rect, radius: f32, border: f32, c: Rgba, edge: Rgba) {
        let a = self.snapped(r);
        self.push(0, a, [radius, border, 0.0, 0.0], c, edge);
    }
    pub fn frame(&mut self, r: Rect, border: f32, c: Rgba, edge: Rgba) {
        self.round(r, 0.0, border, c, edge);
    }
    /// A soft shadow under a rounded box.
    pub fn shadow(&mut self, r: Rect, radius: f32, blur: f32, c: Rgba) {
        self.push(6, [r.x, r.y, r.w, r.h], [radius, blur, 0.0, 0.0], c, c);
    }
    /// A raised surface.
    pub fn raised(&mut self, r: Rect, radius: f32, c: Rgba) {
        self.shadow(rect(r.x, r.y + 6.0, r.w, r.h), radius, 20.0, alpha(INK, 0.16));
        self.round(r, radius, EDGE, c, TEXT);
    }
    /// A white card.
    pub fn card(&mut self, r: Rect, radius: f32) {
        self.round(r, radius, EDGE, CARD, TEXT);
    }
    /// Marks something as chosen.
    pub fn chosen(&mut self, r: Rect, radius: f32) {
        self.round(r, radius, EDGE, PICK, PICK);
    }
    /// A block behind `r`, peeking out below and to the right.
    pub fn block(&mut self, r: Rect, radius: f32) {
        self.chosen(rect(r.x + POP, r.y + POP, r.w, r.h), radius);
    }
    /// Rounds off whatever is drawn in `r` and outlines it. `behind` shows at
    /// the corners, with a `block` there if `popped`.
    pub fn crop(&mut self, r: Rect, radius: f32, behind: Rgba, edge: Rgba, popped: bool) {
        let a = self.snapped(r);
        self.push(7, a, [radius, 0.0, 0.0, 0.0], behind, behind);
        if popped {
            let k = radius * 0.3;
            self.fill(rect(r.right() - k, r.bottom() - k, k, k), PICK);
        }
        self.round(r, radius, EDGE, alpha(edge, 0.0), edge);
    }
    pub fn line(&mut self, x0: f32, y0: f32, x1: f32, y1: f32, w: f32, c: Rgba) {
        self.push(1, [x0, y0, x1, y1], [w / 2.0, w / 2.0, 0.0, 0.0], c, c);
    }
    pub fn capsule(&mut self, p: [f32; 2], q: [f32; 2], r0: f32, r1: f32, c: Rgba) {
        self.push(1, [p[0], p[1], q[0], q[1]], [r0, r1, 0.0, 0.0], c, c);
    }
    pub fn path(&mut self, pts: &[[f32; 2]], w: f32, c: Rgba) {
        for s in pts.windows(2) {
            self.line(s[0][0], s[0][1], s[1][0], s[1][1], w, c);
        }
    }
    /// A slanted four-sided face: corner plus two edge vectors.
    pub fn face(&mut self, p: [f32; 2], u: [f32; 2], v: [f32; 2], border: f32, c: Rgba, edge: Rgba) {
        self.push(3, [p[0], p[1], u[0], u[1]], [v[0], v[1], border, 0.0], c, edge);
    }
    /// A repeating pattern: dots, ruled lines, or a grid.
    pub fn pattern(&mut self, r: Rect, p: Pattern, gap: f32, thick: f32, c: Rgba) {
        self.push(4, [r.x, r.y, r.w, r.h], [gap, thick, p as u8 as f32, 0.0], c, c);
    }
    /// A capsule that shows the paper's grain, like pencil.
    pub fn grain(&mut self, p: [f32; 2], q: [f32; 2], r0: f32, r1: f32, c: Rgba) {
        self.push(5, [p[0], p[1], q[0], q[1]], [r0, r1, 0.0, 0.0], c, c);
    }
    /// Copies shapes drawn around the origin to (x, y).
    pub fn stamp(&mut self, shapes: &[Shape], x: f32, y: f32) {
        self.shapes.extend(shapes.iter().map(|s| {
            let mut s = *s;
            s.a[0] += x;
            s.a[1] += y;
            s.a[2] += x;
            s.a[3] += y;
            s
        }));
    }
    /// `y` is the baseline. Returns the x where the text ends.
    #[allow(clippy::too_many_arguments)]
    pub fn text(&mut self, t: &mut Text, face: Face, size: f32, x: f32, y: f32, c: Rgba, s: &str) -> f32 {
        if t.record {
            t.drawn.push(s.to_string());
        }
        let px = (size * self.scale).round().clamp(6.0, 200.0);
        let k = size / px;
        let (mut pen, base) = (x, self.px(y));
        let mut prev = None;
        for ch in s.chars() {
            let g = t.glyph(face, ch, px as u16);
            if let Some(p) = prev {
                pen += t.kern(face, p, ch, px) * k;
            }
            if g.w > 0 {
                let at = self.px(pen) + g.left as f32 * k;
                let top = base - g.top as f32 * k;
                let uv = [g.u as f32, g.v as f32, (g.u + g.w) as f32, (g.v + g.h) as f32].map(|n| n / ATLAS as f32);
                self.push(2, [at, top, g.w as f32 * k, g.h as f32 * k], uv, c, c);
            }
            pen += g.advance * k;
            prev = Some(ch);
        }
        pen
    }
    #[allow(clippy::too_many_arguments)]
    pub fn text_mid(&mut self, t: &mut Text, face: Face, size: f32, cx: f32, y: f32, c: Rgba, s: &str) {
        #[cfg(test)]
        {
            self.measured += 1;
        }
        let w = t.width(face, size, s);
        self.text_mid_at(t, face, size, cx, y, c, s, w);
    }
    /// Centered text whose width the caller already measured.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn text_mid_at(&mut self, t: &mut Text, face: Face, size: f32, cx: f32, y: f32, c: Rgba, s: &str, w: f32) {
        self.text(t, face, size, cx - w / 2.0, y, c, s);
    }
}

#[derive(Clone, Copy)]
pub enum Pattern {
    Dots,
    Lines,
    Grid,
}

pub const ATLAS: u32 = 1024;

#[derive(Clone, Copy, Default)]
struct Glyph {
    u: u32,
    v: u32,
    w: u32,
    h: u32,
    left: i32,
    top: i32,
    advance: f32,
}

const REGULAR_BYTES: &[u8] = include_bytes!("../../assets/fonts/Geist-Regular.ttf");
const SEMI_BYTES: &[u8] = include_bytes!("../../assets/fonts/Geist-SemiBold.ttf");
const MATH_BYTES: &[u8] = include_bytes!("../../assets/fonts/KaTeX_Main-Regular.ttf");
const MATH_ITALIC_BYTES: &[u8] = include_bytes!("../../assets/fonts/KaTeX_Math-Italic.ttf");

/// A bundled face's font file, for embedding in a PDF.
pub(crate) fn face_bytes(face: Face) -> &'static [u8] {
    match face {
        Face::Regular => REGULAR_BYTES,
        Face::SemiBold => SEMI_BYTES,
        Face::Math => MATH_BYTES,
        Face::MathItalic => MATH_ITALIC_BYTES,
    }
}

/// The bundled faces, parsed once per process instead of once per scene.
/// Tests and the snapshot tool make a scene per screen; parsing the same
/// font bytes every time was most of `App::new`.
fn font_of(face: Face) -> &'static fontdue::Font {
    static REGULAR: OnceLock<fontdue::Font> = OnceLock::new();
    static SEMI: OnceLock<fontdue::Font> = OnceLock::new();
    static MATH: OnceLock<fontdue::Font> = OnceLock::new();
    static MATH_ITALIC: OnceLock<fontdue::Font> = OnceLock::new();
    match face {
        Face::Regular => REGULAR.get_or_init(|| fontdue::Font::from_bytes(REGULAR_BYTES, fontdue::FontSettings::default()).expect("bundled font")),
        Face::SemiBold => SEMI.get_or_init(|| fontdue::Font::from_bytes(SEMI_BYTES, fontdue::FontSettings::default()).expect("bundled font")),
        Face::Math => MATH.get_or_init(|| fontdue::Font::from_bytes(MATH_BYTES, fontdue::FontSettings::default()).expect("bundled KaTeX main font")),
        Face::MathItalic => MATH_ITALIC.get_or_init(|| fontdue::Font::from_bytes(MATH_ITALIC_BYTES, fontdue::FontSettings::default()).expect("bundled KaTeX math italic font")),
    }
}

type Fit = (Face, u32, u32, String, std::sync::Arc<str>, f32);

#[derive(Clone)]
pub struct Text {
    /// Advances and kerns measured once, then reused. Widths are asked for
    /// the same strings at the same sizes on every frame.
    advances: RefCell<HashMap<(Face, char, u32), f32>>,
    kerns: RefCell<HashMap<(Face, char, char, u32), f32>>,
    /// Fitted text and its width, keyed by the text, face, size and room, so
    /// a name is measured once, not once per frame. The text and the key's
    /// parts are kept beside the fit, so a hash collision cannot return
    /// another name's or room's fit.
    fits: RefCell<HashMap<u64, Fit>>,
    glyphs: HashMap<(Face, char, u16), Glyph>,
    pub pixels: Vec<u8>,
    pub changed: bool,
    /// The atlas filled up and was cleared, so this frame's text must be redrawn.
    pub spilled: bool,
    /// The strings drawn since recording started, for tests.
    drawn: Vec<String>,
    /// Whether to keep the strings drawn.
    record: bool,
    x: u32,
    y: u32,
    row: u32,
}

impl Default for Text {
    fn default() -> Self {
        // Parse both faces now, so the first frame never pays for it. Later
        // scenes reuse them through `font_of`.
        font_of(Face::Regular);
        font_of(Face::SemiBold);
        font_of(Face::Math);
        font_of(Face::MathItalic);
        Text {
            advances: RefCell::new(HashMap::new()),
            kerns: RefCell::new(HashMap::new()),
            fits: RefCell::new(HashMap::new()),
            glyphs: HashMap::new(),
            pixels: vec![0; (ATLAS * ATLAS) as usize],
            changed: true,
            spilled: false,
            drawn: Vec::new(),
            record: false,
            x: 0,
            y: 0,
            row: 0,
        }
    }
}

impl Text {
    /// Metrics-only text helper (no 1 MiB raster atlas) for off-thread layout
    /// such as clean-copy PDF generation.
    pub(crate) fn metrics_only() -> Self {
        font_of(Face::Regular);
        font_of(Face::SemiBold);
        font_of(Face::Math);
        font_of(Face::MathItalic);
        Text {
            advances: RefCell::new(HashMap::new()),
            kerns: RefCell::new(HashMap::new()),
            fits: RefCell::new(HashMap::new()),
            glyphs: HashMap::new(),
            pixels: Vec::new(),
            changed: false,
            spilled: false,
            drawn: Vec::new(),
            record: false,
            x: 0,
            y: 0,
            row: 0,
        }
    }

    /// Whether `face` contains a real glyph (not `.notdef`) for `ch`.
    pub(crate) fn has_glyph(&self, face: Face, ch: char) -> bool {
        font_of(face).lookup_glyph_index(ch) != 0
    }

    /// The glyph's index in `face`'s font file, or 0 when it has none.
    pub(crate) fn glyph_index(&self, face: Face, ch: char) -> u16 {
        font_of(face).lookup_glyph_index(ch)
    }

    /// Advance width, ink above the baseline and ink below it for one glyph,
    /// in em units (one unit is the font size). None when the font has no
    /// such glyph, so callers can refuse instead of drawing a stand-in.
    pub(crate) fn glyph_em(&self, face: Face, ch: char) -> Option<(f32, f32, f32)> {
        let f = font_of(face);
        if f.lookup_glyph_index(ch) == 0 {
            return None;
        }
        let m = f.metrics(ch, 512.0);
        Some((m.advance_width / 512.0, (m.bounds.ymin + m.bounds.height) / 512.0, -m.bounds.ymin / 512.0))
    }

    fn kern(&self, face: Face, a: char, b: char, px: f32) -> f32 {
        let key = (face, a, b, px.to_bits());
        if let Some(&v) = self.kerns.borrow().get(&key) {
            return v;
        }
        let v = font_of(face).horizontal_kern(a, b, px).unwrap_or(0.0);
        let mut cache = self.kerns.borrow_mut();
        if cache.len() >= 8192 {
            cache.clear();
        }
        cache.insert(key, v);
        v
    }
    fn advance(&self, face: Face, c: char, size: f32) -> f32 {
        let key = (face, c, size.to_bits());
        if let Some(&v) = self.advances.borrow().get(&key) {
            return v;
        }
        let v = font_of(face).metrics(c, size).advance_width;
        let mut cache = self.advances.borrow_mut();
        if cache.len() >= 8192 {
            cache.clear();
        }
        cache.insert(key, v);
        v
    }
    /// Keep the strings drawn from now on, for tests.
    pub fn record_text(&mut self, on: bool) {
        self.record = on;
        self.drawn.clear();
    }
    /// The strings drawn since recording started.
    pub fn drawn_text(&self) -> &[String] {
        &self.drawn
    }
    pub fn width(&self, face: Face, size: f32, s: &str) -> f32 {
        let mut prev = None;
        s.chars()
            .map(|c| {
                let k = prev.map_or(0.0, |p| self.kern(face, p, c, size));
                prev = Some(c);
                k + self.advance(face, c, size)
            })
            .sum()
    }
    /// Shortens text to fit, with a trailing "…". The result is shared with
    /// the cache, so a warm frame does not copy it.
    pub fn fit(&self, face: Face, size: f32, s: &str, room: f32) -> std::sync::Arc<str> {
        self.fit_width(face, size, s, room).0
    }

    /// The fitted text and its width, from one cache lookup.
    pub(crate) fn fit_width(&self, face: Face, size: f32, s: &str, room: f32) -> (std::sync::Arc<str>, f32) {
        // FNV-1a over the bytes; every key part and the text are kept and
        // checked below, so a collision costs a miss, not a wrong fit.
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        for b in s.bytes() { h = (h ^ b as u64).wrapping_mul(0x100_0000_01b3); }
        let key = h ^ (face as u64).rotate_left(17) ^ (size.to_bits() as u64).rotate_left(31) ^ (room.to_bits() as u64).rotate_left(47);
        if let Some((f, z, r, text, fitted, w)) = self.fits.borrow().get(&key) {
            // The key only says where to look; every part of the fit is checked,
            // so a collision cannot return another name's or room's fit.
            if *f == face && *z == size.to_bits() && *r == room.to_bits() && text == s {
                return (std::sync::Arc::clone(fitted), *w);
            }
        }
        let fitted: std::sync::Arc<str> = self.cut(face, size, s, room).into();
        let w = self.width(face, size, &fitted);
        let mut cache = self.fits.borrow_mut();
        if cache.len() >= 8192 {
            cache.clear();
        }
        cache.insert(key, (face, size.to_bits(), room.to_bits(), s.to_string(), std::sync::Arc::clone(&fitted), w));
        (fitted, w)
    }

    fn cut(&self, face: Face, size: f32, s: &str, room: f32) -> String {
        // The width of every prefix, summed in the same order `width` sums
        // them, so the cut lands where measuring each prefix would. The last
        // prefix that leaves room for the ellipsis wins, in one pass. The
        // total at the end is the whole width, so a text that fits is found
        // without measuring it a second time.
        let (mut prev, mut total, mut cut) = (None::<char>, 0.0f32, 0usize);
        for (end, c) in s.char_indices() {
            let k = prev.map_or(0.0, |p| self.kern(face, p, c, size));
            total += k + self.advance(face, c, size);
            prev = Some(c);
            if total + size <= room {
                cut = end + c.len_utf8();
            }
        }
        if total <= room {
            return s.into();
        }
        s[..cut].trim_end().to_string() + "…"
    }
    /// Breaks text into lines no wider than `room`.
    pub fn wrap(&self, face: Face, size: f32, s: &str, room: f32) -> Vec<String> {
        let mut out = Vec::new();
        for para in s.split('\n') {
            let mut line = String::new();
            for word in para.split_inclusive(' ') {
                let with = format!("{line}{word}");
                if !line.is_empty() && self.width(face, size, with.trim_end()) > room {
                    out.push(std::mem::take(&mut line));
                    line = word.into();
                } else {
                    line = with;
                }
            }
            out.push(line);
        }
        out
    }
    fn glyph(&mut self, face: Face, ch: char, px: u16) -> Glyph {
        if let Some(g) = self.glyphs.get(&(face, ch, px)) {
            return *g;
        }
        let (m, bits) = font_of(face).rasterize(ch, px as f32);
        let (w, h) = (m.width as u32, m.height as u32);
        if self.x + w + 1 > ATLAS {
            self.x = 0;
            self.y += self.row + 1;
            self.row = 0;
        }
        if self.y + h + 1 > ATLAS {
            self.glyphs.clear();
            self.pixels.fill(0);
            (self.x, self.y, self.row) = (0, 0, 0);
            self.spilled = true;
        }
        for r in 0..h {
            let at = ((self.y + r) * ATLAS + self.x) as usize;
            let from = (r * w) as usize;
            self.pixels[at..at + w as usize].copy_from_slice(&bits[from..from + w as usize]);
        }
        let g = Glyph { u: self.x, v: self.y, w, h, left: m.xmin, top: m.ymin + h as i32, advance: m.advance_width };
        self.x += w + 1;
        self.row = self.row.max(h);
        self.changed = true;
        self.glyphs.insert((face, ch, px), g);
        g
    }
}

/// Where a layer sits: screen = unit * zoom + (x, y).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Camera {
    pub x: f32,
    pub y: f32,
    pub zoom: f32,
}

impl Camera {
    pub fn to_world(&self, x: f32, y: f32) -> [f32; 2] {
        [(x - self.x) / self.zoom, (y - self.y) / self.zoom]
    }
    pub fn to_screen(&self, r: Rect) -> Rect {
        rect(r.x * self.zoom + self.x, r.y * self.zoom + self.y, r.w * self.zoom, r.h * self.zoom)
    }
}

/// Which picture, where, and which part of it.
pub type Picture = (Id, Rect, [f32; 4]);

/// One frame, back to front.
pub struct Scene {
    pub camera: Camera,
    pub density: f32,
    pub under: Layer,
    /// Pictures and PDF pages.
    pub pictures: Vec<Picture>,
    pub mid: Layer,
    /// Dark paper, where highlighter lightens instead of darkening.
    pub night: bool,
    /// Where pictures are kept.
    pub assets: Option<PathBuf>,
    /// Finished ink. Kept on the GPU and only re-sent when `ink_rev` changes.
    pub ink: Layer,
    pub marker: Layer,
    pub ink_rev: u64,
    pub live: Layer,
    pub live_marker: Layer,
    pub over: Layer,
    pub ui: Layer,
    /// Pictures among the `ui`, each after that many of its shapes.
    pub ui_pictures: Vec<(usize, Picture)>,
    /// Decoded pictures kept between frames, newest last, a few at a
    /// time. A worksheet page is decoded and fitted once, when it comes
    /// in; coming back to it never decodes or rescales it again.
    pub decoded: Vec<(Id, Bitmap)>,
    pub text: Text,
}

/// How many decoded pictures the scene keeps. A fitted page is about
/// twelve megabytes, so the cache is a handful of pages, not a library.
const DECODED_KEEP: usize = 3;

impl Scene {
    pub fn new() -> Self {
        Scene {
            camera: Camera { x: 0.0, y: 0.0, zoom: 1.0 },
            density: 1.0,
            under: Layer::default(),
            pictures: Vec::new(),
            mid: Layer::default(),
            night: false,
            assets: None,
            ink: Layer::default(),
            marker: Layer::default(),
            ink_rev: 0,
            live: Layer::default(),
            live_marker: Layer::default(),
            over: Layer::default(),
            ui: Layer::default(),
            ui_pictures: Vec::new(),
            decoded: Vec::new(),
            text: Text::default(),
        }
    }
}

impl Default for Scene {
    fn default() -> Self {
        Self::new()
    }
}

impl Scene {
    /// A picture decoded earlier, marked newest. None if it must be
    /// decoded now.
    pub fn decoded(&mut self, id: Id) -> Option<Bitmap> {
        let at = self.decoded.iter().position(|(kept, _)| *kept == id)?;
        let (id, b) = self.decoded.remove(at);
        let b = b.clone();
        self.decoded.push((id, b.clone()));
        Some(b)
    }

    /// Keeps a decoded picture for the next time it is needed, dropping
    /// the oldest kept picture past a few.
    pub fn remember(&mut self, id: Id, b: &Bitmap) {
        if let Some(at) = self.decoded.iter().position(|(kept, _)| *kept == id) {
            self.decoded.remove(at);
        }
        self.decoded.push((id, b.clone()));
        while self.decoded.len() > DECODED_KEEP {
            self.decoded.remove(0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_warm_fit_shares_the_text_and_its_width() {
        let t = Text::default();
        let (once, width) = t.fit_width(Face::SemiBold, 15.0, "A very long note name that cannot fit", 60.0);
        assert!(once.ends_with('…') && width > 0.0, "a cut name has a width: {once:?} {width}");
        let (again, again_width) = t.fit_width(Face::SemiBold, 15.0, "A very long note name that cannot fit", 60.0);
        assert_eq!(again_width, width, "the cached width is the same");
        assert_eq!(width, t.width(Face::SemiBold, 15.0, &once), "the cached width is the text's width");
        assert!(std::sync::Arc::ptr_eq(&once, &again), "a warm fit shares its text, it does not copy it");
        // A wider room keeps more text, so the room must be part of the fit.
        let (wide, wide_width) = t.fit_width(Face::SemiBold, 15.0, "A very long note name that cannot fit", 300.0);
        assert_ne!(&*wide, &*once, "a wider room keeps more of the name");
        assert!(wide_width > width, "a wider fit is wider: {wide_width} > {width}");
        let (wide_again, wide_again_width) = t.fit_width(Face::SemiBold, 15.0, "A very long note name that cannot fit", 300.0);
        assert_eq!(wide_again_width, wide_width, "the wide fit keeps its own width");
        assert!(std::sync::Arc::ptr_eq(&wide, &wide_again), "a warm wide fit shares its text");
    }

    #[test]
    fn fitting_a_name_twice_gives_the_same_text() {
        let t = Text::default();
        let long = "A very long note name that cannot fit";
        let once = t.fit(Face::SemiBold, 15.0, long, 60.0);
        assert!(once.ends_with('…'), "the name is cut: {once}");
        assert_eq!(t.fit(Face::SemiBold, 15.0, long, 60.0), once, "the cached fit is the same");
        // A wider room keeps more of the same name.
        let wider = t.fit(Face::SemiBold, 15.0, long, 200.0);
        assert!(wider.len() > once.len(), "a wider room keeps more: {wider}");
        // A short name is returned as it is.
        assert_eq!(&*t.fit(Face::SemiBold, 15.0, "short", 200.0), "short");
    }

    #[test]
    fn centered_text_at_a_known_width_does_not_measure_again() {
        let mut t = Text::default();
        for (name, room) in [("…", 60.0), ("A very long note name that cannot fit", 60.0), ("Note 0042", 90.0)] {
            let s = t.fit(Face::SemiBold, 15.0, name, room);
            let w = t.width(Face::SemiBold, 15.0, &s);
            let card = w + 24.0;
            let mut expected = Layer::default();
            expected.text(&mut t, Face::SemiBold, 15.0, 100.0 - w / 2.0, 20.0, TEXT, &s);
            assert!(!expected.shapes.is_empty(), "the text is drawn: {s}");
            t.advances.borrow_mut().clear();
            let mut given = Layer::default();
            given.text_mid_at(&mut t, Face::SemiBold, 15.0, 100.0, 20.0, TEXT, &s, card - 24.0);
            assert!(t.advances.borrow().is_empty(), "a known width is not measured again: {s}");
            assert_eq!(given.shapes.len(), expected.shapes.len());
            for (a, b) in expected.shapes.iter().zip(&given.shapes) {
                assert!(a.a == b.a && a.b == b.b && a.kind == b.kind && a.fill == b.fill && a.edge == b.edge, "the same pixels: {s}");
            }
        }
    }
}
