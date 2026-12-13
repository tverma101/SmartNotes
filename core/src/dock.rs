//! The tools: a tray of pens at the foot of the page. The one in use stands
//! up out of it, with its settings beside it.
use crate::app::*;
use crate::chrome::on_pick;
use crate::draw::{rect, Face, Layer, Rect, EDGE};
use crate::icons::*;
use crate::model::Nib;
use crate::shapes::Shape;
use crate::theme::*;

/// How tall the tray is, and its settings when they sit above it.
const TALL: f32 = 72.0;
const STRIP: f32 = 56.0;
/// Room under the tray, and between it and the settings above it.
const LOW: f32 = 16.0;
const GAP: f32 = 10.0;
const PAD: f32 = 12.0;
/// How tall the full screen pill is.
const PILL: f32 = 52.0;
/// Undo and redo.
const BACKS: f32 = 2.0 * 44.0;
/// Room around a dividing line.
const RULE: f32 = 17.0;
const CELL: f32 = 54.0;
/// How wide the settings are. The same for every tool, so nothing moves.
const SET: f32 = 352.0;
const ONE_ROW: f32 = 2.0 * PAD + BACKS + 2.0 * RULE + 7.0 * CELL + SET;
/// How much of the tray shows when it's out of the way.
const PEEK: f32 = 26.0;
/// Pen colours always at hand. The last one you picked joins them.
const QUICK: [u8; 4] = [0, 4, 6, 10];

pub(crate) const TOOLS: [Tool; 7] = [Tool::Pen, Tool::Marker, Tool::Eraser, Tool::Lasso, Tool::Shape, Tool::Words, Tool::Question];

pub(crate) fn place_of(t: Tool) -> usize {
    TOOLS.iter().position(|&o| o == t).unwrap_or(0)
}

/// Where the tray is on its way to.
pub(crate) struct Dock {
    /// The tool in use, as a place in the tray.
    pub pick: Ease,
    /// Out of the way, because you were writing where it goes.
    pub tuck: Ease,
    /// At the top, clear of the keyboard.
    pub up: Ease,
    /// This stroke has been where the tray goes.
    pub low: bool,
}

impl Dock {
    pub fn new(t: Tool) -> Dock {
        Dock { pick: Ease::at(place_of(t) as f32), tuck: Ease::at(0.0), up: Ease::at(0.0), low: false }
    }
    pub fn moving(&self, t: f64) -> bool {
        self.pick.moving(t) || self.tuck.moving(t) || self.up.moving(t)
    }
}

impl App {
    /// How much of the window's width the tray may use.
    fn span(&self) -> f32 {
        if self.qpanel.is_some() && !self.qpanel_bottom() {
            self.w - self.question_panel_takes().0
        } else if self.panel && self.w - PANEL >= 480.0 {
            self.w - PANEL
        } else {
            self.w
        }
    }

    /// Too narrow for the settings to sit beside the tools.
    fn stacked(&self) -> bool {
        self.span() < ONE_ROW + 2.0 * LOW
    }

    /// How much of the foot of the window the tools cover.
    pub(crate) fn foot(&self) -> f32 {
        match () {
            _ if self.reading => 0.0,
            _ if self.alone() => self.low() + PILL,
            _ if self.stacked() => self.low() + TALL + GAP + STRIP,
            _ => self.low() + TALL,
        }
    }

    /// How far up from the bottom the controls start. Some systems hide
    /// their bar in full screen but still take the taps where it was; the
    /// page may run under that, a button may not.
    fn low(&self) -> f32 {
        LOW + if self.full { self.shut } else { 0.0 }
    }

    /// Full screen, with the tray put away.
    pub(crate) fn alone(&self) -> bool {
        self.full && !self.tools_out && self.typing.is_none()
    }

    /// All there is in full screen: undo, the tool in use, the way between
    /// questions while one is in front, and the way out. It sits in the
    /// corner and goes while you write.
    fn draw_pill(&mut self, id: usize, chrome: f32) {
        const CELL: f32 = 48.0;
        let mut cells = Vec::new();
        if !self.reading {
            cells.push((Some(UNDO), Hit::Undo, !self.notes[id].done.is_empty()));
            cells.push((None, Hit::Tools, true));
        }
        if let Some(b) = self.beside() {
            cells.push((Some(PREV), Hit::Focus(b.prev), b.prev.is_some()));
            cells.push((Some(NEXT), Hit::Focus(b.next), b.next.is_some()));
        }
        cells.push((Some(SHRINK), Hit::Full, true));
        let (side, below) = self.question_panel_takes();
        let w = cells.len() as f32 * CELL + 8.0;
        let b = rect(self.w - side - LOW - w, self.h - below - (self.low() + PILL) * chrome, w, PILL);
        self.scene.ui.raised(b, PILL / 2.0, CARD);
        let on = chrome > 0.5;
        if on {
            self.hit(b.grow(6.0), Hit::Chrome);
        }
        for (i, (glyph, hit, live)) in cells.into_iter().enumerate() {
            let c = rect(b.x + 4.0 + i as f32 * CELL, b.y, CELL, b.h);
            match glyph {
                Some(g) => icon(&mut self.scene.ui, g, c.x + CELL / 2.0, c.y + PILL / 2.0, 0.95, if live { TEXT } else { IDLE }),
                None => {
                    let kit = self.shelf.kit;
                    // The pens stand in the tray. Here there is only room
                    // for a picture of one, and its colour.
                    let pen = match self.tool {
                        Tool::Pen => Some((PEN, Some(kit.color))),
                        Tool::Marker => Some((HIGHLIGHT, Some(kit.marker))),
                        Tool::Eraser => Some((ERASER, None)),
                        _ => None,
                    };
                    match pen {
                        Some((glyph, _)) => icon(&mut self.scene.ui, glyph, c.x + CELL / 2.0, c.y + PILL / 2.0 - 3.0, 0.9, TEXT),
                        None => self.draw_tool(self.tool, c, 0.0),
                    }
                    if let Some((_, Some(color))) = pen {
                        let rim = self.rim(color);
                        self.scene.ui.round(rect(c.x + 14.0, c.bottom() - 13.0, 20.0, 5.0), 2.5, 1.0, color, rim);
                    }
                }
            }
            if on && live {
                self.hit(c, hit);
            }
        }
    }

    fn cell(&self) -> f32 {
        ((self.span() - 2.0 * LOW - 2.0 * PAD - RULE) / 9.0).min(CELL)
    }

    fn backs(&self) -> f32 {
        BACKS.min(2.0 * self.cell())
    }

    /// The tray, where it is right now.
    fn tray(&self) -> Rect {
        let t = self.now;
        let w = if self.stacked() { 2.0 * PAD + self.backs() + RULE + 7.0 * self.cell() } else { ONE_ROW };
        let low = self.low();
        let rest = self.h - low - TALL + (TALL + low - PEEK) * self.dock.tuck.now(t);
        let away = self.h + self.foot();
        let y = away + (rest - away) * self.chrome.now(t);
        let top = self.head() + GAP + if self.stacked() { STRIP + GAP } else { 0.0 };
        let y = y + (top - y) * self.dock.up.now(t);
        rect(((self.span() - w) / 2.0).round(), y, w, TALL)
    }

    /// Where the tool's settings are.
    fn strip(&self) -> Rect {
        let b = self.tray();
        if self.stacked() {
            let w = (SET + 2.0 * PAD).min(self.span() - 16.0);
            return rect(((self.span() - w) / 2.0).round(), b.y - GAP - STRIP, w, STRIP);
        }
        rect(b.right() - PAD - SET, b.y, SET, b.h)
    }

    /// The tray and its settings together.
    pub(crate) fn dock_box(&self) -> Rect {
        self.tray().union(&self.strip())
    }

    /// Where the open page ends and the tools begin.
    pub(crate) fn floor(&self) -> f32 {
        if self.reading || self.alone() || self.note().is_none() || self.dock.up.to > 0.5 { self.h } else { self.dock_box().y.min(self.h) }
    }

    /// Where the `i`th tool is.
    pub(crate) fn spot(&self, i: usize) -> Rect {
        let b = self.tray();
        rect(b.x + PAD + self.backs() + RULE + i as f32 * self.cell(), b.y, self.cell(), b.h)
    }

    /// Whether a pen here is writing where the tray goes.
    pub(crate) fn under_dock(&self, x: f32, y: f32) -> bool {
        let b = self.tray();
        !self.reading && !self.alone() && x > b.x - 20.0 && x < b.right() + 20.0 && y > self.h - self.foot() - 20.0
    }

    pub(crate) fn draw_dock(&mut self, id: usize, chrome: f32) {
        if self.alone() || self.full && self.reading {
            return self.draw_pill(id, chrome);
        }
        if self.reading {
            return;
        }
        let (b, s, stacked) = (self.tray(), self.strip(), self.stacked());
        let on = chrome > 0.5;
        let tucked = self.dock.tuck.to > 0.5;
        if stacked && !tucked {
            self.scene.ui.raised(s, 18.0, CARD);
        }
        self.scene.ui.raised(b, 22.0, CARD);
        if on {
            self.hit(b.grow(6.0), Hit::Chrome);
            if stacked && !tucked {
                self.hit(s.grow(5.0), Hit::Chrome);
            }
        }
        // Undo and redo.
        let note = &self.notes[id];
        let can = [!note.done.is_empty(), !note.undone.is_empty()];
        let half = self.backs() / 2.0;
        for (i, (glyph, hit)) in [(UNDO, Hit::Undo), (REDO, Hit::Redo)].into_iter().enumerate() {
            let c = rect(b.x + PAD + i as f32 * half, b.y, half, b.h);
            icon(&mut self.scene.ui, glyph, c.x + half / 2.0, c.y + TALL / 2.0, 1.05, if can[i] { TEXT } else { IDLE });
            if on {
                self.hit(c, hit);
            }
        }
        let line = |l: &mut Layer, x: f32| l.fill(rect(x, b.y + 20.0, 1.0, b.h - 40.0), LINE);
        line(&mut self.scene.ui, b.x + PAD + 2.0 * half + RULE / 2.0);
        // What's chosen slides from tool to tool, and each stands up as it passes.
        let at = self.dock.pick.spring(self.now);
        let cell = self.cell();
        let wide = 48f32.min(cell);
        let mid = self.spot(0).x + (at + 0.5) * cell;
        self.scene.ui.chosen(rect(mid - wide / 2.0, b.y + 9.0, wide, TALL - 18.0), 15.0);
        for (i, t) in TOOLS.into_iter().enumerate() {
            let c = self.spot(i);
            let rise = (1.0 - (at - i as f32).abs()).clamp(0.0, 1.0);
            self.draw_tool(t, c, rise);
            if on {
                self.hit(c, Hit::Tool(t));
            }
        }
        // The edge they stand behind.
        self.scene.ui.fill(rect(b.x + 22.0, b.bottom() - EDGE, b.w - 44.0, EDGE), TEXT);
        if tucked {
            if on {
                self.hit(b.grow(6.0), Hit::Untuck);
            }
            return;
        }
        if !stacked {
            line(&mut self.scene.ui, s.x - RULE / 2.0);
        }
        self.draw_settings_strip(id, rect(s.x + (s.w - SET).max(0.0) / 2.0, s.y, SET.min(s.w), s.h), on);
    }

    fn draw_tool(&mut self, t: Tool, c: Rect, rise: f32) {
        let kit = self.shelf.kit;
        let (cx, cy) = (c.x + c.w / 2.0, c.y + c.h / 2.0 - 3.0 * rise);
        let ink = on_pick(rise > 0.5);
        // Pens stand in the tray, their tips out.
        let (tip, low) = (c.y + 22.0 - 30.0 * rise, c.bottom() - EDGE);
        let l = &mut self.scene.ui;
        match t {
            Tool::Pen => pen(l, cx, tip, low, kit.nib, kit.color),
            Tool::Marker => marker(l, cx, tip, low, kit.marker),
            Tool::Eraser => eraser(l, cx, tip, low),
            Tool::Lasso => icon(l, LASSO, cx, cy, 1.3, ink),
            Tool::Shape => {
                l.round(rect(cx - 15.0, cy - 13.0, 18.0, 18.0), 3.0, EDGE, COBALT, ink);
                l.round(rect(cx - 5.0, cy - 5.0, 19.0, 19.0), 9.5, EDGE, AMBER, ink);
            }
            Tool::Words => l.text_mid(&mut self.scene.text, Face::SemiBold, if c.w < 44.0 { 19.0 } else { 24.0 }, cx, cy + if c.w < 44.0 { 7.0 } else { 8.5 }, ink, "Aa"),
            Tool::Question => {
                // As it looks on the page.
                l.round(rect(cx - 15.0, cy - 12.0, 30.0, 24.0), 4.0, EDGE, if rise > 0.5 { PICK } else { CARD }, ink);
                l.fill(rect(cx + 3.0, cy - 12.0, 12.0, 12.0), ink);
                l.fill(rect(cx - 10.0, cy + 5.0, 14.0, 1.8), IDLE);
                l.fill(rect(cx - 10.0, cy - 1.0, 9.0, 1.8), IDLE);
            }
        }
    }

    /// What the tool in use can change.
    fn draw_settings_strip(&mut self, id: usize, s: Rect, on: bool) {
        let kit = self.shelf.kit;
        let cy = s.y + s.h / 2.0;
        let tall = s.h - 4.0;
        let at = |x: f32, w: f32| rect(s.x + x, cy - tall / 2.0, w, tall);
        // Controls on their way out take no taps.
        let kept = self.hits_now();
        match self.tool {
            Tool::Pen => {
                self.weigh(at(0.0, 120.0), kit.sizes[kit.nib as usize % 4], kit.color);
                let five = QUICK.map(|k| (PALETTE[k as usize], Hit::Color(k)));
                let step = 38.0;
                for (i, (c, hit)) in five.into_iter().chain([(kit.extra, Hit::Ink(kit.extra))]).enumerate() {
                    let r = at(124.0 + i as f32 * step, step);
                    self.swatch(r, c, c == kit.color);
                    self.hit(r, hit);
                }
                let r = at(124.0 + 5.0 * step, step);
                self.wheel(r);
                self.hit(r, Hit::Menu(Menu::Pen));
            }
            Tool::Marker => {
                self.weigh(at(0.0, 120.0), kit.marker_size, kit.marker);
                for (i, c) in MARKERS.into_iter().enumerate() {
                    let r = at(128.0 + i as f32 * 37.0, 37.0);
                    self.swatch(r, c, c == kit.marker);
                    self.hit(r, Hit::Marker(i as u8));
                }
            }
            Tool::Eraser => {
                self.weigh(at(0.0, 124.0), kit.rub_size, IDLE);
                let r = rect(s.x + 138.0, cy - 21.0, s.w - 138.0, 42.0);
                self.choices(r, &[("Whole", Hit::Rub(false), !kit.rub), ("Part", Hit::Rub(true), kit.rub)]);
            }
            Tool::Lasso => {
                let r = rect(s.x + 4.0, cy - 21.0, 214.0, 42.0);
                self.choices(r, &[("Freehand", Hit::LassoBox(false), !kit.lasso_box), ("Box", Hit::LassoBox(true), kit.lasso_box)]);
                let r = at(226.0, s.w - 226.0);
                self.scene.ui.text_mid(&mut self.scene.text, Face::SemiBold, 15.0, r.x + r.w / 2.0, cy + 5.0, TEXT, "Select all");
                self.hit(r, Hit::SelectAll);
            }
            Tool::Shape => {
                let all = [(Shape::Any, SCRIBBLE), (Shape::Line, LINE_), (Shape::Arrow, ARROW), (Shape::Box, BOX), (Shape::Ellipse, ROUND), (Shape::Triangle, TRIANGLE)];
                for (i, (shape, glyph)) in all.into_iter().enumerate() {
                    let ink = self.knob(at(i as f32 * 49.0, 49.0), kit.shape == shape, Hit::Shape(shape));
                    icon(&mut self.scene.ui, glyph, s.x + i as f32 * 49.0 + 24.5, cy, 0.95, ink);
                }
                self.own_color(at(300.0, 46.0), Menu::Pen);
            }
            Tool::Words => {
                for (i, size) in [16.0, 20.0, 25.0, 31.0].into_iter().enumerate() {
                    let c = at(i as f32 * 46.0, 46.0);
                    let ink = self.knob(c, kit.words as usize == i, Hit::Words(i as u8));
                    self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, size, c.x + 23.0, cy + size * 0.35, ink, "A");
                }
                let c = at(196.0, 46.0);
                let ink = self.knob(c, kit.look.bold, Hit::Bold);
                self.scene.ui.text_mid(&mut self.scene.text, Face::SemiBold, 20.0, c.x + 23.0, cy + 7.0, ink, "B");
                self.own_color(at(250.0, 46.0), Menu::Words);
                let c = at(302.0, 46.0);
                icon(&mut self.scene.ui, MORE, c.x + 23.0, cy, 1.0, TEXT);
                self.hit(c, Hit::Menu(Menu::Words));
            }
            Tool::Question => {
                let printed = self.notes[id].pages.iter().any(|p| p.back.is_some());
                // The layout a division scaffold drag inside a box will
                // place; choosing it here is the only setup the scaffold
                // needs, because its cells take their roles from where
                // the user drags them.
                // The settings strip is SET wide for every tool. The choice
                // stays compact so a hint fits beside it, and on a worksheet
                // "Find them all" keeps the right end.
                let tail = if printed { 162.0 } else { 0.0 };
                let kinds = rect(s.x + 8.0, cy - 21.0, 160.0, 42.0);
                self.choices(kinds, &[
                    ("Bracket", Hit::DivKind(crate::math::DivKind::Bracket), self.div_kind == crate::math::DivKind::Bracket),
                    ("Partial", Hit::DivKind(crate::math::DivKind::Partial), self.div_kind == crate::math::DivKind::Partial),
                ]);
                // The hint shows only where the tray has room for all of it:
                // a narrow window drops it rather than drawing past the tray.
                // The longest hint that fits whole, or none: never past the tray.
                let (start, end) = (kinds.right() + 12.0, s.right() - 8.0 - tail);
                let hints = ["Drag a box, or inside one for division", "Drag a box, or a scaffold in one", "Drag to make a box"];
                if let Some(hint) = hints.into_iter().find(|h| self.scene.text.width(Face::Regular, 15.0, h) <= end - start) {
                    let l = &mut self.scene.ui;
                    l.text(&mut self.scene.text, Face::Regular, 15.0, start, cy + 5.0, SOFT, hint);
                }
                if printed {
                    let r = rect(s.right() - 154.0, cy - 21.0, 150.0, 42.0);
                    let l = &mut self.scene.ui;
                    l.round(r, 13.0, EDGE, CARD, TEXT);
                    l.text_mid(&mut self.scene.text, Face::SemiBold, 15.0, r.x + r.w / 2.0, cy + 5.0, TEXT, "Find them all");
                    self.hit(r, Hit::FindQuestions);
                }
            }
        }
        if !on {
            self.forget_hits(kept);
        }
    }

    /// A button in the strip, black when it's on. What to draw on it with.
    fn knob(&mut self, c: Rect, on: bool, hit: Hit) -> Rgba {
        if on {
            let k = (c.w.min(c.h) / 2.0).min(21.0);
            self.scene.ui.chosen(rect(c.x + c.w / 2.0 - k, c.y + c.h / 2.0 - k, 2.0 * k, 2.0 * k), 13.0);
        }
        self.hit(c, hit);
        on_pick(on)
    }

    /// The pen's colour, which opens the rest.
    fn own_color(&mut self, r: Rect, menu: Menu) {
        self.swatch(r, self.shelf.kit.color, true);
        self.hit(r, Hit::Menu(menu));
    }

    /// Thin to thick, to slide along.
    fn weigh(&mut self, r: Rect, size: u8, c: Rgba) {
        let cy = r.y + r.h / 2.0;
        let (x0, x1) = (r.x + 16.0, r.right() - 16.0);
        let n = self.weights() as f32;
        let k = size as f32 / (n - 1.0);
        let x = x0 + (x1 - x0) * k;
        let fat = |k: f32| 1.5 + 5.0 * k;
        let l = &mut self.scene.ui;
        l.capsule([x0, cy], [x1, cy], fat(0.0), fat(1.0), LINE);
        l.capsule([x0, cy], [x, cy], fat(0.0), fat(k), TEXT);
        l.round(rect(x - 13.0, cy - 13.0, 26.0, 26.0), 13.0, EDGE, CARD, TEXT);
        let dot = 2.5 + 6.5 * k;
        let rim = self.rim(c);
        self.scene.ui.round(rect(x - dot, cy - dot, 2.0 * dot, 2.0 * dot), dot, 1.0, c, rim);
        if matches!(self.pressed, Some((_, Hit::Weight, ..))) {
            // How it will really look on the page.
            let real = match self.tool {
                Tool::Marker => MARKER_SIZES[size as usize] * self.camera.zoom,
                Tool::Eraser => RUB_SIZES[size as usize],
                _ => SIZES[size as usize] * self.camera.zoom,
            };
            let half = (real + 14.0).max(26.0);
            let up = if self.dock.up.to > 0.5 { r.bottom() + 10.0 } else { r.y - 2.0 * half - 14.0 };
            let l = &mut self.scene.ui;
            l.raised(rect(x - half, up, 2.0 * half, 2.0 * half), 16.0, CARD);
            l.round(rect(x - real, up + half - real, 2.0 * real, 2.0 * real), real, 1.0, c, rim);
        }
        self.hit(r, Hit::Weight);
    }

    /// How many sizes the tool comes in.
    pub(crate) fn weights(&self) -> usize {
        match self.tool {
            Tool::Marker => MARKER_SIZES.len(),
            Tool::Eraser => RUB_SIZES.len(),
            _ => SIZES.len(),
        }
    }

    /// Sliding along the sizes, `u` of the way.
    pub(crate) fn weigh_to(&mut self, u: f32) {
        let size = (u * (self.weights() - 1) as f32).round() as u8;
        let kit = &mut self.shelf.kit;
        match self.tool {
            Tool::Marker => kit.marker_size = size,
            Tool::Eraser => kit.rub_size = size,
            _ => kit.sizes[kit.nib as usize % 4] = size,
        }
        self.dirty = true;
    }

    /// Whether this colour is always in the tray.
    pub(crate) fn is_quick(c: Rgba) -> bool {
        QUICK.iter().any(|&k| PALETTE[k as usize] == c)
    }
}

// Pens are the same colours in the dark, like real ones.

/// A cone with an outline.
fn cone(l: &mut Layer, cx: f32, (y0, r0): (f32, f32), (y1, r1): (f32, f32), c: Rgba) {
    l.capsule([cx, y0], [cx, y1], r0 + EDGE, r1 + EDGE, INK);
    l.capsule([cx, y0], [cx, y1], r0, r1, c);
}

/// A pen standing on `low`, with its nib at `tip`.
fn pen(l: &mut Layer, cx: f32, tip: f32, low: f32, nib: Nib, c: Rgba) {
    let body = |l: &mut Layer, y: f32, fill: Rgba| l.round(rect(cx - 10.0, y, 20.0, low - y), 2.0, EDGE, fill, INK);
    let band = |l: &mut Layer, y: f32| l.round(rect(cx - 10.0, y, 20.0, 9.0), 0.0, EDGE, c, INK);
    match nib {
        Nib::Fountain => {
            l.capsule([cx, tip + 1.0], [cx, tip + 13.0], 0.6 + EDGE, 6.5 + EDGE, INK);
            l.capsule([cx, tip + 13.0], [cx, tip + 22.0], 6.5 + EDGE, 4.5 + EDGE, INK);
            l.capsule([cx, tip + 1.0], [cx, tip + 13.0], 0.6, 6.5, AMBER);
            l.capsule([cx, tip + 13.0], [cx, tip + 22.0], 6.5, 4.5, AMBER);
            l.line(cx, tip + 1.0, cx, tip + 13.0, 1.3, INK);
            l.round(rect(cx - 2.0, tip + 12.0, 4.0, 4.0), 2.0, 0.0, INK, INK);
            body(l, tip + 24.0, PAPER);
            band(l, tip + 24.0);
        }
        Nib::Brush => {
            l.capsule([cx, tip], [cx, tip + 12.0], 0.4 + EDGE, 6.0 + EDGE, INK);
            l.capsule([cx, tip + 12.0], [cx, tip + 20.0], 6.0 + EDGE, 5.0 + EDGE, INK);
            l.capsule([cx, tip], [cx, tip + 12.0], 0.4, 6.0, c);
            l.capsule([cx, tip + 12.0], [cx, tip + 20.0], 6.0, 5.0, c);
            l.round(rect(cx - 8.0, tip + 20.0, 16.0, 14.0), 2.0, EDGE, IDLE, INK);
            body(l, tip + 32.0, PAPER);
        }
        Nib::Pencil => {
            cone(l, cx, (tip + 2.0, 0.8), (tip + 22.0, 9.0), rgb(0xf0d2a4));
            l.capsule([cx, tip + 2.0], [cx, tip + 8.0], 0.8, 3.2, c);
            body(l, tip + 24.0, c);
            // Its flat sides.
            for x in [-4.0, 4.0] {
                l.fill(rect(cx + x - 0.5, tip + 25.0, 1.0, low - tip - 25.0), alpha(INK, 0.35));
            }
        }
        _ => {
            cone(l, cx, (tip + 2.0, 1.4), (tip + 20.0, 8.0), PAPER);
            l.capsule([cx, tip + 2.0], [cx, tip + 9.0], 1.4, 3.8, c);
            body(l, tip + 22.0, PAPER);
            band(l, tip + 30.0);
        }
    }
}

fn marker(l: &mut Layer, cx: f32, tip: f32, low: f32, c: Rgba) {
    l.face([cx - 6.5, tip + 7.0], [13.0, -6.0], [0.0, 14.0], EDGE, c, INK);
    l.round(rect(cx - 9.0, tip + 14.0, 18.0, 14.0), 3.0, EDGE, PAPER, INK);
    let y = tip + 23.0;
    l.round(rect(cx - 12.0, y, 24.0, low - y), 4.0, EDGE, c, INK);
    l.round(rect(cx - 12.0, y + 8.0, 24.0, 10.0), 0.0, EDGE, PAPER, INK);
}

fn eraser(l: &mut Layer, cx: f32, tip: f32, low: f32) {
    l.round(rect(cx - 12.0, tip + 2.0, 24.0, 30.0), 8.0, EDGE, PINK, INK);
    let y = tip + 20.0;
    l.round(rect(cx - 13.0, y, 26.0, low - y), 2.0, EDGE, COBALT, INK);
    l.round(rect(cx - 13.0, y + 8.0, 26.0, 7.0), 0.0, EDGE, PAPER, INK);
}
