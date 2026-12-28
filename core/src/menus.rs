//! Everything that pops up from a button.
use crate::app::*;
use crate::chrome::on_pick;
use crate::dock::place_of;
use crate::draw::{rect, Face, Layer, Rect, EDGE};
use crate::icons::*;
use crate::model::{List, Look, Nib, Point, Side, State};
use crate::paper::ribbon;
use crate::settings::{Set, Topic, MOST_PENS};
use crate::shapes::Shape;
use crate::store::{self, Sort, View};
use crate::theme::*;

struct Row {
    icon: Icon,
    label: String,
    hit: Hit,
    on: bool,
    color: Option<Rgba>,
}

fn row(icon: Icon, label: &str, hit: Hit) -> Row {
    Row { icon, label: label.into(), hit, on: false, color: None }
}

/// A wavy line showing how a nib writes.
fn sample(l: &mut Layer, nib: Nib, size: f32, r: Rect, c: Rgba) {
    let n = 28;
    let points: Vec<Point> = (0..=n)
        .map(|i| {
            let t = i as f32 / n as f32;
            let press = (t * std::f32::consts::PI).sin();
            let across = (t * 9.0).cos().abs();
            let k = match nib {
                Nib::Fountain => 0.4 + 1.1 * press,
                Nib::Brush => 0.4 + 1.5 * across,
                _ => 1.0,
            };
            Point { x: r.x + t * r.w, y: r.y + r.h / 2.0 - (t * 9.0).sin() * r.h * 0.3, r: size * k }
        })
        .collect();
    ribbon(l, &points, nib, 0.0, c);
}

const WIDE: f32 = 276.0 + 32.0;
/// How tall the colours are.
const COLORS: f32 = 4.0 * 46.0;

impl App {
    /// The box a menu sits in, kept on screen.
    pub(crate) fn popup(&mut self, x: f32, y: f32, w: f32, h: f32) -> Rect {
        self.popup_from(x, y, w, h, -12.0)
    }

    /// A menu that slides into place from `from` further down.
    fn popup_from(&mut self, x: f32, y: f32, w: f32, h: f32, from: f32) -> Rect {
        let w = w.min((self.w - 16.0).max(1.0)).max(1.0);
        let h = h.min((self.h - 24.0).max(1.0)).max(1.0);
        let y = (y.clamp(8.0, (self.h - h - 16.0).max(8.0)).round() + from * (1.0 - self.pop.now(self.now)))
            .clamp(8.0, (self.h - h - 8.0).max(8.0));
        let r = rect(x.clamp(8.0, (self.w - w - 8.0).max(8.0)).round(), y, w, h);
        let l = &mut self.scene.ui;
        l.raised(r, 16.0, CARD);
        self.hit(r.grow(8.0), Hit::Chrome);
        r
    }

    /// The box of a menu that opens from the `i`th tool.
    fn popup_at(&mut self, i: usize, h: f32) -> Rect {
        let (c, b) = (self.spot(i), self.dock_box());
        let w = WIDE.min((self.w - 16.0).max(1.0)).max(1.0);
        let h = h.min((self.h - 24.0).max(1.0)).max(1.0);
        let x = c.x + c.w / 2.0 - w / 2.0;
        match self.floor() < self.h {
            true => self.popup_from(x, b.y - 18.0 - h, w, h, 12.0),
            false => self.popup(x, b.bottom() + 10.0, w, h),
        }
    }

    fn rows(&mut self, rows: Vec<Row>, x: f32, y: f32) {
        self.rows_and(rows, x, y, 0.0);
    }

    /// A menu of rows with `more` room under them.
    fn rows_and(&mut self, rows: Vec<Row>, x: f32, y: f32, more: f32) -> Rect {
        let count = rows.len().max(1) as f32;
        let h = (((self.h - 40.0 - more).max(24.0)) / count).clamp(24.0, 50.0);
        let wide = rows.iter().map(|r| self.scene.text.width(Face::Regular, 17.0, &r.label)).fold(120.0, f32::max);
        let max_w = (self.w - 16.0).max(120.0);
        let b = self.popup(x, y, (wide + 116.0).min(max_w), rows.len() as f32 * h + 16.0 + more);
        let max_rows = (((b.h - 16.0 - more).max(0.0)) / h).floor().max(1.0) as usize;
        for (i, r) in rows.into_iter().take(max_rows).enumerate() {
            let c = rect(b.x + 6.0, b.y + 8.0 + i as f32 * h, b.w - 12.0, h);
            let label_room = (c.w - 56.0 - if r.on { 36.0 } else { 12.0 }).max(16.0);
            let label = self.scene.text.fit(Face::Regular, 17.0, &r.label, label_room);
            let l = &mut self.scene.ui;
            if r.on {
                l.round(rect(c.x + 2.0, c.y + 2.0, c.w - 4.0, (h - 4.0).max(4.0)), 10.0, 0.0, PICK, PICK);
            }
            icon(l, r.icon, c.x + 28.0, c.y + h / 2.0, 0.9, r.color.unwrap_or(on_pick(r.on)));
            l.text(&mut self.scene.text, Face::Regular, 17.0, c.x + 56.0, c.y + h / 2.0 + 6.0, on_pick(r.on), &label);
            if r.on {
                icon(l, CHECK, c.right() - 24.0, c.y + h / 2.0, 0.75, CARD);
            }
            self.hit(c, r.hit);
        }
        b
    }

    /// A track with one choice picked.
    pub(crate) fn choices(&mut self, r: Rect, names: &[(&str, Hit, bool)]) {
        let w = r.w / names.len() as f32;
        self.scene.ui.round(r, 12.0, EDGE, CARD, TEXT);
        for (i, (name, hit, on)) in names.iter().enumerate() {
            let c = rect(r.x + i as f32 * w, r.y, w, r.h);
            let l = &mut self.scene.ui;
            if *on {
                l.chosen(c, 12.0);
            }
            let (face, ink) = if *on { (Face::SemiBold, CARD) } else { (Face::Regular, SOFT) };
            let label = self.scene.text.fit(face, 15.0, name, (w - 8.0).max(12.0));
            l.text_mid(&mut self.scene.text, face, 15.0, c.x + w / 2.0, c.y + r.h / 2.0 + 5.0, ink, &label);
            self.hit(c, *hit);
        }
    }

    /// Dots of growing size.
    fn dots(&mut self, r: Rect, sizes: &[f32], on: usize, color: Rgba, hit: impl Fn(u8) -> Hit) {
        let w = r.w / sizes.len() as f32;
        let rim = self.rim(color);
        for (i, s) in sizes.iter().enumerate() {
            let c = rect(r.x + i as f32 * w, r.y, w, r.h);
            let (cx, cy) = (c.x + w / 2.0, c.y + r.h / 2.0);
            let l = &mut self.scene.ui;
            let box_s = w.min(r.h).min(44.0);
            if i == on {
                // Some of these colours would vanish on black.
                l.round(rect(cx - box_s / 2.0, cy - box_s / 2.0, box_s, box_s), (box_s * 0.27).min(12.0), EDGE, BASE, TEXT);
            }
            let rad = (*s).min(box_s * 0.42);
            l.round(rect(cx - rad, cy - rad, 2.0 * rad, 2.0 * rad), rad, 1.0, color, rim);
            self.hit(c, hit(i as u8));
        }
    }

    /// The edge of a dab of colour, so it shows up whatever it's on.
    pub(crate) fn rim(&self, c: Rgba) -> Rgba {
        match () {
            _ if self.dark() && dark(c) => SOFT,
            _ if c == PAPER => IDLE,
            _ => mix(c, INK, 0.3),
        }
    }

    /// One round swatch, ringed if it's the one in use.
    pub(crate) fn swatch(&mut self, r: Rect, c: Rgba, on: bool) {
        let (cx, cy) = (r.x + r.w / 2.0, r.y + r.h / 2.0);
        let round = |k: f32| rect(cx - k, cy - k, 2.0 * k, 2.0 * k);
        // A cell narrower than the swatch shrinks it, so neighbours never
        // overlap or steal each other's taps.
        let fit = (r.w.min(r.h) / 38.0).min(1.0);
        let rim = self.rim(c);
        let l = &mut self.scene.ui;
        if on {
            l.round(round(17.5 * fit), 17.5 * fit, 2.0, CARD, TEXT);
        }
        let k = if on { 12.5 } else { 14.0 } * fit;
        l.round(round(k), k, 1.0, c, rim);
    }

    /// Every colour at once.
    pub(crate) fn wheel(&mut self, r: Rect) {
        let fit = (r.w.min(r.h) / 28.0).min(1.0);
        let q = rect(r.x + r.w / 2.0 - 14.0 * fit, r.y + r.h / 2.0 - 14.0 * fit, 28.0 * fit, 28.0 * fit);
        let l = &mut self.scene.ui;
        for (k, c) in [PINK, AMBER, COBALT, MINT].into_iter().enumerate() {
            l.fill(rect(q.x + (k % 2) as f32 * 14.0 * fit, q.y + (k / 2) as f32 * 14.0 * fit, 14.0 * fit, 14.0 * fit), c);
        }
        l.crop(q, 14.0 * fit, CARD, TEXT, false);
    }

    /// The pen colours, then ones of your own, scaled to fit `area` on narrow
    /// or short screens (46×46 per cell at full tablet width).
    fn palette(&mut self, area: Rect, on: Rgba) {
        let cw = (area.w / 6.0).clamp(1.0, 46.0);
        let ch = (area.h / 4.0).clamp(1.0, 46.0);
        let at = |i: usize| rect(area.x + (i % 6) as f32 * cw, area.y + (i / 6) as f32 * ch, cw, ch);
        for (i, c) in PALETTE.into_iter().enumerate() {
            self.swatch(at(i), c, c == on);
            self.hit(at(i), Hit::Color(i as u8));
        }
        let mixed = self.shelf.prefs.inks.clone();
        for (i, c) in mixed.into_iter().take(4).enumerate() {
            self.swatch(at(18 + i), c, c == on);
            self.hit(at(18 + i), Hit::Ink(c));
        }
        let l = &mut self.scene.ui;
        let b = at(22);
        let drop_scale = 0.95 * (cw.min(ch) / 46.0).min(1.0);
        icon(l, DROPPER, b.x + b.w / 2.0, b.y + b.h / 2.0, drop_scale, TEXT);
        let m = at(23);
        self.wheel(m);
        self.hit(b, Hit::Dropper);
        self.hit(m, Hit::Menu(Menu::Colors));
    }

    fn divider(&mut self, b: Rect, y: f32) {
        self.scene.ui.fill(rect(b.x + 20.0, y, b.w - 40.0, 1.0), LINE);
    }

    /// A toggle with a picture on it.
    fn toggle(&mut self, c: Rect, on: bool, hit: Hit) -> Rgba {
        if on {
            self.scene.ui.chosen(c.grow(-3.0), 12.0);
        }
        self.hit(c, hit);
        on_pick(on)
    }

    pub(crate) fn draw_menu(&mut self) {
        let Some(menu) = self.menu else { return };
        if self.note().is_none() {
            // A tap anywhere else only closes the menu.
            self.hit(rect(0.0, 0.0, self.w, self.h), Hit::Dismiss);
        }
        let kit = self.shelf.kit;
        let under = self.head() + 8.0;
        let [mx, my] = self.menu_at;
        match menu {
            Menu::Pen => self.draw_pens(),
            Menu::Marker => {
                let b = self.popup_at(1, 198.0);
                let sy = (b.h / 198.0).min(1.0);
                let step = ((b.w - 32.0) / MARKERS.len() as f32).clamp(1.0, 46.0);
                let sh = (46.0 * sy).min(step);
                for (i, c) in MARKERS.into_iter().enumerate() {
                    let r = rect(b.x + 16.0 + i as f32 * step, b.y + 12.0 * sy, step, sh.max(1.0));
                    self.swatch(r, c, kit.marker == c);
                    self.hit(r, Hit::Marker(i as u8));
                }
                self.divider(b, b.y + 68.0 * sy);
                self.dots(rect(b.x + 16.0, b.y + 70.0 * sy, b.w - 32.0, 68.0 * sy), &[6.0, 10.0, 15.0], kit.marker_size as usize, kit.marker, Hit::MarkerSize);
                self.divider(b, b.y + 140.0 * sy);
                self.choices(rect(b.x + 16.0, b.y + 150.0 * sy, b.w - 32.0, 38.0 * sy), &[("Freehand", Hit::Straight(false), !kit.straight), ("Straight", Hit::Straight(true), kit.straight)]);
            }
            Menu::Eraser => {
                let b = self.popup_at(2, 246.0);
                let sy = (b.h / 246.0).min(1.0);
                self.choices(rect(b.x + 16.0, b.y + 16.0 * sy, b.w - 32.0, 44.0 * sy), &[("Whole stroke", Hit::Rub(false), !kit.rub), ("Part of it", Hit::Rub(true), kit.rub)]);
                self.dots(rect(b.x + 16.0, b.y + 68.0 * sy, b.w - 32.0, 72.0 * sy), &[5.0, 10.0, 17.0], kit.rub_size as usize, IDLE, Hit::RubSize);
                self.divider(b, b.y + 144.0 * sy);
                let rh = 50.0 * sy;
                for (i, (glyph, name, on, hit)) in [(HIGHLIGHT, "Highlighter only", kit.rub_marker, Hit::RubMarker), (TRASH, "Clear this page", false, Hit::ClearPage)].into_iter().enumerate() {
                    let r = rect(b.x + 6.0, b.y + 145.0 * sy + i as f32 * rh, b.w - 12.0, rh);
                    let label = self.scene.text.fit(Face::Regular, 17.0, name, (r.w - 80.0).max(16.0));
                    let l = &mut self.scene.ui;
                    if on {
                        l.round(r.grow(-2.0), 10.0, 0.0, PICK, PICK);
                        icon(l, CHECK, r.right() - 24.0, r.y + rh / 2.0, 0.75, CARD);
                    }
                    icon(l, glyph, r.x + 26.0, r.y + rh / 2.0, 0.9, on_pick(on));
                    l.text(&mut self.scene.text, Face::Regular, 17.0, r.x + 52.0, r.y + rh / 2.0 + 6.0, on_pick(on), &label);
                    self.hit(r, hit);
                }
            }
            Menu::Lasso => {
                let b = self.popup_at(3, 76.0);
                let pad = (16.0f32).min(b.h * 0.2);
                self.choices(rect(b.x + 16.0, b.y + pad, b.w - 32.0, (b.h - 2.0 * pad).max(16.0)), &[("Freehand", Hit::LassoBox(false), !kit.lasso_box), ("Box", Hit::LassoBox(true), kit.lasso_box)]);
            }
            Menu::Shape => {
                let b = self.popup_at(4, 182.0);
                let sy = (b.h / 182.0).min(1.0);
                let all = [(Shape::Any, SCRIBBLE, "Any"), (Shape::Line, LINE_, "Line"), (Shape::Arrow, ARROW, "Arrow"), (Shape::Box, BOX, "Box"), (Shape::Ellipse, ROUND, "Circle"), (Shape::Triangle, TRIANGLE, "Triangle")];
                let w = (b.w - 16.0) / 3.0;
                let rh = 89.0 * sy;
                for (i, (s, glyph, name)) in all.into_iter().enumerate() {
                    let c = rect(b.x + 8.0 + (i % 3) as f32 * w, b.y + 2.0 * sy + (i / 3) as f32 * rh, w, rh);
                    let l = &mut self.scene.ui;
                    let on = kit.shape == s;
                    if on {
                        l.chosen(c.grow(-5.0), 12.0);
                    }
                    icon(l, glyph, c.x + w / 2.0, c.y + 35.0 * sy, 1.3 * sy.min(w / 96.0).min(1.0), on_pick(on));
                    l.text_mid(&mut self.scene.text, Face::Regular, 15.0, c.x + w / 2.0, c.y + 73.0 * sy, on_pick(on), name);
                    self.hit(c, Hit::Shape(s));
                }
            }
            Menu::Words => self.draw_styles(),
            Menu::Recolor => {
                let w = WIDE.min((self.w - 16.0).max(1.0));
                let b = self.popup(mx - w / 2.0, my + 20.0, w, COLORS + 24.0);
                let sy = (b.h / (COLORS + 24.0)).min(1.0);
                self.palette(rect(b.x + 16.0, b.y + 12.0 * sy, b.w - 32.0, (b.h - 24.0 * sy).max(4.0)), [0; 4]);
            }
            Menu::Colors => {
                let w = WIDE.min((self.w - 16.0).max(1.0));
                self.draw_mixer(mx - w / 2.0, under.max((my - 330.0).min(self.floor() - 328.0)));
            }
            Menu::Style => {
                let Screen::Note(i) = self.screen else { return };
                let w = 460f32.min(self.w - 24.0);
                let rows = if w < 452.0 { 3.0 } else { 2.0 };
                let b = self.popup(self.w, under, w, rows * 112.0 + 92.0);
                let (template, tint) = (self.notes[i].template, self.notes[i].tint);
                self.papers(b.x + 16.0, b.y + 10.0, b.w - 32.0, (b.h - 20.0).max(60.0), template, tint, Hit::Template, Hit::Tint);
            }
            Menu::Insert => {
                let mut v = Vec::new();
                if self.can.pictures {
                    v.push(row(PICTURE, "Picture", Hit::Picture));
                }
                if self.can.camera {
                    v.push(row(CAMERA, "Take a photo", Hit::Camera));
                    v.push(row(CAMERA, "Scan a worksheet page", Hit::Scan));
                }
                if self.can.pdfs {
                    v.push(row(NOTE, "PDF", Hit::Pdf));
                }
                v.push(row(WORDS, "Text box", Hit::Tool(Tool::Words)));
                v.push(row(GRAPH, "Graph", Hit::Equation));
                if self.can.audio && self.recording.is_none() {
                    v.push(row(MIC, "Record sound", Hit::Record));
                }
                v.push(row(PAGES, "Page", Hit::AddPage));
                self.rows(v, self.w, under);
            }
            Menu::Ai => self.draw_helper(under),
            Menu::More => {
                let Screen::Note(i) = self.screen else { return };
                let n = &self.notes[i];
                let mut v = vec![
                    row(PAPER_, "Paper", Hit::Menu(Menu::Style)),
                    row(RENAME, "Rename", Hit::Rename(i)),
                    row(STAR, if n.starred { "Remove favorite" } else { "Favorite" }, Hit::Star(i)),
                    row(TAG, "Tags", Hit::Tags(i)),
                    row(FOLDER, "Move to folder", Hit::MoveNote(i)),
                    row(LOCK, if n.locked { "Unlock" } else { "Lock" }, Hit::LockNote(i)),
                ];
                if self.can.export || self.can.share || self.can.shot || self.can.print {
                    v.push(row(SHARE, "Share and save", Hit::Menu(Menu::Share)));
                }
                v.push(Row { on: kit.finger, ..row(HAND, "Draw with finger", Hit::Finger) });
                v.push(Row { on: self.shelf.prefs.still, ..row(SEARCH, "Lock zoom", Hit::Set(Set::Still)) });
                v.push(row(EXPAND, "Full screen", Hit::Full));
                v.push(row(INFO, "Details", Hit::Menu(Menu::Info(i))));
                if !n.clips.is_empty() {
                    v.insert(0, row(MIC, &format!("Recordings ({})", n.clips.len()), Hit::Menu(Menu::Clips)));
                }
                v.push(row(TRASH, "Move to Trash", Hit::Trash(i)));
                self.rows(v, self.w, under);
            }
            Menu::Share => {
                let mut v = Vec::new();
                if self.can.share {
                    v.push(row(SHARE, "Share PDF", Hit::Share));
                }
                if self.can.export {
                    v.push(row(EXPORT, "Save as PDF", Hit::Export));
                    if let (Some(q), Screen::Note(i)) = (self.focus, self.screen) {
                        if self.notes[i].questions.get(q).is_some_and(|q| q.script.is_none()) {
                            v.push(row(EXPORT, "Clean copy of question", Hit::CleanCopy(q)));
                        }
                    }
                }
                if self.can.shot {
                    v.push(row(PICTURE, "Save page as picture", Hit::SavePicture));
                }
                if self.can.print {
                    v.push(row(PRINT, "Print", Hit::Print));
                }
                self.rows(v, self.w, under);
            }
            Menu::Info(i) => self.draw_info(i),
            Menu::Clips => {
                let Screen::Note(i) = self.screen else { return };
                let clips = self.notes[i].clips.clone();
                let count = clips.len().max(1) as f32;
                let row_h = (((self.h - 40.0).max(28.0)) / count).clamp(28.0, 52.0);
                let b = self.popup(self.w, under, 300.0, clips.len() as f32 * row_h + 16.0);
                let max_rows = (((b.h - 16.0).max(0.0)) / row_h).floor().max(1.0) as usize;
                for (k, c) in clips.iter().enumerate().take(max_rows) {
                    let r = rect(b.x + 6.0, b.y + 8.0 + k as f32 * row_h, b.w - 12.0, row_h);
                    let on = self.playing.is_some_and(|p| p.0 == k);
                    let dur = store::length(c.seconds);
                    let dur_w = self.scene.text.width(Face::Regular, 16.0, &dur);
                    let dur_x = (r.right() - 58.0 - dur_w).max(r.x + 120.0);
                    let name = self.scene.text.fit(Face::Regular, 18.0, &format!("Recording {}", k + 1), (dur_x - (r.x + 54.0) - 8.0).max(24.0));
                    let l = &mut self.scene.ui;
                    if on {
                        l.chosen(r.grow(-2.0), 12.0);
                    }
                    icon(l, if on { STOP } else { PLAY }, r.x + 28.0, r.y + row_h / 2.0, 0.85, on_pick(on));
                    let t = &mut self.scene.text;
                    l.text(t, Face::Regular, 18.0, r.x + 54.0, r.y + row_h / 2.0 + 6.0, on_pick(on), &name);
                    if dur_x + dur_w <= r.right() - 48.0 {
                        l.text(t, Face::Regular, 16.0, dur_x, r.y + row_h / 2.0 + 6.0, if on { CARD } else { SOFT }, &dur);
                    }
                    icon(l, TRASH, r.right() - 28.0, r.y + row_h / 2.0, 0.85, on_pick(on));
                    self.hit(r, Hit::Clip(k));
                    self.hit(rect(r.right() - 56.0, r.y, 56.0, row_h), Hit::DropClip(k));
                }
            }
            Menu::Paste => {
                let mut v = vec![row(LASSO, "Select all", Hit::SelectAll)];
                if !self.clipboard.is_empty() {
                    v.insert(0, row(PASTE, "Paste", Hit::Paste));
                }
                self.rows(v, mx + 8.0, my + 8.0);
            }
            Menu::Note(i) => {
                let n = &self.notes[i];
                let v = if n.trashed.is_some() {
                    vec![row(UNDO, "Restore", Hit::Restore(i)), row(TRASH, "Delete forever", Hit::Sure(Sure::Destroy(i)))]
                } else {
                    vec![
                        row(RENAME, "Rename", Hit::Rename(i)),
                        row(STAR, if n.starred { "Remove favorite" } else { "Favorite" }, Hit::Star(i)),
                        row(TAG, "Tags", Hit::Tags(i)),
                        row(FOLDER, "Move to folder", Hit::MoveNote(i)),
                        row(LOCK, if n.locked { "Unlock" } else { "Lock" }, Hit::LockNote(i)),
                        row(COPY, "Duplicate", Hit::CopyNote(i)),
                        row(CHECK, "Select", Hit::Select(i)),
                        row(INFO, "Details", Hit::Menu(Menu::Info(i))),
                        row(TRASH, "Delete", Hit::Trash(i)),
                    ]
                };
                self.rows(v, mx - 20.0, my + 14.0);
            }
            Menu::Move => {
                let here = match (self.screen, self.picked.notes.as_slice()) {
                    (Screen::Note(i), _) | (_, &[i]) => Some(self.notes[i].folder),
                    _ => None,
                };
                let mut v = vec![Row { on: here == Some(None), ..row(NOTE, "No folder", Hit::MoveTo(None)) }];
                for (deep, i) in self.tree() {
                    let f = &self.shelf.folders[i];
                    let label = format!("{}{}", "     ".repeat(deep), f.name);
                    v.push(Row { color: Some(mix(f.color, INK, 0.12)), on: here == Some(Some(f.id)), ..row(FOLDER, &label, Hit::MoveTo(Some(f.id))) });
                }
                self.rows(v, mx - 60.0, my);
            }
            Menu::Folder(i) => {
                let v = vec![row(RENAME, "Rename", Hit::RenameFolder(i)), row(PLUS, "New folder inside", Hit::SubFolder(i)), row(TRASH, "Remove folder", Hit::Sure(Sure::DropFolder(i)))];
                let b = self.rows_and(v, mx, my + 8.0, 56.0);
                let now = self.shelf.folders[i].color;
                let w = (b.w - 20.0) / BLOCKS.len() as f32;
                self.divider(b, b.bottom() - 60.0);
                for (k, c) in BLOCKS.into_iter().enumerate() {
                    let r = rect(b.x + 10.0 + k as f32 * w, b.bottom() - 56.0, w, 48.0);
                    self.swatch(r, c, c == now);
                    self.hit(r, Hit::FolderColor(i, k as u8));
                }
            }
            Menu::Sort => {
                let (sort, view) = (self.shelf.sort, self.shelf.view);
                let by = |s: Sort, glyph: Icon, name: &str| Row { on: sort == s, ..row(glyph, name, Hit::Set(Set::Sort(s))) };
                let mut v = vec![
                    by(Sort::Edited, SORT, "Last edited"),
                    by(Sort::Made, NOTE, "Date made"),
                    by(Sort::Name, WORDS, "Name"),
                    Row { on: self.shelf.flipped, ..row(DOWN, "Other way round", Hit::Set(Set::Flipped)) },
                    Row { on: self.shelf.prefs.stars_first, ..row(STAR, "Favorites first", Hit::Set(Set::StarsFirst)) },
                ];
                if !self.switches() {
                    v.extend([
                        Row { on: view == View::Grid, ..row(GRID, "Covers", Hit::Look(View::Grid)) },
                        Row { on: view == View::List, ..row(LIST, "List", Hit::Look(View::List)) },
                        Row { on: view == View::Blocks, ..row(CUBE, "Blocks", Hit::Look(View::Blocks)) },
                    ]);
                }
                if !self.shown().is_empty() {
                    v.push(row(CHECK, "Select notes", Hit::SelectNone));
                }
                if self.can.pdfs {
                    v.push(row(EXPORT, "Open a PDF", Hit::ImportPdf));
                }
                self.rows(v, self.w, HEAD);
            }
            Menu::New => {
                let mut v = vec![row(PEN, "Blank note", Hit::BlankNote)];
                if self.can.pdfs {
                    v.push(row(NOTE, "Open a worksheet (PDF)", Hit::ImportPdf));
                }
                if self.can.camera {
                    v.push(row(CAMERA, "Scan a worksheet", Hit::Scan));
                }
                let h = v.len() as f32 * 50.0 + 16.0;
                self.rows(v, self.w - 36.0, self.h - 112.0 - h);
            }
            Menu::Bin => self.rows(vec![row(TRASH, "Empty Trash", Hit::Sure(Sure::EmptyTrash))], self.w, HEAD),
            Menu::Page(p) => {
                let Screen::Note(i) = self.screen else { return };
                let pages = &self.notes[i].pages;
                let Some(page) = pages.get(p) else { return };
                let mut v = vec![
                    Row { on: page.starred, ..row(MARK, "Bookmark", Hit::StarPage(p)) },
                    row(PLUS, "Add page before", Hit::PageBefore(p)),
                    row(COPY, "Duplicate", Hit::PageCopy(p)),
                ];
                if p > 0 {
                    v.push(row(UP, "Move up", Hit::PageUp(p)));
                }
                if p + 1 < pages.len() {
                    v.push(row(DOWN, "Move down", Hit::PageDown(p)));
                }
                v.push(row(TRASH, "Delete page", Hit::PageGone(p)));
                self.rows(v, mx - 220.0, my);
            }
        }
    }

    /// Nibs, sizes, colours, and pens kept for later.
    fn draw_pens(&mut self) {
        let kit = self.shelf.kit;
        let full_h = 250.0 + COLORS;
        let b = self.popup_at(place_of(self.tool), full_h);
        let sy = (b.h / full_h).min(1.0);
        let nibs = [(Nib::Ball, "Ball"), (Nib::Fountain, "Fountain"), (Nib::Brush, "Brush"), (Nib::Pencil, "Pencil")];
        let w = (b.w - 16.0) / 4.0;
        for (i, (nib, name)) in nibs.into_iter().enumerate() {
            let c = rect(b.x + 8.0 + i as f32 * w, b.y + 4.0 * sy, w, 92.0 * sy);
            let label = self.scene.text.fit(Face::Regular, 14.0, name, (w - 6.0).max(12.0));
            let l = &mut self.scene.ui;
            let on = kit.nib == nib;
            if on {
                l.chosen(rect(c.x + 4.0, c.y + 4.0 * sy, (w - 8.0).max(4.0), (82.0 * sy).max(8.0)), 12.0);
            }
            sample(l, nib, 1.9, rect(c.x + 14.0, c.y + 10.0 * sy, (w - 28.0).max(4.0), (50.0 * sy).max(4.0)), on_pick(on));
            l.text_mid(&mut self.scene.text, Face::Regular, 14.0, c.x + w / 2.0, c.y + 76.0 * sy, on_pick(on), &label);
            self.hit(c, Hit::Nib(nib));
        }
        self.divider(b, b.y + 94.0 * sy);
        self.dots(rect(b.x + 16.0, b.y + 100.0 * sy, b.w - 32.0, 64.0 * sy), &SIZES.map(|s| s * 2.4 + 0.6), kit.sizes[kit.nib as usize % 4] as usize, kit.color, Hit::Size);
        self.divider(b, b.y + 168.0 * sy);
        self.palette(rect(b.x + 16.0, b.y + 178.0 * sy, b.w - 32.0, COLORS * sy), kit.color);
        let y = b.y + (186.0 + COLORS) * sy;
        self.divider(b, y);
        let (pens, now) = (self.shelf.prefs.pens.clone(), self.pen_now());
        let w = (b.w - 32.0) / (MOST_PENS + 1) as f32;
        let row_h = 48.0 * sy;
        let at = |i: usize| rect(b.x + 16.0 + i as f32 * w, y + 8.0 * sy, w, row_h);
        for (i, p) in pens.iter().enumerate() {
            let c = at(i).grow(-2.0);
            let l = &mut self.scene.ui;
            // On white, like the page they'll write on.
            l.round(c, 10.0, if *p == now { 2.5 } else { 1.0 }, PAPER, if *p == now { TEXT } else { IDLE });
            sample(l, p.nib, SIZES[p.size as usize % 5], rect(c.x + 9.0, c.y, (c.w - 18.0).max(2.0), c.h), p.color);
            self.hit(at(i), Hit::UsePen(i as u8));
        }
        let kept = pens.contains(&now);
        if kept || pens.len() < MOST_PENS {
            let c = at(MOST_PENS);
            icon(&mut self.scene.ui, if kept { TRASH } else { PLUS }, c.x + c.w / 2.0, c.y + c.h / 2.0, 0.8, TEXT);
            self.hit(c, Hit::SavePen);
        }
        if pens.is_empty() {
            let label = self.scene.text.fit(Face::Regular, 16.0, "Keep this pen for later", (b.w - 84.0).max(24.0));
            self.scene.ui.text(&mut self.scene.text, Face::Regular, 16.0, b.x + 24.0, y + 38.0 * sy, SOFT, &label);
            self.hit(rect(b.x + 8.0, y + 4.0 * sy, b.w - 16.0, 56.0 * sy), Hit::SavePen);
        }
    }

    /// How typed words look.
    fn draw_styles(&mut self) {
        let kit = self.shelf.kit;
        let k = kit.look;
        let full_h = 222.0 + COLORS;
        let b = self.popup_at(place_of(Tool::Words), full_h);
        let sy = (b.h / full_h).min(1.0);
        let w = (b.w - 32.0) / 4.0;
        for (i, s) in [18.0, 22.0, 28.0, 36.0].into_iter().enumerate() {
            let c = rect(b.x + 16.0 + i as f32 * w, b.y + 10.0 * sy, w, 56.0 * sy);
            let ink = self.toggle(c, kit.words as usize == i, Hit::Words(i as u8));
            self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, s * sy.max(0.7), c.x + w / 2.0, c.y + c.h / 2.0 + s * sy.max(0.7) * 0.35, ink, "A");
        }
        let w = (b.w - 32.0) / 7.0;
        let at = |i: usize| rect(b.x + 16.0 + i as f32 * w, b.y + 70.0 * sy, w, 48.0 * sy);
        let faces = [
            ("B", k.bold, Hit::Bold),
            ("U", k.under, Hit::Style(Look { under: !k.under, ..k })),
            ("S", k.strike, Hit::Style(Look { strike: !k.strike, ..k })),
            ("A", k.fill, Hit::Style(Look { fill: !k.fill, ..k })),
        ];
        for (i, (s, on, hit)) in faces.into_iter().enumerate() {
            let c = at(i);
            let ink = self.toggle(c, on, hit);
            let (cx, cy) = (c.x + w / 2.0, c.y + c.h / 2.0);
            let l = &mut self.scene.ui;
            let ink = if s == "A" { INK } else { ink };
            if s == "A" {
                l.round(rect(cx - 11.0, cy - 12.0 * sy, 22.0, 24.0 * sy), 4.0, 0.0, MARKERS[0], MARKERS[0]);
            }
            l.text_mid(&mut self.scene.text, if s == "B" { Face::SemiBold } else { Face::Regular }, 21.0, cx, cy + 8.0, ink, s);
            match s {
                "U" => l.fill(rect(cx - 8.0, cy + 12.0, 16.0, 1.5), ink),
                "S" => l.fill(rect(cx - 9.0, cy, 18.0, 1.5), ink),
                _ => {}
            }
        }
        for (i, (side, glyph)) in [(Side::Left, SIDE_L), (Side::Middle, SIDE_M), (Side::Right, SIDE_R)].into_iter().enumerate() {
            let c = at(4 + i);
            let ink = self.toggle(c, k.side == side, Hit::Style(Look { side, ..k }));
            icon(&mut self.scene.ui, glyph, c.x + w / 2.0, c.y + c.h / 2.0, 0.85, ink);
        }
        let list = |l: List, name: &'static str| (name, Hit::Style(Look { list: l, ..k }), k.list == l);
        self.choices(rect(b.x + 16.0, b.y + 126.0 * sy, b.w - 32.0, 40.0 * sy), &[list(List::None, "Plain"), list(List::Dots, "Dots"), list(List::Numbers, "1 2 3"), list(List::Checks, "To-do")]);
        self.divider(b, b.y + 178.0 * sy);
        self.palette(rect(b.x + 16.0, b.y + 186.0 * sy, b.w - 32.0, COLORS * sy), kit.color);
        self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, 15.0, b.x + b.w / 2.0, b.bottom() - 18.0 * sy, SOFT, "Tap the page to type");
    }

    /// Any colour at all.
    fn draw_mixer(&mut self, x: f32, y: f32) {
        let b = self.popup(x, y, WIDE, 310.0);
        let sy = (b.h / 310.0).min(1.0);
        let hsv = self.hsv;
        let box_ = rect(b.x + 16.0, b.y + 16.0 * sy, b.w - 32.0, 180.0 * sy);
        let bar = rect(b.x + 16.0, b.y + 208.0 * sy, b.w - 32.0, 32.0 * sy);
        let l = &mut self.scene.ui;
        const NX: usize = 24;
        const NY: usize = 16;
        const NH: usize = 48;
        let cell = |r: Rect, i: usize, j: usize, nx: usize, ny: usize| rect(r.x + r.w * i as f32 / nx as f32, r.y + r.h * j as f32 / ny as f32, r.w / nx as f32, r.h / ny as f32);
        for j in 0..NY {
            for i in 0..NX {
                let c = from_hsv([hsv[0], (i as f32 + 0.5) / NX as f32, 1.0 - (j as f32 + 0.5) / NY as f32]);
                l.fill(cell(box_, i, j, NX, NY), c);
            }
        }
        l.crop(box_, 12.0, CARD, TEXT, false);
        for i in 0..NH {
            l.fill(cell(bar, i, 0, NH, 1), from_hsv([i as f32 / NH as f32, 1.0, 1.0]));
        }
        l.crop(bar, 12.0, CARD, TEXT, false);
        let now = from_hsv(hsv);
        let (kx, ky) = (box_.x + box_.w * hsv[1], box_.y + box_.h * (1.0 - hsv[2]));
        l.round(rect(kx - 12.0, ky - 12.0, 24.0, 24.0), 12.0, 4.0, now, INK);
        l.round(rect(kx - 10.5, ky - 10.5, 21.0, 21.0), 10.5, 2.5, now, PAPER);
        let hx = (bar.x + bar.w * hsv[0]).clamp(bar.x + 8.0, (bar.right() - 8.0).max(bar.x + 8.0));
        l.round(rect(hx - 7.0, bar.y - 4.0, 14.0, bar.h + 8.0), 7.0, 2.0, PAPER, INK);
        let r = rect(b.x + 16.0, b.y + 252.0 * sy, b.w - 32.0, 44.0 * sy);
        l.round(r, 12.0, 1.0, PAPER, IDLE);
        sample(l, self.shelf.kit.nib, 2.6, rect(r.x + 20.0, r.y, (r.w - 40.0).max(4.0), r.h), now);
        self.hit(box_, Hit::Shade);
        self.hit(bar.grow(6.0), Hit::Hue);
    }

    /// The spark in a note's bar.
    fn draw_helper(&mut self, y: f32) {
        let Screen::Note(i) = self.screen else { return };
        let n = &self.notes[i];
        // A scripted question has its own marks. Any other question says
        // what its box's mark says, from the checker's verdicts on its
        // handwriting, so the list never disagrees with the box.
        let qs: Vec<(usize, usize, State, &str)> = n
            .alive()
            .filter(|&q| !n.questions[q].auto)
            .map(|q| {
                let (s, what) = if n.questions[q].script.is_some() {
                    let s = n.state(q);
                    let what = match s {
                        State::Right => "solved",
                        State::Wrong => "has a mistake",
                        State::DomainOnly => "true where both sides are defined",
                        State::Reading => "started",
                        State::Unread if n.answered(q) => "answered",
                        State::Unread => "not started",
                    };
                    (s, what)
                } else {
                    match check_state(n, q, n.row(q).as_deref(), self.reader_seen) {
                        CheckState::Proven => (State::Right, "work proven"),
                        CheckState::Wrong => (State::Wrong, "a line is wrong"),
                        CheckState::DomainOnly => (State::DomainOnly, "true where both sides are defined"),
                        CheckState::Context => (State::Reading, "only the starting line"),
                        CheckState::Uncertain => (State::Unread, "some lines stay grey"),
                        CheckState::Pending => (State::Unread, "not checked yet"),
                        CheckState::Unavailable => (State::Unread, "answered"),
                        CheckState::NotStarted => (State::Unread, "not started"),
                    }
                };
                (q, n.number(q), s, what)
            })
            .collect();
        let mut v = vec![Row { on: self.tool == Tool::Question, ..row(FRAME, "Box a question", Hit::Tool(Tool::Question)) }];
        if n.pages.iter().any(|p| p.back.is_some()) {
            v.push(row(SPARK, "Find questions on the pages", Hit::FindQuestions));
        }
        for &(q, k, s, what) in qs.iter().take(6) {
            v.push(Row { color: Some(self.mark(s)), ..row(if s == State::Right { CHECK } else if s == State::DomainOnly { DIAMOND } else { SEARCH }, &format!("Question {k}: {what}"), Hit::Question(q)) });
        }
        v.push(Row { on: self.shelf.prefs.sums, ..row(PLUS, "Work out typed sums", Hit::Set(Set::Sums)) });
        if n.demo && n.questions.len() == 3 {
            v.push(row(PLAY, "Play demo", Hit::Replay));
        }
        v.push(row(SPARK, "SmartNotes AI", Hit::Settings(Topic::Ai)));
        let x = self.w;
        self.rows(v, x, y);
    }

    fn draw_info(&mut self, i: usize) {
        let n = &self.notes[i];
        let folder = self.shelf.folders.iter().find(|f| Some(f.id) == n.folder).map_or("None".into(), |f| f.name.clone());
        let mut v = vec![
            ("Made", store::when(n.made)),
            ("Edited", store::when(n.edited)),
            ("Folder", folder),
            ("Pages", n.pages.len().to_string()),
            ("Pen strokes", n.live_items().filter(|i| !i.points().is_empty()).count().to_string()),
        ];
        if !n.clips.is_empty() {
            v.push(("Recordings", n.clips.len().to_string()));
        }
        if !n.tags.is_empty() {
            v.push(("Tags", n.tags.join(", ")));
        }
        let name = n.name.clone();
        let (w, h) = (360f32.min((self.w - 24.0).max(160.0)), v.len() as f32 * 36.0 + 84.0);
        let b = self.popup((self.w - w) / 2.0, (self.h - h) / 2.0, w, h);
        let l = &mut self.scene.ui;
        let t = &mut self.scene.text;
        let name = t.fit(Face::SemiBold, 20.0, &name, (b.w - 48.0).max(24.0));
        l.text(t, Face::SemiBold, 20.0, b.x + 24.0, b.y + 44.0, TEXT, &name);
        for (k, (name, what)) in v.into_iter().enumerate() {
            let y = b.y + 84.0 + k as f32 * 36.0;
            if y > b.bottom() - 8.0 {
                break;
            }
            l.text(t, Face::Regular, 16.0, b.x + 24.0, y, SOFT, name);
            let what = t.fit(Face::Regular, 16.0, &what, (b.w - 170.0).max(32.0));
            let end = t.width(Face::Regular, 16.0, &what);
            l.text(t, Face::Regular, 16.0, b.right() - 24.0 - end, y, TEXT, &what);
        }
    }
}
