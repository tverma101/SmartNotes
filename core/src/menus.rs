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
        let y = y.clamp(8.0, (self.h - h - 16.0).max(8.0)).round() + from * (1.0 - self.pop.now(self.now));
        let r = rect(x.clamp(8.0, (self.w - w - 12.0).max(8.0)).round(), y, w, h);
        let l = &mut self.scene.ui;
        l.raised(r, 16.0, CARD);
        self.hit(r.grow(8.0), Hit::Chrome);
        r
    }

    /// The box of a menu that opens from the `i`th tool.
    fn popup_at(&mut self, i: usize, h: f32) -> Rect {
        let (c, b) = (self.spot(i), self.dock_box());
        let x = c.x + c.w / 2.0 - WIDE / 2.0;
        match self.floor() < self.h {
            true => self.popup_from(x, b.y - 18.0 - h, WIDE, h, 12.0),
            false => self.popup(x, b.bottom() + 10.0, WIDE, h),
        }
    }

    fn rows(&mut self, rows: Vec<Row>, x: f32, y: f32) {
        self.rows_and(rows, x, y, 0.0);
    }

    /// A menu of rows with `more` room under them.
    fn rows_and(&mut self, rows: Vec<Row>, x: f32, y: f32, more: f32) -> Rect {
        let h = ((self.h - 40.0 - more) / rows.len() as f32).min(50.0);
        let wide = rows.iter().map(|r| self.scene.text.width(Face::Regular, 17.0, &r.label)).fold(120.0, f32::max);
        let b = self.popup(x, y, wide + 116.0, rows.len() as f32 * h + 16.0 + more);
        for (i, r) in rows.into_iter().enumerate() {
            let c = rect(b.x + 6.0, b.y + 8.0 + i as f32 * h, b.w - 12.0, h);
            let l = &mut self.scene.ui;
            if r.on {
                l.round(rect(c.x + 2.0, c.y + 2.0, c.w - 4.0, h - 4.0), 10.0, 0.0, PICK, PICK);
            }
            icon(l, r.icon, c.x + 28.0, c.y + h / 2.0, 0.9, r.color.unwrap_or(on_pick(r.on)));
            l.text(&mut self.scene.text, Face::Regular, 17.0, c.x + 56.0, c.y + h / 2.0 + 6.0, on_pick(r.on), &r.label);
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
            l.text_mid(&mut self.scene.text, face, 15.0, c.x + w / 2.0, c.y + r.h / 2.0 + 5.0, ink, name);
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
            if i == on {
                // Some of these colours would vanish on black.
                l.round(rect(cx - 22.0, cy - 22.0, 44.0, 44.0), 12.0, EDGE, BASE, TEXT);
            }
            l.round(rect(cx - s, cy - s, 2.0 * s, 2.0 * s), *s, 1.0, color, rim);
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
        let rim = self.rim(c);
        let l = &mut self.scene.ui;
        if on {
            l.round(round(17.5), 17.5, 2.0, CARD, TEXT);
        }
        let k = if on { 12.5 } else { 14.0 };
        l.round(round(k), k, 1.0, c, rim);
    }

    /// Every colour at once.
    pub(crate) fn wheel(&mut self, r: Rect) {
        let q = rect(r.x + r.w / 2.0 - 14.0, r.y + r.h / 2.0 - 14.0, 28.0, 28.0);
        let l = &mut self.scene.ui;
        for (k, c) in [PINK, AMBER, COBALT, MINT].into_iter().enumerate() {
            l.fill(rect(q.x + (k % 2) as f32 * 14.0, q.y + (k / 2) as f32 * 14.0, 14.0, 14.0), c);
        }
        l.crop(q, 14.0, CARD, TEXT, false);
    }

    /// The pen colours, then ones of your own.
    fn palette(&mut self, x: f32, y: f32, on: Rgba) {
        let at = |i: usize| rect(x + (i % 6) as f32 * 46.0, y + (i / 6) as f32 * 46.0, 46.0, 46.0);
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
        icon(l, DROPPER, b.x + 23.0, b.y + 23.0, 0.95, TEXT);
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
                for (i, c) in MARKERS.into_iter().enumerate() {
                    let r = rect(b.x + 16.0 + i as f32 * 46.0, b.y + 12.0, 46.0, 46.0);
                    self.swatch(r, c, kit.marker == c);
                    self.hit(r, Hit::Marker(i as u8));
                }
                self.divider(b, b.y + 68.0);
                self.dots(rect(b.x + 16.0, b.y + 70.0, b.w - 32.0, 68.0), &[6.0, 10.0, 15.0], kit.marker_size as usize, kit.marker, Hit::MarkerSize);
                self.divider(b, b.y + 140.0);
                self.choices(rect(b.x + 16.0, b.y + 150.0, b.w - 32.0, 38.0), &[("Freehand", Hit::Straight(false), !kit.straight), ("Straight", Hit::Straight(true), kit.straight)]);
            }
            Menu::Eraser => {
                let b = self.popup_at(2, 246.0);
                self.choices(rect(b.x + 16.0, b.y + 16.0, b.w - 32.0, 44.0), &[("Whole stroke", Hit::Rub(false), !kit.rub), ("Part of it", Hit::Rub(true), kit.rub)]);
                self.dots(rect(b.x + 16.0, b.y + 68.0, b.w - 32.0, 72.0), &[5.0, 10.0, 17.0], kit.rub_size as usize, IDLE, Hit::RubSize);
                self.divider(b, b.y + 144.0);
                for (i, (glyph, name, on, hit)) in [(HIGHLIGHT, "Highlighter only", kit.rub_marker, Hit::RubMarker), (TRASH, "Clear this page", false, Hit::ClearPage)].into_iter().enumerate() {
                    let r = rect(b.x + 6.0, b.y + 145.0 + i as f32 * 50.0, b.w - 12.0, 50.0);
                    let l = &mut self.scene.ui;
                    if on {
                        l.round(r.grow(-2.0), 10.0, 0.0, PICK, PICK);
                        icon(l, CHECK, r.right() - 24.0, r.y + 25.0, 0.75, CARD);
                    }
                    icon(l, glyph, r.x + 26.0, r.y + 25.0, 0.9, on_pick(on));
                    l.text(&mut self.scene.text, Face::Regular, 17.0, r.x + 52.0, r.y + 31.0, on_pick(on), name);
                    self.hit(r, hit);
                }
            }
            Menu::Lasso => {
                let b = self.popup_at(3, 76.0);
                self.choices(rect(b.x + 16.0, b.y + 16.0, b.w - 32.0, 44.0), &[("Freehand", Hit::LassoBox(false), !kit.lasso_box), ("Box", Hit::LassoBox(true), kit.lasso_box)]);
            }
            Menu::Shape => {
                let b = self.popup_at(4, 182.0);
                let all = [(Shape::Any, SCRIBBLE, "Any"), (Shape::Line, LINE_, "Line"), (Shape::Arrow, ARROW, "Arrow"), (Shape::Box, BOX, "Box"), (Shape::Ellipse, ROUND, "Circle"), (Shape::Triangle, TRIANGLE, "Triangle")];
                let w = (b.w - 16.0) / 3.0;
                for (i, (s, glyph, name)) in all.into_iter().enumerate() {
                    let c = rect(b.x + 8.0 + (i % 3) as f32 * w, b.y + 2.0 + (i / 3) as f32 * 89.0, w, 89.0);
                    let l = &mut self.scene.ui;
                    let on = kit.shape == s;
                    if on {
                        l.chosen(c.grow(-5.0), 12.0);
                    }
                    icon(l, glyph, c.x + w / 2.0, c.y + 35.0, 1.3, on_pick(on));
                    l.text_mid(&mut self.scene.text, Face::Regular, 15.0, c.x + w / 2.0, c.y + 73.0, on_pick(on), name);
                    self.hit(c, Hit::Shape(s));
                }
            }
            Menu::Words => self.draw_styles(),
            Menu::Recolor => {
                let b = self.popup(mx - WIDE / 2.0, my + 20.0, WIDE, COLORS + 24.0);
                self.palette(b.x + 16.0, b.y + 12.0, [0; 4]);
            }
            Menu::Colors => self.draw_mixer(mx - WIDE / 2.0, under.max((my - 330.0).min(self.floor() - 328.0))),
            Menu::Style => {
                let Screen::Note(i) = self.screen else { return };
                let w = 460f32.min(self.w - 24.0);
                let rows = if w < 452.0 { 3.0 } else { 2.0 };
                let b = self.popup(self.w, under, w, rows * 112.0 + 92.0);
                let (template, tint) = (self.notes[i].template, self.notes[i].tint);
                self.papers(b.x + 16.0, b.y + 10.0, b.w - 32.0, template, tint, Hit::Template, Hit::Tint);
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
                v.push(Row { on: self.reading, ..row(BOOK, "Read only", Hit::ReadMode) });
                v.push(Row { on: kit.finger, ..row(HAND, "Draw with finger", Hit::Finger) });
                v.push(Row { on: self.shelf.prefs.still, ..row(SEARCH, "Lock zoom", Hit::Set(Set::Still)) });
                v.push(row(INFO, "Details", Hit::Menu(Menu::Info(i))));
                if !n.clips.is_empty() {
                    v.insert(0, row(MIC, &format!("Recordings ({})", n.clips.len()), Hit::Menu(Menu::Clips)));
                }
                v.push(row(TRASH, "Move to Trash", Hit::Trash(i)));
                self.rows(v, self.w, under);
            }
            Menu::Question(q) => self.draw_question_menu(q),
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
                let b = self.popup(self.w, under, 300.0, clips.len() as f32 * 52.0 + 16.0);
                for (k, c) in clips.iter().enumerate() {
                    let r = rect(b.x + 6.0, b.y + 8.0 + k as f32 * 52.0, b.w - 12.0, 52.0);
                    let on = self.playing.is_some_and(|p| p.0 == k);
                    let l = &mut self.scene.ui;
                    if on {
                        l.chosen(r.grow(-2.0), 12.0);
                    }
                    icon(l, if on { STOP } else { PLAY }, r.x + 28.0, r.y + 26.0, 0.85, on_pick(on));
                    let t = &mut self.scene.text;
                    l.text(t, Face::Regular, 18.0, r.x + 54.0, r.y + 32.0, on_pick(on), &format!("Recording {}", k + 1));
                    l.text(t, Face::Regular, 16.0, r.x + 172.0, r.y + 32.0, if on { CARD } else { SOFT }, &store::length(c.seconds));
                    icon(l, TRASH, r.right() - 28.0, r.y + 26.0, 0.85, on_pick(on));
                    self.hit(r, Hit::Clip(k));
                    self.hit(rect(r.right() - 56.0, r.y, 56.0, 52.0), Hit::DropClip(k));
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
                let here = match (self.screen, self.picked.as_deref()) {
                    (Screen::Note(i), _) | (_, Some(&[i])) => Some(self.notes[i].folder),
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
        let b = self.popup_at(place_of(self.tool), 250.0 + COLORS);
        let nibs = [(Nib::Ball, "Ball"), (Nib::Fountain, "Fountain"), (Nib::Brush, "Brush"), (Nib::Pencil, "Pencil")];
        let w = (b.w - 16.0) / 4.0;
        for (i, (nib, name)) in nibs.into_iter().enumerate() {
            let c = rect(b.x + 8.0 + i as f32 * w, b.y + 4.0, w, 92.0);
            let l = &mut self.scene.ui;
            let on = kit.nib == nib;
            if on {
                l.chosen(rect(c.x + 4.0, c.y + 4.0, w - 8.0, 82.0), 12.0);
            }
            sample(l, nib, 1.9, rect(c.x + 14.0, c.y + 10.0, w - 28.0, 50.0), on_pick(on));
            l.text_mid(&mut self.scene.text, Face::Regular, 14.0, c.x + w / 2.0, c.y + 76.0, on_pick(on), name);
            self.hit(c, Hit::Nib(nib));
        }
        self.divider(b, b.y + 94.0);
        self.dots(rect(b.x + 16.0, b.y + 100.0, b.w - 32.0, 64.0), &SIZES.map(|s| s * 2.4 + 0.6), kit.sizes[kit.nib as usize % 4] as usize, kit.color, Hit::Size);
        self.divider(b, b.y + 168.0);
        self.palette(b.x + 16.0, b.y + 178.0, kit.color);
        let y = b.y + 186.0 + COLORS;
        self.divider(b, y);
        let (pens, now) = (self.shelf.prefs.pens.clone(), self.pen_now());
        let w = (b.w - 32.0) / (MOST_PENS + 1) as f32;
        let at = |i: usize| rect(b.x + 16.0 + i as f32 * w, y + 8.0, w, 48.0);
        for (i, p) in pens.iter().enumerate() {
            let c = at(i).grow(-2.0);
            let l = &mut self.scene.ui;
            // On white, like the page they'll write on.
            l.round(c, 10.0, if *p == now { 2.5 } else { 1.0 }, PAPER, if *p == now { TEXT } else { IDLE });
            sample(l, p.nib, SIZES[p.size as usize % 5], rect(c.x + 9.0, c.y, c.w - 18.0, c.h), p.color);
            self.hit(at(i), Hit::UsePen(i as u8));
        }
        let kept = pens.contains(&now);
        if kept || pens.len() < MOST_PENS {
            let c = at(MOST_PENS);
            icon(&mut self.scene.ui, if kept { TRASH } else { PLUS }, c.x + c.w / 2.0, c.y + c.h / 2.0, 0.8, TEXT);
            self.hit(c, Hit::SavePen);
        }
        if pens.is_empty() {
            self.scene.ui.text(&mut self.scene.text, Face::Regular, 16.0, b.x + 24.0, y + 38.0, SOFT, "Keep this pen for later");
            self.hit(rect(b.x + 8.0, y + 4.0, b.w - 16.0, 56.0), Hit::SavePen);
        }
    }

    /// How typed words look.
    fn draw_styles(&mut self) {
        let kit = self.shelf.kit;
        let k = kit.look;
        let b = self.popup_at(place_of(Tool::Words), 222.0 + COLORS);
        let w = (b.w - 32.0) / 4.0;
        for (i, s) in [18.0, 22.0, 28.0, 36.0].into_iter().enumerate() {
            let c = rect(b.x + 16.0 + i as f32 * w, b.y + 10.0, w, 56.0);
            let ink = self.toggle(c, kit.words as usize == i, Hit::Words(i as u8));
            self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, s, c.x + w / 2.0, c.y + 28.0 + s * 0.35, ink, "A");
        }
        let w = (b.w - 32.0) / 7.0;
        let at = |i: usize| rect(b.x + 16.0 + i as f32 * w, b.y + 70.0, w, 48.0);
        let faces = [
            ("B", k.bold, Hit::Bold),
            ("U", k.under, Hit::Style(Look { under: !k.under, ..k })),
            ("S", k.strike, Hit::Style(Look { strike: !k.strike, ..k })),
            ("A", k.fill, Hit::Style(Look { fill: !k.fill, ..k })),
        ];
        for (i, (s, on, hit)) in faces.into_iter().enumerate() {
            let c = at(i);
            let ink = self.toggle(c, on, hit);
            let (cx, cy) = (c.x + w / 2.0, c.y + 24.0);
            let l = &mut self.scene.ui;
            let ink = if s == "A" { INK } else { ink };
            if s == "A" {
                l.round(rect(cx - 11.0, cy - 12.0, 22.0, 24.0), 4.0, 0.0, MARKERS[0], MARKERS[0]);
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
            icon(&mut self.scene.ui, glyph, c.x + w / 2.0, c.y + 24.0, 0.85, ink);
        }
        let list = |l: List, name: &'static str| (name, Hit::Style(Look { list: l, ..k }), k.list == l);
        self.choices(rect(b.x + 16.0, b.y + 126.0, b.w - 32.0, 40.0), &[list(List::None, "Plain"), list(List::Dots, "Dots"), list(List::Numbers, "1 2 3"), list(List::Checks, "To-do")]);
        self.divider(b, b.y + 178.0);
        self.palette(b.x + 16.0, b.y + 186.0, kit.color);
        self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, 15.0, b.x + b.w / 2.0, b.bottom() - 18.0, SOFT, "Tap the page to type");
    }

    /// Any colour at all.
    fn draw_mixer(&mut self, x: f32, y: f32) {
        let b = self.popup(x, y, WIDE, 310.0);
        let hsv = self.hsv;
        let box_ = rect(b.x + 16.0, b.y + 16.0, b.w - 32.0, 180.0);
        let bar = rect(b.x + 16.0, b.y + 208.0, b.w - 32.0, 32.0);
        let l = &mut self.scene.ui;
        const NX: usize = 46;
        const NY: usize = 30;
        let cell = |r: Rect, i: usize, j: usize, nx: usize, ny: usize| rect(r.x + r.w * i as f32 / nx as f32, r.y + r.h * j as f32 / ny as f32, r.w / nx as f32, r.h / ny as f32);
        for j in 0..NY {
            for i in 0..NX {
                let c = from_hsv([hsv[0], (i as f32 + 0.5) / NX as f32, 1.0 - (j as f32 + 0.5) / NY as f32]);
                l.fill(cell(box_, i, j, NX, NY), c);
            }
        }
        l.crop(box_, 12.0, CARD, TEXT, false);
        for i in 0..92 {
            l.fill(cell(bar, i, 0, 92, 1), from_hsv([i as f32 / 92.0, 1.0, 1.0]));
        }
        l.crop(bar, 12.0, CARD, TEXT, false);
        let now = from_hsv(hsv);
        let (kx, ky) = (box_.x + box_.w * hsv[1], box_.y + box_.h * (1.0 - hsv[2]));
        l.round(rect(kx - 12.0, ky - 12.0, 24.0, 24.0), 12.0, 4.0, now, INK);
        l.round(rect(kx - 10.5, ky - 10.5, 21.0, 21.0), 10.5, 2.5, now, PAPER);
        let hx = (bar.x + bar.w * hsv[0]).clamp(bar.x + 8.0, bar.right() - 8.0);
        l.round(rect(hx - 7.0, bar.y - 4.0, 14.0, bar.h + 8.0), 7.0, 2.0, PAPER, INK);
        let r = rect(b.x + 16.0, b.y + 252.0, b.w - 32.0, 44.0);
        l.round(r, 12.0, 1.0, PAPER, IDLE);
        sample(l, self.shelf.kit.nib, 2.6, rect(r.x + 20.0, r.y, r.w - 40.0, r.h), now);
        self.hit(box_, Hit::Shade);
        self.hit(bar.grow(6.0), Hit::Hue);
    }

    /// The spark in a note's bar.
    fn draw_helper(&mut self, y: f32) {
        let Screen::Note(i) = self.screen else { return };
        let n = &self.notes[i];
        let qs: Vec<(usize, usize, State)> = n.alive().map(|q| (q, n.number(q), n.state(q))).collect();
        let mut v = vec![Row { on: self.tool == Tool::Question, ..row(FRAME, "Box a question", Hit::Tool(Tool::Question)) }];
        if n.pages.iter().any(|p| p.back.is_some()) {
            v.push(row(SPARK, "Find questions on the pages", Hit::FindQuestions));
        }
        for &(q, k, s) in qs.iter().take(6) {
            let what = match s {
                State::Right => "solved",
                State::Wrong => "has a mistake",
                State::DomainOnly => "true where both sides are defined",
                State::Reading => "started",
                State::Unread if n.answered(q) => "answered",
                State::Unread => "not started",
            };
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

    /// What can be done with one question, and how it stands.
    fn draw_question_menu(&mut self, q: usize) {
        let Some(n) = self.note() else { return };
        let Some(question) = n.questions.get(q).filter(|x| x.alive) else { return };
        let check = check_state(n, q, None, self.reader_seen);
        let mut v = Vec::new();
        if question.script.is_none() {
            v.push(Row { on: n.completed(q), ..row(CHECK, "Done", Hit::QuestionDone(q)) });
            v.push(row(MOVE, "Add room", Hit::QuestionRoom(q)));
            v.push(Row { on: n.formatted(q), ..row(WORDS, "Format", Hit::Format(q)) });
            if self.can.export {
                v.push(row(EXPORT, "Clean copy", Hit::CleanCopy(q)));
            }
        }
        v.push(row(INFO, "Answer and hint", Hit::QuestionPanel(q)));
        if self.focus == Some(q) {
            v.push(row(PAGES, "Whole page", Hit::Focus(None)));
        }
        let [x, y] = self.menu_at;
        let b = self.rows_and(v, x - 130.0, (y + 24.0).max(self.head() + 8.0), 46.0);
        let (c, cy) = (self.check_mark(check), b.bottom() - 28.0);
        self.divider(b, b.bottom() - 50.0);
        crate::question_panel::status_icon(&mut self.scene.ui, check, b.x + 34.0, cy, c);
        self.scene.ui.text(&mut self.scene.text, Face::Regular, 15.0, b.x + 62.0, cy + 5.0, SOFT, check.words());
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
        let (w, h) = (360f32.min(self.w - 24.0), v.len() as f32 * 36.0 + 84.0);
        let b = self.popup((self.w - w) / 2.0, (self.h - h) / 2.0, w, h);
        let l = &mut self.scene.ui;
        let t = &mut self.scene.text;
        let name = t.fit(Face::SemiBold, 20.0, &name, w - 48.0);
        l.text(t, Face::SemiBold, 20.0, b.x + 24.0, b.y + 44.0, TEXT, &name);
        for (k, (name, what)) in v.into_iter().enumerate() {
            let y = b.y + 84.0 + k as f32 * 36.0;
            l.text(t, Face::Regular, 16.0, b.x + 24.0, y, SOFT, name);
            let what = t.fit(Face::Regular, 16.0, &what, w - 170.0);
            let end = t.width(Face::Regular, 16.0, &what);
            l.text(t, Face::Regular, 16.0, b.right() - 24.0 - end, y, TEXT, &what);
        }
    }
}
