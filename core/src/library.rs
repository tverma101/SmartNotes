//! The library: a drawer of folders on the left, notes on the right.
use crate::app::*;
use crate::chrome::on_pick;
use crate::draw::{rect, Camera, Face, Rect, Scene, EDGE};
use crate::icons::*;
use crate::settings::Topic;
use crate::store::{self, View};
use crate::theme::*;

/// The drawer, open and closed.
const OPEN: f32 = 272.0;
const SHUT: f32 = 72.0;
/// Where the notes start, under the big title.
const TOP: f32 = 168.0;

impl App {
    fn shut(&self) -> f32 {
        if self.w < 600.0 { 0.0 } else { SHUT }
    }

    /// Clears everything away for a screen that isn't a page.
    pub(crate) fn bare(&mut self) {
        let d = self.scene.density;
        let s = &mut self.scene;
        for l in [&mut s.live, &mut s.live_marker, &mut s.over, &mut s.ink, &mut s.marker] {
            l.clear(d, false);
        }
        s.under.clear(d, true);
        s.mid.clear(d, true);
        s.ink_rev += 1;
        s.night = false;
        s.camera = Camera { x: 0.0, y: 0.0, zoom: 1.0 };
        s.under.fill(rect(0.0, 0.0, self.w, self.h), BASE);
    }

    pub(crate) fn draw_library(&mut self) {
        self.bare();
        let over = self.drawer_over();
        let wide = self.shut() + (OPEN - self.shut()) * self.drawn.now(self.now);
        let left = if over { self.shut() } else { wide };
        let area = rect(left, TOP, self.w - left, self.h - TOP);
        let (mut shown, counts, tag_live) = self.shown_and_counts(wide > 1.0);
        // A tag section lives by its name: when no live note wears it, the
        // view goes back to All notes instead of showing nothing.
        if self.section == Section::Tag && !tag_live {
            (self.section, self.tag) = (Section::All, None);
            shown = self.shown();
        }
        if shown.is_empty() {
            self.draw_empty(area);
        } else {
            match self.shelf.view {
                View::Grid => self.draw_grid(&shown, area),
                View::List => self.draw_list(&shown, area),
                View::Blocks => self.draw_blocks(&shown, area),
            }
        }
        self.draw_top(left, shown.len());
        if self.picked.active {
            self.draw_actions(left);
        } else if self.section != Section::Trash {
            let b = rect(self.w - 100.0, self.h - 100.0, 64.0, 64.0);
            let l = &mut self.scene.ui;
            l.raised(b, 18.0, PICK);
            icon(l, PLUS, b.x + 32.0, b.y + 32.0, 1.2, CARD);
            self.hit(b, Hit::New);
        }
        if over {
            let k = self.drawn.now(self.now);
            if k > 0.0 {
                let all = rect(0.0, 0.0, self.w, self.h);
                self.scene.ui.fill(all, alpha(INK, 0.35 * k));
                self.hit(all, Hit::Drawer);
            }
        }
        if wide > 1.0 {
            self.draw_side(wide, &counts);
        }
    }

    /// Whether there's room for the view switch in the bar.
    pub(crate) fn switches(&self) -> bool {
        self.w >= 700.0 && self.section != Section::Trash
    }

    fn draw_empty(&mut self, area: Rect) {
        self.tall = 0.0;
        let (head, sub) = match self.section {
            _ if !self.search.trim().is_empty() => ("Nothing found", "Search looks at names and typed text."),
            Section::Trash => ("Trash is empty", ""),
            Section::Starred => ("No favorites yet", "Hold a note to add it."),
            _ => ("No notes", "Tap + to start one."),
        };
        let (cx, cy) = (area.x + area.w / 2.0, area.y + area.h * 0.36);
        let l = &mut self.scene.mid;
        l.text_mid(&mut self.scene.text, Face::Regular, 21.0, cx, cy, SOFT, head);
        l.text_mid(&mut self.scene.text, Face::Regular, 16.0, cx, cy + 30.0, IDLE, sub);
    }

    fn draw_side(&mut self, w: f32, counts: &DrawerCounts) {
        const H: f32 = 52.0;
        let h = self.h;
        self.side_w = w;
        let low = h - 3.0 * H - 24.0;
        self.hit(rect(0.0, 0.0, w, h), Hit::Chrome);
        self.hit(rect(0.0, 0.0, w, HEAD), Hit::Chrome);
        self.hit(rect(0.0, low, w, h - low), Hit::Chrome);
        self.hit(rect(12.0, 8.0, 48.0, 48.0), Hit::Drawer);
        let mut rows = vec![
            (NOTE, TEXT, "All notes".to_string(), counts.all, Hit::Section(Section::All), 0),
            (STAR, TEXT, "Favorites".to_string(), counts.starred, Hit::Section(Section::Starred), 0),
            (TRASH, TEXT, "Trash".to_string(), counts.trashed, Hit::Section(Section::Trash), 0),
        ];
        let mut breaks = vec![rows.len()];
        for (deep, i) in self.tree() {
            let f = &self.shelf.folders[i];
            let count = counts.folders.get(&f.id).copied().unwrap_or(0);
            rows.push((FOLDER, mix(f.color, INK, 0.12), f.name.clone(), count, Hit::Section(Section::Folder(f.id)), deep.min(4)));
        }
        rows.push((PLUS, SOFT, "New folder".into(), 0, Hit::NewFolder, 0));
        if !counts.tags.is_empty() {
            breaks.push(rows.len());
        }
        let tag_start = rows.len();
        let selected = self
            .tag
            .as_deref()
            .and_then(|t| counts.tags.iter().position(|c| self.notes[c.note].tags[c.tag] == t));
        let over = self.drawer_over() && w > SHUT;
        let names = w > OPEN * 0.8;
        let l = &mut self.scene.ui;
        if over {
            l.shadow(rect(0.0, 0.0, w, h), 0.0, 24.0, alpha(INK, 0.2));
        }
        l.fill(rect(0.0, 0.0, w, h), BASE);
        let top = HEAD + 8.0;
        let long = (rows.len() + counts.tags.len()) as f32 * H + breaks.len() as f32 * 17.0;
        self.side_tall = long - (low - top);
        self.side_y = self.side_y.clamp(0.0, self.side_tall.max(0.0));
        let mut y = top - self.side_y;
        for (i, (glyph, color, name, n, hit, deep)) in rows.into_iter().enumerate() {
            if breaks.contains(&i) {
                self.scene.ui.fill(rect(24.0, y + 8.0, w - 48.0, 1.0), LINE);
                y += 17.0;
            }
            if y < low && y + H > HEAD {
                let set_in = if names { deep as f32 * 18.0 } else { 0.0 };
                let on = matches!(hit, Hit::Section(s) if s == self.section);
                let count = matches!(hit, Hit::Section(_)).then_some(n);
                Self::side_row(&mut self.scene, &mut self.hits, y, w, names, set_in, (glyph, color, &name), count, on, hit);
            }
            y += H;
        }
        for (i, tag) in counts.tags.iter().enumerate() {
            if i == 0 && breaks.contains(&tag_start) {
                self.scene.ui.fill(rect(24.0, y + 8.0, w - 48.0, 1.0), LINE);
                y += 17.0;
            }
            if y < low && y + H > HEAD {
                let on = self.section == Section::Tag && selected == Some(i);
                let name = &self.notes[tag.note].tags[tag.tag];
                Self::side_row(&mut self.scene, &mut self.hits, y, w, names, 0.0, (TAG, TEXT, name), Some(tag.count), on, Hit::Tag(i));
            }
            y += H;
        }
        // The ends, over anything that scrolled under them.
        let l = &mut self.scene.ui;
        l.fill(rect(0.0, 0.0, w, HEAD), BASE);
        l.fill(rect(0.0, low, w, h - low), BASE);
        l.fill(rect(24.0, low + 4.0, w - 48.0, 1.0), LINE);
        l.fill(rect(w - EDGE, 0.0, EDGE, h), TEXT);
        icon(l, LIST, 36.0, HEAD / 2.0, 1.0, TEXT);
        Self::side_row(&mut self.scene, &mut self.hits, low + 12.0, w, names, 0.0, (ALL, TEXT, "Progress"), None, false, Hit::Progress);
        Self::side_row(&mut self.scene, &mut self.hits, low + 12.0 + H, w, names, 0.0, (SPARK, TEXT, "SmartNotes AI"), None, false, Hit::Settings(Topic::Ai));
        Self::side_row(&mut self.scene, &mut self.hits, low + 12.0 + 2.0 * H, w, names, 0.0, (GEAR, TEXT, "Settings"), None, false, Hit::Settings(Topic::Look));
    }

    #[allow(clippy::too_many_arguments)]
    fn side_row(scene: &mut Scene, hits: &mut Vec<(Area, Hit)>, y: f32, w: f32, names: bool, set_in: f32, (glyph, color, name): (Icon, Rgba, &str), n: Option<usize>, on: bool, hit: Hit) {
        const H: f32 = 52.0;
        let c = rect(10.0, y + 2.0, w - 20.0, H - 4.0);
        let l = &mut scene.ui;
        if on {
            l.chosen(c, 14.0);
        }
        let color = if color == TEXT { on_pick(on) } else { color };
        icon(l, glyph, 36.0 + set_in, y + H / 2.0, 0.95, color);
        if names {
            let t = &mut scene.text;
            let face = if on { Face::SemiBold } else { Face::Regular };
            let x = 68.0 + set_in;
            let name = t.fit(face, 17.0, name, w - 62.0 - x);
            l.text(t, face, 17.0, x, y + 32.0, if hit == Hit::NewFolder { SOFT } else { on_pick(on) }, &name);
            if let Some(n) = n {
                let n = n.to_string();
                let nw = t.width(Face::Regular, 15.0, &n);
                l.text(t, face, 15.0, w - 30.0 - nw, y + 31.0, if on { CARD } else { SOFT }, &n);
            }
        }
        hits.push((Area::Box(c), hit));
    }

    /// The bar at the top, and the big title that scrolls away under it.
    fn draw_top(&mut self, left: f32, count: usize) {
        let w = self.w;
        let typing = matches!(&self.typing, Some(t) if t.field == Field::Search);
        let searching = typing || !self.search.is_empty();
        let (title, sub) = match (self.picked.active, self.section) {
            (true, _) => (format!("{} selected", self.picked.notes.len()), None),
            _ if searching => ("Search".into(), Some(count)),
            (_, Section::All) => ("All notes".into(), Some(count)),
            (_, Section::Starred) => ("Favorites".into(), Some(count)),
            (_, Section::Trash) => ("Trash".into(), Some(count)),
            (_, Section::Tag) => (self.tag.as_ref().map_or(String::new(), |t| format!("#{t}")), Some(count)),
            (_, Section::Folder(f)) => (self.shelf.folders.iter().find(|o| o.id == f).map_or(String::new(), |f| f.name.clone()), Some(count)),
        };
        let switches = self.switches();
        let t = &mut self.scene.text;
        let cx = (left + w) / 2.0;
        let gone = (self.scroll_y / 60.0).clamp(0.0, 1.0);
        let l = &mut self.scene.mid;
        l.text_mid(t, Face::SemiBold, 38.0, cx, 112.0 - self.scroll_y, TEXT, &title);
        if let Some(n) = sub {
            let s = if n == 1 { "1 note".into() } else { format!("{n} notes") };
            l.text_mid(t, Face::Regular, 15.0, cx, 138.0 - self.scroll_y, SOFT, &s);
        }

        let l = &mut self.scene.ui;
        l.fill(rect(left, 0.0, w - left, HEAD), alpha(BASE, gone));
        let mut spots = Vec::new();
        let mut x = left + if left < SHUT { 60.0 } else { 12.0 };
        if left < SHUT {
            icon(l, LIST, 36.0, HEAD / 2.0, 1.0, TEXT);
            spots.push((rect(12.0, 8.0, 48.0, 48.0), Hit::Drawer));
        }
        if self.picked.active {
            icon(l, CLOSE, x + 24.0, HEAD / 2.0, 0.85, TEXT);
            spots.push((rect(x, 8.0, 48.0, 48.0), Hit::DoneSelecting));
            x += 56.0;
        } else if searching {
            let b = rect(x, 8.0, w - x - 16.0, 48.0);
            l.round(b, 14.0, EDGE, CARD, TEXT);
            icon(l, SEARCH, b.x + 26.0, b.y + 24.0, 0.85, SOFT);
            let (s, c) = if self.search.is_empty() { ("Search notes", IDLE) } else { (self.search.as_str(), TEXT) };
            let s = t.fit(Face::Regular, 18.0, s, b.w - 110.0);
            let end = l.text(t, Face::Regular, 18.0, b.x + 50.0, b.y + 30.0, c, &s);
            if typing {
                let at = if self.search.is_empty() { b.x + 48.0 } else { end + 1.0 };
                l.fill(rect(at, b.y + 13.0, 2.0, 22.0), COBALT);
            }
            icon(l, CLOSE, b.right() - 26.0, b.y + 24.0, 0.65, SOFT);
            spots.push((b, Hit::Search));
            spots.push((rect(b.right() - 48.0, b.y, 48.0, 48.0), Hit::Dismiss));
        } else {
            let mut at = w - 8.0;
            let mut buttons = vec![(MORE, Hit::Menu(Menu::Sort)), (SEARCH, Hit::Search)];
            if self.section == Section::Trash {
                buttons = vec![(MORE, Hit::Menu(Menu::Bin))];
            }
            for (glyph, hit) in buttons {
                at -= 52.0;
                icon(l, glyph, at + 24.0, HEAD / 2.0, 0.95, TEXT);
                spots.push((rect(at, 8.0, 48.0, 48.0), hit));
            }
            if switches {
                let all = [(GRID, View::Grid), (LIST, View::List), (CUBE, View::Blocks)];
                let b = rect(at - 156.0, 11.0, 144.0, 42.0);
                l.round(b, 14.0, EDGE, CARD, TEXT);
                for (i, (glyph, view)) in all.into_iter().enumerate() {
                    let c = rect(b.x + i as f32 * 48.0, b.y, 48.0, b.h);
                    if self.shelf.view == view {
                        l.chosen(c, 14.0);
                    }
                    icon(l, glyph, c.x + 24.0, c.y + 21.0, 0.8, on_pick(self.shelf.view == view));
                    spots.push((c, Hit::Look(view)));
                }
            }
        }
        if !searching {
            l.text(t, Face::SemiBold, 20.0, x + 12.0, HEAD / 2.0 + 7.0, alpha(TEXT, gone), &title);
        }
        self.hit(rect(left, 0.0, w - left, HEAD), Hit::Chrome);
        for (r, h) in spots {
            self.hit(r, h);
        }
    }

    /// What can be done with the picked notes.
    fn draw_actions(&mut self, left: f32) {
        let wide = 480f32.min(self.w - left - 16.0);
        let bar = rect(left + (self.w - left - wide) / 2.0, self.h - 92.0, wide, 72.0);
        self.scene.ui.raised(bar, 18.0, CARD);
        self.hit(bar, Hit::Chrome);
        let picking = !self.picked.notes.is_empty();
        let star = picking.then(|| if self.star_picked_on() { "Favorite" } else { "Unfavorite" });
        let delete = picking.then(|| if self.section == Section::Trash { "Delete forever" } else { "Delete" });
        let all = [(ALL, Some("Select all"), Hit::PickAll), (STAR, star, Hit::StarPicked), (FOLDER, Some("Move"), Hit::MovePicked), (TRASH, delete, Hit::TrashPicked)];
        let shown = if picking { all.len() } else { 1 };
        let each = wide / shown as f32;
        for (i, (glyph, name, hit)) in all.into_iter().take(shown).enumerate() {
            let c = rect(bar.x + i as f32 * each, bar.y, each, 72.0);
            let l = &mut self.scene.ui;
            icon(l, glyph, c.x + c.w / 2.0, c.y + 28.0, 0.95, TEXT);
            let name = self.scene.text.fit(Face::Regular, 14.0, name.unwrap_or_default(), c.w - 8.0);
            l.text_mid(&mut self.scene.text, Face::Regular, 14.0, c.x + c.w / 2.0, c.y + 59.0, TEXT, &name);
            self.hit(c.grow(-4.0), hit);
        }
    }

    /// The tick a note wears while several are being picked.
    fn draw_tick(&mut self, i: usize, x: f32, y: f32) {
        if !self.picked.active {
            return;
        }
        let on = self.picked.notes.contains(&i);
        let l = &mut self.scene.mid;
        l.round(rect(x, y, 28.0, 28.0), 8.0, EDGE, if on { PICK } else { CARD }, if on { CARD } else { SOFT });
        if on {
            icon(l, CHECK, x + 14.0, y + 14.0, 0.65, CARD);
        }
    }

    fn caption(&self, i: usize) -> String {
        let n = &self.notes[i];
        let mut s = store::when(n.edited);
        // How far along a worksheet is. The writer's own marks, never a
        // checker verdict or a guess from ink.
        if n.worksheet() && !n.locked {
            let total = n.alive().filter(|&q| !n.questions[q].auto).count();
            s = format!("{} of {} marked done  ·  {s}", n.completed_count(), total);
        } else if n.pages.len() > 1 {
            s += &format!("  ·  {} pages", n.pages.len());
        }
        for t in &n.tags {
            s += &format!("  #{t}");
        }
        s
    }

    fn draw_grid(&mut self, shown: &[usize], area: Rect) {
        const GAP: f32 = 28.0;
        let pad = 28.0;
        let cols = (((area.w - 2.0 * pad + GAP) / ([138.0, 176.0, 240.0][self.shelf.prefs.cards as usize % 3] + GAP)) as usize).max(2);
        let w = ((area.w - 2.0 * pad + GAP) / cols as f32 - GAP).floor();
        let thumb = (w * 1.2).floor();
        let h = thumb + 60.0;
        let rows = shown.len().div_ceil(cols);
        self.tall = area.y + rows as f32 * (h + GAP) + 100.0;
        for (k, &i) in shown.iter().enumerate() {
            let c = rect(area.x + pad + (k % cols) as f32 * (w + GAP), area.y + (k / cols) as f32 * (h + GAP) - self.scroll_y, w, h);
            if c.y > self.h || c.bottom() < 0.0 {
                continue;
            }
            let picked = self.picked.notes.contains(&i);
            let popped = picked || matches!(self.pressed, Some((_, Hit::Card(k), ..)) if k == i);
            let up = if popped { 3.0 } else { 0.0 };
            let r = rect(c.x - up, c.y - up, w, thumb);
            let l = &mut self.scene.under;
            l.round(rect(r.x + 18.0, r.y - 9.0, 34.0, 24.0), 6.0, EDGE, self.notes[i].color, TEXT);
            if popped {
                l.block(r, 10.0);
            }
            self.mini(i, 0, r, false);
            let caption = self.scene.text.fit(Face::Regular, 14.0, &self.caption(i), w - 4.0);
            let n = &self.notes[i];
            let l = &mut self.scene.mid;
            let t = &mut self.scene.text;
            l.crop(r, 10.0, BASE, TEXT, popped);
            let name = t.fit(Face::SemiBold, 16.0, &n.name, w - 30.0);
            let end = l.text(t, Face::SemiBold, 16.0, c.x + 2.0, c.y + thumb + 27.0, TEXT, &name);
            if n.starred {
                icon(l, STAR, end + 14.0, c.y + thumb + 20.0, 0.55, TEXT);
            }
            l.text(t, Face::Regular, 14.0, c.x + 2.0, c.y + thumb + 48.0, SOFT, &caption);
            self.draw_tick(i, r.x + 12.0, r.y + 12.0);
            self.hit(c, Hit::Card(i));
        }
    }

    fn draw_list(&mut self, shown: &[usize], area: Rect) {
        const H: f32 = 84.0;
        self.tall = area.y + shown.len() as f32 * H + 120.0;
        // One white sheet behind all of them.
        let sheet = rect(area.x + 20.0, area.y - self.scroll_y, area.w - 40.0, shown.len() as f32 * H + 16.0);
        self.scene.under.round(sheet, 14.0, EDGE, CARD, TEXT);
        for (k, &i) in shown.iter().enumerate() {
            let c = rect(sheet.x, sheet.y + 8.0 + k as f32 * H, sheet.w, H);
            if c.y > self.h || c.bottom() < 0.0 {
                continue;
            }
            let picked = self.picked.notes.contains(&i);
            if picked {
                self.scene.under.chosen(rect(c.x + 8.0, c.y + 2.0, c.w - 16.0, H - 4.0), 12.0);
            }
            let r = rect(c.x + 20.0, c.y + 11.0, 54.0, 62.0);
            self.mini(i, 0, r, false);
            let caption = self.caption(i);
            let n = &self.notes[i];
            let folder = self.shelf.folders.iter().find(|f| Some(f.id) == n.folder).map_or("", |f| &f.name);
            let l = &mut self.scene.mid;
            let t = &mut self.scene.text;
            l.crop(r, 6.0, if picked { PICK } else { CARD }, TEXT, false);
            if k > 0 && !picked {
                l.fill(rect(c.x + 94.0, c.y, c.w - 118.0, 1.0), LINE);
            }
            let name = t.fit(Face::SemiBold, 18.0, &n.name, c.w * 0.5);
            let end = l.text(t, Face::SemiBold, 18.0, c.x + 94.0, c.y + 38.0, on_pick(picked), &name);
            if n.starred {
                icon(l, STAR, end + 16.0, c.y + 32.0, 0.6, on_pick(picked));
            }
            l.text(t, Face::Regular, 15.0, c.x + 94.0, c.y + 62.0, if picked { CARD } else { SOFT }, &caption);
            if !self.picked.active {
                let fw = t.width(Face::Regular, 15.0, folder);
                l.text(t, Face::Regular, 15.0, c.right() - 28.0 - fw, c.y + 48.0, SOFT, folder);
            }
            self.draw_tick(i, c.right() - 56.0, c.y + 28.0);
            self.hit(c, Hit::Card(i));
        }
    }

    /// Every note is a block, taller the more you've written.
    fn draw_blocks(&mut self, shown: &[usize], area: Rect) {
        let count = shown.len();
        let cols = ((count as f32).sqrt().ceil() as usize).clamp(3, 6);
        let rows = count.div_ceil(cols).max(2);
        const PITCH: f32 = 1.3;
        let span = (cols + rows) as f32 * PITCH;
        let u = (area.w * 0.9 / span).min(((area.h - 60.0) / (span * 0.55 + 1.9)).max(52.0)).min(96.0);
        let v = u * 0.54;
        let top = u * 1.5;
        self.tall = area.y + span * v + top + 120.0;
        let ox = area.x + area.w / 2.0 - (cols as f32 - rows as f32) * PITCH * u / 2.0;
        let oy = area.y + ((area.h - span * v + top) / 2.0).max(top + 40.0) - self.scroll_y;
        let at = |i: f32, j: f32, z: f32| [ox + (i - j) * u, oy + (i + j) * v - z];
        // Cached per note until its ink changes, so a still library does
        // not walk every stroke on every frame.
        let much: Vec<f32> = shown.iter().map(|&i| self.notes[i].ink_mass()).collect();
        let most = much.iter().copied().fold(1.0, f32::max);
        // They rise one after another.
        let rise = |n: usize| (self.rise.now(self.now) * 1.6 - 0.6 * n as f32 / count as f32).clamp(0.0, 1.0);
        let high: Vec<f32> = (0..count).map(|n| top * rise(n) * (0.14 + 0.86 * much[n] / most)).collect();

        let l = &mut self.scene.mid;
        // Back to front, one diagonal at a time: the order a stable sort by
        // `n % cols + n / cols` gives, without sorting.
        let mut order: Vec<usize> = Vec::with_capacity(cols * rows);
        for d in 0..cols + rows - 1 {
            for j in d.saturating_sub(cols - 1)..=d.min(rows - 1) {
                order.push(j * cols + (d - j));
            }
        }
        let pad = (PITCH - 1.0) / 2.0;
        let spot = |n: usize| ((n % cols) as f32 * PITCH + pad, (n / cols) as f32 * PITCH + pad);
        // A block is at its highest while it rises, so cull with that
        // height: one that is below the screen now may still come up.
        let (vw, vh) = (self.w, self.h);
        // A label is at most 2u wide, and its tap box grows 6 more; a line
        // is 2 wide. Keep both when deciding what is off screen.
        let (over, edge) = (u + 24.0, 6.0);
        let visible = |n: usize| {
            let (i, j) = spot(n);
            let (x0, x1) = (ox + (i - j - 1.0) * u - over, ox + (i - j + 1.0) * u + over);
            let (y0, y1) = (oy + (i + j) * v - top - edge, oy + (i + j + 2.0) * v + edge);
            x1 >= 0.0 && x0 <= vw && y1 >= 0.0 && y0 <= vh
        };
        for &n in order.iter().filter(|&&n| visible(n)) {
            let (i, j) = spot(n);
            l.face(at(i, j, 0.0), [u, v], [-u, v], 1.0, CARD, LINE);
        }
        let (mut tags, mut faces) = (Vec::new(), Vec::new());
        for &n in order.iter().filter(|&&n| n < count && visible(n)) {
            let z = high[n];
            let (i, j) = spot(n);
            let c = self.notes[shown[n]].color;
            let (top, left, front) = (at(i, j, z), at(i, j + 1.0, z), at(i + 1.0, j + 1.0, z));
            l.face(left, [u, v], [0.0, z], 0.0, mix(c, TEXT, 0.2), TEXT);
            l.face(front, [u, -v], [0.0, z], 0.0, mix(c, TEXT, 0.42), TEXT);
            l.face(top, [u, v], [-u, v], 0.0, c, TEXT);
            let hex = [top, at(i + 1.0, j, z), at(i + 1.0, j, 0.0), at(i + 1.0, j + 1.0, 0.0), at(i, j + 1.0, 0.0), left];
            for k in 0..6 {
                l.path(&[hex[k], hex[(k + 1) % 6]], 2.0, TEXT);
            }
            l.path(&[left, front, hex[1]], 2.0, TEXT);
            l.path(&[front, hex[3]], 2.0, TEXT);
            faces.push((hex, shown[n]));
            tags.push((shown[n], at(i + 0.5, j + 0.5, z)));
        }
        for (hex, n) in faces {
            self.hit_hex(hex, Hit::Card(n));
        }
        for (n, p) in tags {
            let picked = self.picked.notes.contains(&n);
            let t = &mut self.scene.text;
            let (name, name_w) = t.fit_width(Face::SemiBold, 15.0, &self.notes[n].name, u * 2.0);
            let w = name_w + 24.0;
            let b = rect(p[0] - w / 2.0, p[1] - 15.0, w, 30.0);
            let l = &mut self.scene.mid;
            l.round(b, 8.0, EDGE, if picked { PICK } else { CARD }, TEXT);
            l.text_mid_at(t, Face::SemiBold, 15.0, p[0], p[1] + 5.0, on_pick(picked), &name, w - 24.0);
            self.hit(b.grow(6.0), Hit::Card(n));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_block_label_does_not_measure_its_text_again() {
        let mut app = App::new(800.0, 400.0, 2.0);
        app.notes.push(crate::model::Note::blank(1, "A note", crate::theme::INK));
        app.bare();
        app.draw_blocks(&[0], crate::draw::rect(72.0, 168.0, 728.0, 232.0));
        assert_eq!(app.scene.mid.measured, 0, "the card's width is reused for the text");
    }

    #[test]
    fn the_drawer_counts_each_row_once_per_note() {
        let note = |id: u64, folder: Option<u64>, tags: &[&str], starred: bool, trashed: Option<u64>| {
            let mut n = crate::model::Note::blank(id, "", crate::theme::INK);
            (n.folder, n.tags, n.starred, n.trashed) = (folder, tags.iter().map(|s| s.to_string()).collect(), starred, trashed);
            n
        };
        let notes = [
            note(1, Some(10), &["a", "b"], false, None),
            note(2, Some(10), &["a"], true, None),
            note(3, Some(11), &["a", "a"], false, None),
            // Trashed, but it names a live folder and a live tag: it must
            // not count in any live row.
            note(4, Some(10), &["a"], false, Some(5)),
        ];
        let mut tally = Tally::default();
        for (i, n) in notes.iter().enumerate() {
            tally.add(i, n);
        }
        let counts = tally.finish();
        assert_eq!((counts.all, counts.starred, counts.trashed), (3, 1, 1));
        assert_eq!(counts.folders.get(&10), Some(&2));
        assert_eq!(counts.folders.get(&11), Some(&1));
        // A folder nothing lives in shows no count, not its folder number.
        assert_eq!(counts.folders.get(&12), None);
        // Three live notes wear `a`, and the third wears it twice: once each.
        let names: Vec<&str> = counts.tags.iter().map(|t| notes[t.note].tags[t.tag].as_str()).collect();
        assert_eq!(names, ["a", "b"]);
        assert_eq!(counts.tags.iter().map(|t| t.count).collect::<Vec<_>>(), [3, 1]);
    }

    #[test]
    fn the_library_counts_the_drawer_in_the_same_walk() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        let n = app.notes.len();
        app.scanned.set(0);
        app.draw_library();
        assert_eq!(app.scanned.get(), n, "one pass for the page and the drawer");
    }

    #[test]
    fn a_tag_page_counts_the_drawer_in_one_walk() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.notes.truncate(7);
        for (i, n) in app.notes.iter_mut().enumerate() {
            n.tags = vec!["algebra".into()];
            n.name = if i < 3 { "Match".into() } else { "Other".into() };
        }
        app.notes[4].trashed = Some(5);
        app.search = "Match".into();
        (app.section, app.tag) = (Section::Tag, Some("algebra".into()));
        let mut page = app.shown();
        page.sort();
        assert_eq!(page, [0, 1, 2], "the tag page keeps live search matches only");
        let n = app.notes.len();
        app.scanned.set(0);
        app.draw_library();
        assert_eq!(app.scanned.get(), n, "one pass for a tag page and the drawer");
        assert_eq!(app.section, Section::Tag, "an active tag stays open even with a search");
    }

    #[test]
    fn a_vanished_tag_falls_back_to_all_notes() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        (app.section, app.tag) = (Section::Tag, Some("missing".into()));
        app.draw_library();
        assert_eq!(app.section, Section::All);
        assert_eq!(app.tag, None);
    }
}
