//! Everything around the page: tools, header, menus, dialogs.
use crate::app::*;
use crate::draw::{rect, Face, EDGE};
use crate::icons::*;
use crate::model::{page_at, Body, State};
use crate::store;
use crate::theme::*;
use crate::tools::Live;

pub(crate) const CELL: f32 = 52.0;

/// What to write with on something black, or not.
pub(crate) fn on_pick(yes: bool) -> Rgba {
    if yes { CARD } else { TEXT }
}

impl App {
    pub(crate) fn draw_chrome(&mut self, id: usize, chrome: f32) {
        let on = chrome > 0.5;
        if chrome > 0.001 {
            if self.panel {
                self.draw_pages(id, chrome);
            }
            if self.full {
                self.draw_unfull(chrome);
            } else {
                self.draw_head(id, chrome);
            }
            self.draw_dock(id, chrome);
            self.draw_stepper(id, chrome);
        }
        if !on && self.recording.is_some_and(|(_, since)| since.is_some()) {
            self.scene.ui.round(rect(self.w - 34.0, 20.0, 14.0, 14.0), 7.0, 0.0, BAD, BAD);
        }
        if !matches!(self.live, Some((_, Live::Loop(_)))) {
            self.draw_selection();
        }
    }

    /// How much of the top the bar covers.
    pub(crate) fn head(&self) -> f32 {
        if self.full {
            0.0
        } else {
            HEAD
        }
    }

    /// In full screen, the one way back out: a small round button in the
    /// top right corner that fades with the rest of the controls.
    fn draw_unfull(&mut self, chrome: f32) {
        let b = rect(self.w - 58.0, 10.0 - 60.0 * (1.0 - chrome), 48.0, 48.0);
        self.scene.ui.raised(b, 24.0, CARD);
        icon(&mut self.scene.ui, SHRINK, b.x + 24.0, b.y + 24.0, 0.95, TEXT);
        if chrome > 0.5 {
            self.hit(b.grow(4.0), Hit::Full);
        }
    }

    fn draw_head(&mut self, id: usize, chrome: f32) {
        let high = self.head();
        let y = -(high + 2.0) * (1.0 - chrome);
        let w = self.w;
        let l = &mut self.scene.ui;
        l.fill(rect(0.0, y, w, high), BASE);
        l.fill(rect(0.0, y + high - EDGE, w, EDGE), TEXT);
        icon(l, BACK, 34.0, y + HEAD / 2.0, 1.05, TEXT);
        let mut spots = vec![(rect(8.0, 6.0, CELL, CELL), Hit::Home)];
        let note = &self.notes[id];
        let name = note.name.clone();
        let reader = self.reader_seen;
        let qs: Vec<(usize, bool)> = note
            .alive()
            .filter(|&q| !note.questions[q].auto)
            .map(|q| (q, note.questions[q].completed))
            .collect();
        // Written in, per question, in one pass over the items.
        let mut answered = vec![false; note.questions.len()];
        for (q, _) in note.writing() {
            // A loaded note can point at a question that is not there. It
            // answers nothing, but its ink still shows.
            if let Some(a) = answered.get_mut(q) {
                *a = true;
            }
        }
        // The question you're on, or the one in the middle of the screen.
        let [mx, my] = self.camera.to_world(w / 2.0, self.h / 2.0);
        let near = |q: usize| {
            let f = note.questions[q].frame;
            (f.x + f.w / 2.0 - mx).abs() * 0.3 + if my < f.y { f.y - my } else if my > f.bottom() { my - f.bottom() } else { 0.0 }
        };
        let seen = qs.iter().position(|&(q, ..)| Some(q) == self.focus).or_else(|| (0..qs.len()).min_by(|&a, &b| near(qs[a].0).total_cmp(&near(qs[b].0))));
        let (reading, panel, menu, focus) = (self.reading, self.panel, self.menu, self.focus);
        let (mark_right, mark_wrong) = (self.mark(State::Right), self.mark(State::Wrong));
        let mark_domain = self.mark(State::DomainOnly);

        // From the right: more, read, pages, questions, insert.
        let l = &mut self.scene.ui;
        let mut x = w - 6.0;
        let mut buttons = vec![(MORE, Hit::Menu(Menu::More), menu == Some(Menu::More)), (if reading { PEN } else { BOOK }, Hit::ReadMode, false)];
        if !reading {
            buttons.push((PAGES, Hit::Panel, panel));
            if w >= 560.0 {
                buttons.push((SPARK, Hit::Menu(Menu::Ai), menu == Some(Menu::Ai)));
            }
            buttons.push((PLUS, Hit::Menu(Menu::Insert), menu == Some(Menu::Insert)));
        }
        for (glyph, hit, on) in buttons {
            x -= 50.0;
            let b = rect(x, y + 8.0, 48.0, 48.0);
            if on {
                l.chosen(b.grow(-3.0), 12.0);
            }
            icon(l, glyph, b.x + 24.0, b.y + 24.0, 1.05, on_pick(on));
            spots.push((b, hit));
        }
        if self.shelf.prefs.still {
            x -= 50.0;
            let b = rect(x, y + 8.0, 48.0, 48.0);
            l.chosen(b.grow(-3.0), 12.0);
            icon(l, LOCK, b.x + 24.0, b.y + 24.0, 0.9, on_pick(true));
            spots.push((b, Hit::Set(crate::settings::Set::Still)));
        }

        // The questions, as far as there's room.
        let room = ((x - 16.0 - 220.0) / 42.0).max(0.0) as usize;
        // Those around where you are, when they don't all fit.
        let first = seen.unwrap_or(0).saturating_sub(room / 2).min(qs.len().saturating_sub(room));
        let shown = qs.len().min(first + room);
        // Checked: its mark. Written in but not checked: grey. Nothing yet: no
        // bar. A done mark is a separate check glyph, never a checker colour.
        // Only the questions actually shown need their state, and only a
        // mark needs its rows: a box with no verdict reads from its ids.
        let marks: Vec<Option<Rgba>> = (first..shown)
            .map(|k| {
                let q = qs[k].0;
                let rows = note.row(q);
                match check_state(note, q, rows.as_deref(), reader) {
                    CheckState::Proven => Some(mark_right),
                    CheckState::Wrong => Some(mark_wrong),
                    CheckState::DomainOnly => Some(mark_domain),
                    _ if answered[q] => Some(IDLE),
                    _ => None,
                }
            })
            .collect();
        let t = &mut self.scene.text;
        let mut end = x;
        for (k, (q, completed)) in qs.iter().enumerate().take(shown).skip(first) {
            let b = rect(x - 8.0 - (shown - k) as f32 * 42.0, y + 15.0, 34.0, 34.0);
            let here = focus == Some(*q);
            l.round(b, 9.0, EDGE, if here { PICK } else { CARD }, TEXT);
            if let Some(c) = marks[k - first] {
                l.round(rect(b.x + 6.0, b.bottom() - 9.0, 22.0, 4.0), 2.0, 0.0, c, c);
            }
            if *completed {
                icon(l, CHECK, b.x + 8.0, b.y + 8.0, 0.3, on_pick(here));
            }
            l.text_mid(t, Face::SemiBold, 15.0, b.x + 17.0, b.y + 20.0, on_pick(here), &(k + 1).to_string());
            spots.push((b.grow(4.0), Hit::Question(*q)));
            end = end.min(b.x);
        }

        let room = (end - 64.0 - 20.0).max(0.0);
        if room >= 20.0 {
            let name = t.fit(Face::SemiBold, 19.0, &name, room);
            let text_end = l.text(t, Face::SemiBold, 19.0, 64.0, y + 39.0, TEXT, &name).min(end - 6.0);
            if text_end > 58.0 {
                spots.push((rect(58.0, y + 8.0, (text_end - 52.0).min(end - 64.0).max(1.0), 48.0), Hit::Rename(id)));
            }
        }
        if chrome > 0.5 {
            self.hit(rect(0.0, 0.0, w, high), Hit::Chrome);
            for (r, h) in spots {
                self.hit(r, h);
            }
        }
        if let Some((_, Some(since))) = self.recording {
            let b = rect(w / 2.0 - 76.0, y + high + 12.0 + (self.dock_box().h + 12.0) * self.dock.up.to, 152.0, 48.0);
            let l = &mut self.scene.ui;
            l.raised(b, 14.0, CARD);
            l.round(rect(b.x + 20.0, b.y + 18.0, 12.0, 12.0), 6.0, 0.0, BAD, BAD);
            l.text(&mut self.scene.text, Face::Regular, 18.0, b.x + 44.0, b.y + 30.0, TEXT, &store::length((self.now - since) as u32));
            icon(l, STOP, b.right() - 28.0, b.y + 24.0, 0.8, TEXT);
            self.hit(b, Hit::StopRecording);
        }
    }

    /// Steps through the questions while one fills the screen. The status
    /// words distinguish what a checker knows from what the writer marked.
    fn draw_stepper(&mut self, id: usize, chrome: f32) {
        let Some(q) = self.focus else { return };
        let note = &self.notes[id];
        let Some(question) = note.questions.get(q) else { return };
        let all: Vec<usize> = note.alive().filter(|&o| !note.questions[o].auto).collect();
        let Some(k) = all.iter().position(|&o| o == q) else { return };
        let rows = note.row(q);
        let check = check_state(note, q, rows.as_deref(), self.reader_seen);
        let done = note.completed(q);
        let shown_typeset = note.formatted(q);
        let real = question.script.is_none();
        let c = match check {
            CheckState::Proven => self.mark(State::Right),
            CheckState::Wrong => self.mark(State::Wrong),
            CheckState::DomainOnly => self.mark(State::DomainOnly),
            _ => IDLE,
        };
        let width = (if real { 766.0f32 } else { 480.0 }).min((self.w - 24.0).max(160.0));
        let b = rect(((self.w - width) / 2.0).max(8.0), self.floor() - 76.0 * chrome, width, 60.0);
        self.hit(b, Hit::Chrome);
        let show_done = real && width >= 440.0;
        let show_room = real && width >= 550.0;
        let show_format = real && width >= 762.0;
        let action_left = if show_format {
            b.right() - 574.0
        } else if show_room {
            b.right() - 356.0
        } else if show_done {
            b.right() - 250.0
        } else {
            b.right() - 144.0
        };
        let label_room = (action_left - (b.x + 40.0) - 8.0).max(0.0);
        // The heading opens the question's answer-and-hint panel.
        if label_room >= 24.0 {
            self.hit(rect(b.x + 8.0, b.y + 4.0, action_left - b.x - 12.0, 52.0), Hit::QuestionPanel(q));
        }
        let l = &mut self.scene.ui;
        l.raised(b, 16.0, CARD);
        l.round(rect(b.x + 20.0, b.y + 30.0, 11.0, 11.0), 3.0, 0.0, c, c);
        if label_room >= 24.0 {
            let heading = self.scene.text.fit(Face::SemiBold, 16.0, &format!("Question {} of {}", k + 1, all.len()), label_room);
            let sub = self.scene.text.fit(Face::Regular, 13.5, check.words(), label_room);
            l.text(&mut self.scene.text, Face::SemiBold, 16.0, b.x + 40.0, b.y + 24.0, TEXT, &heading);
            l.text(&mut self.scene.text, Face::Regular, 13.5, b.x + 40.0, b.y + 45.0, SOFT, &sub);
        }
        let step = |d: usize| all.get(k.wrapping_add(d)).copied();
        let (prev, next) = (step(usize::MAX), step(1));
        if real {
            let room = show_room.then(|| rect(b.right() - 356.0, b.y + 11.0, 98.0, 38.0));
            let mark = show_done.then(|| rect(b.right() - 250.0, b.y + 11.0, 96.0, 38.0));
            if let Some(room) = room {
                // Wide enough that the label clears the icon.
                l.frame(room, 1.5, LINE, SOFT);
                icon(l, MOVE, room.x + 16.0, room.y + 19.0, 0.55, SOFT);
                l.text_mid(&mut self.scene.text, Face::SemiBold, 13.5, room.x + 58.0, room.y + 20.0, TEXT, "Add room");
            }
            if let Some(mark) = mark {
                l.round(mark, 10.0, 0.0, if done { PICK } else { SOFT }, if done { PICK } else { SOFT });
                if done {
                    icon(l, CHECK, mark.x + 18.0, mark.y + 19.0, 0.52, CARD);
                }
                l.text_mid(&mut self.scene.text, Face::SemiBold, 13.5, mark.x + if done { 56.0 } else { 48.0 }, mark.y + 20.0, if done { CARD } else { TEXT }, if done { "Done" } else { "Mark done" });
            }
            if show_done {
                l.fill(rect(b.right() - 144.0, b.y + 16.0, 1.0, 28.0), LINE);
            }
            // Typeset instead of ink, and a clean copy of this question,
            // left of the room button. Narrow bars leave them to the menu.
            let format = show_format.then(|| rect(b.right() - 574.0, b.y + 11.0, 88.0, 38.0));
            let copy = format.filter(|_| self.can.export).map(|_| rect(b.right() - 478.0, b.y + 11.0, 112.0, 38.0));
            if let Some(format) = format {
                l.round(format, 10.0, 0.0, if shown_typeset { PICK } else { SOFT }, if shown_typeset { PICK } else { SOFT });
                l.text_mid(&mut self.scene.text, Face::SemiBold, 13.5, format.x + 44.0, format.y + 20.0, if shown_typeset { CARD } else { TEXT }, "Format");
            }
            if let Some(copy) = copy {
                l.round(copy, 10.0, 0.0, SOFT, SOFT);
                l.text_mid(&mut self.scene.text, Face::SemiBold, 13.5, copy.x + 56.0, copy.y + 20.0, TEXT, "Clean copy");
            }
            if let Some(room) = room {
                self.hit(room, Hit::QuestionRoom(q));
            }
            if let Some(mark) = mark {
                self.hit(mark, Hit::QuestionDone(q));
            }
            if let Some(format) = format {
                self.hit(format, Hit::Format(q));
            }
            if let Some(copy) = copy {
                self.hit(copy, Hit::CleanCopy(q));
            }
        }
        for (x, glyph, to) in [(b.right() - 140.0, PREV, prev), (b.right() - 92.0, NEXT, next), (b.right() - 44.0, CLOSE, Some(q))] {
            let c = rect(x, b.y + 4.0, 44.0, 52.0);
            icon(&mut self.scene.ui, glyph, c.x + 22.0, c.y + 26.0, 0.85, if to.is_some() { TEXT } else { IDLE });
            if let Some(to) = to {
                self.hit(c, Hit::Question(to));
            }
        }
    }

    fn draw_pages(&mut self, id: usize, chrome: f32) {
        let x = self.w - PANEL * chrome;
        let top = self.head();
        let (w, h) = (168.0, 168.0 * 1500.0 / 1128.0);
        let step = h + 52.0;
        let here = page_at(self.camera.to_world(0.0, top + (self.h - top) * 0.4)[1]);
        let count = self.notes[id].pages.len();
        self.panel_tall = top + 24.0 + count as f32 * step + 80.0;
        // Pages can go while the panel is scrolled down, so the scroll never
        // stays past what is left to show.
        self.panel_y = self.panel_y.min((self.panel_tall - self.h).max(0.0));
        let all = rect(x, top, PANEL, self.h - top);
        let l = &mut self.scene.ui;
        l.fill(all, BASE);
        l.fill(rect(x, top, EDGE, all.h), TEXT);
        self.hit(all, Hit::Chrome);
        for p in 0..count {
            let r = rect(x + 26.0, top + 24.0 + p as f32 * step - self.panel_y, w, h);
            if r.y > self.h || r.bottom() + 40.0 < top {
                continue;
            }
            let on = p == here;
            if on {
                self.scene.ui.block(r, 8.0);
            }
            self.mini(id, p, r, true);
            let l = &mut self.scene.ui;
            l.crop(r, 8.0, BASE, TEXT, on);
            if self.notes[id].pages[p].starred {
                let b = rect(r.right() - 34.0, r.y, 18.0, 30.0);
                l.round(b, 0.0, EDGE, PICK, PICK);
            }
            let face = if on { Face::SemiBold } else { Face::Regular };
            l.text_mid(&mut self.scene.text, face, 15.0, r.x + w / 2.0, r.bottom() + 28.0, if on { TEXT } else { SOFT }, &(p + 1).to_string());
            icon(l, MORE, r.right() - 14.0, r.bottom() + 23.0, 0.75, SOFT);
            self.hit(r.grow(4.0), Hit::GoPage(p));
            self.hit(rect(r.right() - 40.0, r.bottom() + 2.0, 52.0, 40.0), Hit::Menu(Menu::Page(p)));
        }
        let b = rect(x + 26.0, top + 24.0 + count as f32 * step - self.panel_y, w, 48.0);
        let l = &mut self.scene.ui;
        l.round(b, 14.0, EDGE, CARD, TEXT);
        l.text_mid(&mut self.scene.text, Face::SemiBold, 16.0, b.x + w / 2.0, b.y + 30.0, TEXT, "Add page");
        self.hit(b, Hit::AddPage);
    }

    fn draw_selection(&mut self) {
        let (Some(s), Some(n)) = (&self.selection, self.note()) else { return };
        let turns = s.ids.iter().all(|&i| matches!(n.items()[i].body, Body::Ink { .. }));
        let plain = s.ids.iter().all(|&i| matches!(n.items()[i].body, Body::Picture(_) | Body::Link { .. }));
        let equation = s.ids.first().copied().filter(|&k| s.ids.len() == 1 && self.equation(k).is_some());
        // Only handwriting has a baseline to align; a highlighter does not.
        let writing = s.ids.iter().any(|&i| n.items()[i].is_writing());
        let b = self.camera.to_screen(s.bounds.grow(10.0));
        let (top, floor) = (self.head(), self.floor());
        let l = &mut self.scene.ui;
        l.round(b, 4.0, 1.5, alpha(COBALT, 0.05), COBALT);
        l.round(rect(b.right() - 9.0, b.bottom() - 9.0, 18.0, 18.0), 9.0, 2.5, PAPER, COBALT);
        if turns {
            let c = rect(b.x - 14.0, b.bottom() - 14.0, 28.0, 28.0);
            l.round(c, 14.0, 2.0, PAPER, COBALT);
            icon(l, TURN, b.x, b.bottom(), 0.62, COBALT);
        }
        if self.live.is_some() || matches!(self.menu, Some(Menu::Recolor | Menu::Colors)) {
            return;
        }
        let mut tools = vec![(CUT, Hit::Cut), (COPY, Hit::Copy), (TWIN, Hit::Twin), (TRASH, Hit::Delete)];
        if !plain {
            tools.insert(0, (DROP, Hit::Menu(Menu::Recolor)));
            if writing {
                tools.insert(1, (TIDY, Hit::Tidy));
            }
        }
        if let Some(k) = equation {
            tools.insert(0, (GRAPH, Hit::GraphIt(k)));
        }
        let count = tools.len().max(1) as f32;
        let max_w = (self.w - 24.0).max(48.0);
        let step = ((max_w - 12.0) / count).clamp(1.0, CELL);
        let w = tools.len() as f32 * step + 12.0;
        let mut y = b.y - CELL - 18.0;
        if y < top + 8.0 {
            y = (b.bottom() + 20.0).min(floor - CELL - 16.0);
        }
        let bar = rect((b.x + b.w / 2.0 - w / 2.0).clamp(12.0, (self.w - w - 12.0).max(12.0)), y, w, CELL);
        l.raised(bar, 14.0, CARD);
        let icon_scale = 0.9 * (step / CELL).min(1.0);
        for (i, (glyph, hit)) in tools.into_iter().enumerate() {
            let c = rect(bar.x + 6.0 + i as f32 * step, bar.y, step, CELL);
            icon(&mut self.scene.ui, glyph, c.x + step / 2.0, c.y + CELL / 2.0, icon_scale, TEXT);
            self.hit(c, hit);
        }
    }

    pub(crate) fn draw_dialog(&mut self) {
        let Some(t) = &self.typing else { return };
        let title = match t.field {
            Field::NoteName(_) => "Rename note",
            Field::FolderName(_) => "Rename folder",
            Field::NewFolder(_) => "New folder",
            Field::Tags(_) => "Tags",
            Field::ExplainerEndpoint => "Provider address",
            Field::ExplainerModel => "Model",
            Field::ExplainerModelFilter => "Filter models",
            Field::ExplainerKey => "API key",
            Field::ReadingCorrection => "What this line says",
            Field::Search | Field::Words(..) => return,
        };
        let text = t.text.clone();
        let masking = t.field == Field::ExplainerKey;
        self.scene.ui.fill(rect(0.0, 0.0, self.w, self.h), alpha(INK, 0.45));
        self.hit(rect(0.0, 0.0, self.w, self.h), Hit::Dismiss);
        let w = 420f32.min(self.w - 40.0);
        let b = self.popup((self.w - w) / 2.0, self.h * 0.14, w, 190.0);
        let t = &mut self.scene.text;
        let l = &mut self.scene.ui;
        l.text(t, Face::SemiBold, 19.0, b.x + 28.0, b.y + 44.0, TEXT, title);
        let field = rect(b.x + 28.0, b.y + 64.0, b.w - 56.0, 48.0);
        l.fill(rect(field.x, field.bottom() - 2.0, field.w, 2.0), COBALT);
        // A typed API key is masked as it goes in and never shown again.
        let masked;
        let text = if masking {
            masked = "•".repeat(text.chars().count());
            &masked
        } else {
            &text
        };
        // The end being typed stays in view.
        let mut shown = text.as_str();
        while t.width(Face::Regular, 19.0, shown) > field.w - 12.0 {
            let mut c = shown.chars();
            c.next();
            shown = c.as_str();
        }
        if text.is_empty() && title == "Tags" {
            l.text(t, Face::Regular, 19.0, field.x + 2.0, field.y + 30.0, IDLE, "homework week3");
        }
        let end = l.text(t, Face::Regular, 19.0, field.x + 2.0, field.y + 30.0, TEXT, shown);
        l.fill(rect(end + 1.0, field.y + 12.0, 2.0, 24.0), COBALT);
        let (y, half) = (b.bottom() - 66.0, b.w / 2.0);
        for (x, name, hit) in [(b.x, "Cancel", Hit::Dismiss), (b.x + half, "Save", Hit::Save)] {
            let c = rect(x + 12.0, y + 6.0, half - 24.0, 46.0);
            if hit == Hit::Save {
                self.scene.ui.chosen(c, 12.0);
            }
            self.scene.ui.text_mid(&mut self.scene.text, Face::SemiBold, 17.0, c.x + c.w / 2.0, c.y + 29.0, on_pick(hit == Hit::Save), name);
            self.hit(c, hit);
        }
    }

    pub(crate) fn draw_toast(&mut self) {
        let floor = self.floor();
        let Some((s, _)) = &self.toast else { return };
        let t = &mut self.scene.text;
        let w = t.width(Face::Regular, 16.0, s) + 48.0;
        // Above anything else floating down there.
        let up = if self.focus.is_some() || self.picked.active || self.aid.said() { 72.0 } else { 0.0 };
        let r = rect((self.w - w) / 2.0, (floor - 64.0).min(self.h - 92.0) - up, w, 48.0);
        self.scene.ui.round(r, 14.0, 0.0, TEXT, TEXT);
        self.scene.ui.text_mid(t, Face::Regular, 16.0, self.w / 2.0, r.y + 30.0, CARD, s);
    }
}
