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

/// The question in front: its place, counted from one, and the questions
/// before and after it.
pub(crate) struct Beside {
    pub q: usize,
    pub at: usize,
    pub of: usize,
    pub prev: Option<usize>,
    pub next: Option<usize>,
}

impl App {
    pub(crate) fn draw_chrome(&mut self, id: usize, chrome: f32) {
        let on = chrome > 0.5;
        if chrome > 0.001 {
            if self.panel {
                self.draw_pages(id, chrome);
            }
            if !self.full {
                self.draw_head(id, chrome);
            }
            self.draw_dock(id, chrome);
        }
        // The question panel is not part of the fading chrome: it stays
        // while the writer writes beside it.
        self.draw_question_panel(id);
        if !on && self.recording.is_some() {
            self.scene.ui.round(rect(self.w - 34.0, 20.0, 14.0, 14.0), 7.0, 0.0, BAD, BAD);
        }
        if !matches!(self.live, Some((_, Live::Loop(_)))) {
            self.draw_selection();
        }
    }

    /// How much of the top the bar covers.
    pub(crate) fn head(&self) -> f32 {
        if self.full { 0.0 } else { HEAD }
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
        let (reading, panel, menu) = (self.reading, self.panel, self.menu);
        let front = self.beside().map(|b| {
            let check = check_state(&self.notes[id], b.q, None, self.reader_seen);
            (b, check, self.check_mark(check))
        });

        // From the right: more, full screen, pages, helper, insert.
        let l = &mut self.scene.ui;
        let mut x = w - 6.0;
        let mut buttons = vec![(MORE, Hit::Menu(Menu::More), menu == Some(Menu::More)), if reading { (PEN, Hit::ReadMode, false) } else { (EXPAND, Hit::Full, false) }];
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

        // The question in front, and the ones either side of it. Nothing
        // about questions is up here until one is opened on the page.
        let t = &mut self.scene.text;
        let mut end = x;
        if let Some((b, check, color)) = front {
            let arrows = x - 64.0 >= 220.0;
            let says = if arrows { format!("{} of {}", b.at, b.of) } else { format!("{}/{}", b.at, b.of) };
            let wide = t.width(Face::SemiBold, 17.0, &says) + 46.0;
            let open = menu == Some(Menu::Question(b.q));
            let mid = y + HEAD / 2.0;
            let mut parts = vec![(None, wide, Some(Hit::Menu(Menu::Question(b.q))))];
            if arrows {
                parts.insert(0, (Some(NEXT), 40.0, b.next.map(|q| Hit::Focus(Some(q)))));
                parts.push((Some(PREV), 40.0, b.prev.map(|q| Hit::Focus(Some(q)))));
            }
            for (glyph, w, hit) in parts {
                end -= w;
                let c = rect(end, mid - 22.0, w, 44.0);
                match glyph {
                    Some(g) => icon(l, g, c.x + w / 2.0, mid, 0.8, if hit.is_some() { TEXT } else { IDLE }),
                    None => {
                        if open {
                            l.chosen(c, 12.0);
                        }
                        crate::question_panel::status_icon(l, check, c.x + 18.0, mid, if open { CARD } else { color });
                        l.text(t, Face::SemiBold, 17.0, c.x + 34.0, mid + 6.0, on_pick(open), &says);
                    }
                }
                if let Some(hit) = hit {
                    spots.push((c, hit));
                }
            }
        }

        let room = end - 64.0 - 20.0;
        let name = t.fit(Face::SemiBold, 19.0, &name, room);
        let end = l.text(t, Face::SemiBold, 19.0, 64.0, y + 39.0, TEXT, &name);
        spots.push((rect(58.0, y + 8.0, end - 52.0, 48.0), Hit::Rename(id)));
        if chrome > 0.5 {
            self.hit(rect(0.0, 0.0, w, high), Hit::Chrome);
            for (r, h) in spots {
                self.hit(r, h);
            }
        }
        if let Some((_, since)) = self.recording {
            let b = rect(w / 2.0 - 76.0, y + high + 12.0 + (self.dock_box().h + 12.0) * self.dock.up.to, 152.0, 48.0);
            let l = &mut self.scene.ui;
            l.raised(b, 14.0, CARD);
            l.round(rect(b.x + 20.0, b.y + 18.0, 12.0, 12.0), 6.0, 0.0, BAD, BAD);
            l.text(&mut self.scene.text, Face::Regular, 18.0, b.x + 44.0, b.y + 30.0, TEXT, &store::length((self.now - since) as u32));
            icon(l, STOP, b.right() - 28.0, b.y + 24.0, 0.8, TEXT);
            self.hit(b, Hit::StopRecording);
        }
    }

    /// The question in front, and where it is among the rest.
    pub(crate) fn beside(&self) -> Option<Beside> {
        let (q, n) = (self.focus?, self.note()?);
        let all: Vec<usize> = n.alive().collect();
        let k = all.iter().position(|&o| o == q)?;
        Some(Beside { q, at: k + 1, of: all.len(), prev: k.checked_sub(1).map(|k| all[k]), next: all.get(k + 1).copied() })
    }

    /// The colour a check is told in.
    pub(crate) fn check_mark(&self, check: CheckState) -> Rgba {
        match check {
            CheckState::Proven => self.mark(State::Right),
            CheckState::Wrong => self.mark(State::Wrong),
            CheckState::DomainOnly => self.mark(State::DomainOnly),
            _ => SOFT,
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
        let w = tools.len() as f32 * CELL + 12.0;
        let mut y = b.y - CELL - 18.0;
        if y < top + 8.0 {
            y = (b.bottom() + 20.0).min(floor - CELL - 16.0);
        }
        let bar = rect((b.x + b.w / 2.0 - w / 2.0).clamp(12.0, (self.w - w - 12.0).max(12.0)), y, w, CELL);
        l.raised(bar, 14.0, CARD);
        for (i, (glyph, hit)) in tools.into_iter().enumerate() {
            let c = rect(bar.x + 6.0 + i as f32 * CELL, bar.y, CELL, CELL);
            icon(&mut self.scene.ui, glyph, c.x + CELL / 2.0, c.y + CELL / 2.0, 0.9, TEXT);
            self.hit(c, hit);
        }
        // One loose line at a time can be typed over, so it can be
        // checked even when nothing was read from it.
        if self.check_line_target().is_some() {
            let label = "Check this line";
            let pw = self.scene.text.width(Face::SemiBold, 17.0, label) + 56.0;
            let py = if bar.y - 62.0 >= top + 8.0 { bar.y - 62.0 } else { (bar.bottom() + 14.0).min(floor - 58.0).max(top + 8.0) };
            let pill = rect((b.x + b.w / 2.0 - pw / 2.0).clamp(12.0, (self.w - pw - 12.0).max(12.0)), py, pw, 44.0);
            let l = &mut self.scene.ui;
            l.raised(pill, 22.0, CARD);
            icon(l, crate::icons::PEN, pill.x + 22.0, pill.y + 22.0, 0.8, COBALT);
            l.text(&mut self.scene.text, Face::SemiBold, 17.0, pill.x + 38.0, pill.y + 29.0, TEXT, label);
            self.hit(pill, Hit::CheckLine);
        }
    }

    pub(crate) fn draw_dialog(&mut self) {
        let Some(t) = &self.typing else { return };
        let title = match t.field {
            Field::NoteName(_) => "Rename note",
            Field::FolderName(_) => "Rename folder",
            Field::NewFolder(_) => "New folder",
            Field::Tags(_) => "Tags",
            Field::Search | Field::Words(..) | Field::ReadingCorrection => return,
        };
        let text = t.text.clone();
        self.scene.ui.fill(rect(0.0, 0.0, self.w, self.h), alpha(INK, 0.45));
        self.hit(rect(0.0, 0.0, self.w, self.h), Hit::Dismiss);
        let w = 420f32.min(self.w - 40.0);
        let b = self.popup((self.w - w) / 2.0, self.h * 0.14, w, 190.0);
        let t = &mut self.scene.text;
        let l = &mut self.scene.ui;
        l.text(t, Face::SemiBold, 19.0, b.x + 28.0, b.y + 44.0, TEXT, title);
        let field = rect(b.x + 28.0, b.y + 64.0, b.w - 56.0, 48.0);
        l.fill(rect(field.x, field.bottom() - 2.0, field.w, 2.0), COBALT);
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
        let up = if self.picked.is_some() || self.aid.said() { 72.0 } else { 0.0 };
        let r = rect((self.w - w) / 2.0, (floor - 64.0).min(self.h - 92.0) - up, w, 48.0);
        self.scene.ui.round(r, 14.0, 0.0, TEXT, TEXT);
        self.scene.ui.text_mid(t, Face::Regular, 16.0, self.w / 2.0, r.y + 30.0, CARD, s);
    }
}
