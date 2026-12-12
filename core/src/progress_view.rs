//! The Progress screen: topics weakest first, from the private history.
use crate::app::*;
use crate::concepts::Concept;
use crate::draw::{rect, Face, EDGE};
use crate::icons::*;
use crate::theme::*;

const INSET: f32 = 24.0;

impl App {
    /// Opens the Progress screen from the library drawer.
    pub(crate) fn open_progress(&mut self) {
        if self.screen != Screen::Progress {
            self.leave();
            self.fade_in();
            self.came = None;
            self.screen = Screen::Progress;
            self.progress_y = 0.0;
            self.measure();
        }
    }

    /// Starts practice for one topic. The practice screen is built
    /// separately; until it joins, tapping a topic lands here.
    pub(crate) fn open_practice(&mut self, _topic: Concept) {}

    pub(crate) fn tap_progress(&mut self, h: Hit) {
        match h {
            Hit::Progress => self.open_progress(),
            Hit::PracticeTopic(topic) => self.open_practice(topic),
            Hit::ClearProgress => self.clear_progress(),
            _ => {}
        }
    }

    pub(crate) fn draw_progress(&mut self) {
        self.bare();
        let (w, h) = (self.w, self.h);
        let room = (w - 2.0 * INSET).min(720.0);
        let x = ((w - room) / 2.0).round();
        let mut y = HEAD + 20.0 - self.progress_y;
        let summaries = crate::progress::summaries(&self.progress.events, crate::store::now());
        let total = self.progress.events.len();
        // Title.
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 34.0, x, y + 40.0, TEXT, "Progress");
        y += 64.0;
        if summaries.is_empty() {
            let lines = [
                "Nothing here yet.",
                "When a checked line is proved right or wrong,",
                "it is written down here, on this tablet only.",
            ];
            for (i, s) in lines.iter().enumerate() {
                self.scene.ui.text(&mut self.scene.text, Face::Regular, 17.0, x, y + 24.0 + i as f32 * 26.0, SOFT, s);
            }
            y += 120.0;
        } else {
            let sub = format!("{total} {}", if total == 1 { "line checked" } else { "lines checked" });
            self.scene.ui.text(&mut self.scene.text, Face::Regular, 16.0, x, y + 22.0, SOFT, &sub);
            y += 44.0;
            const ROW: f32 = 92.0;
            const PAD: f32 = 20.0;
            let card = rect(x, y, room, ROW * summaries.len() as f32);
            self.scene.ui.card(card, 16.0);
            let mut ry = y;
            for (i, s) in summaries.iter().enumerate() {
                let r = rect(x, ry, room, ROW);
                let l = &mut self.scene.ui;
                if i > 0 {
                    l.fill(rect(r.x + PAD, ry, r.w - 2.0 * PAD, 1.0), LINE);
                }
                let name = s.topic.name();
                let name = self.scene.text.fit(Face::SemiBold, 18.0, name, (r.w - 2.0 * PAD - 120.0).max(80.0));
                l.text(&mut self.scene.text, Face::SemiBold, 18.0, r.x + PAD, ry + 34.0, TEXT, &name);
                // Level and evidence, in plain words. Mastery bars are
                // never green or red: those colours mean right and wrong.
                let level = s.level();
                let detail = match s.score {
                    Some(score) => format!("{level} · {:.0}% · {} {}", score * 100.0, s.events, if s.events == 1 { "line" } else { "lines" }),
                    None => format!("{level} · {} {}", s.events, if s.events == 1 { "line" } else { "lines" }),
                };
                let detail = self.scene.text.fit(Face::Regular, 15.0, &detail, r.w - 2.0 * PAD - 90.0);
                l.text(&mut self.scene.text, Face::Regular, 15.0, r.x + PAD, ry + 58.0, SOFT, &detail);
                let last = format!("Last practised {}", crate::store::when(s.last));
                let last = self.scene.text.fit(Face::Regular, 15.0, &last, r.w - 2.0 * PAD - 90.0);
                l.text(&mut self.scene.text, Face::Regular, 15.0, r.x + PAD, ry + 79.0, SOFT, &last);
                if let Some(score) = s.score {
                    let bw = (r.w * 0.34).clamp(90.0, 220.0);
                    let bar = rect(r.right() - PAD - bw, ry + 30.0, bw, 10.0);
                    l.round(bar, 5.0, EDGE, LINE, LINE);
                    let fill_w = (bw * score as f32).max(if score > 0.0 { 5.0 } else { 0.0 });
                    if fill_w > 0.0 {
                        l.round(rect(bar.x, bar.y, fill_w, bar.h), 5.0, 0.0, PICK, PICK);
                    }
                }
                icon(l, NEXT, r.right() - PAD - 8.0, ry + 63.0, 0.75, SOFT);
                self.hit(r, Hit::PracticeTopic(s.topic));
                ry += ROW;
            }
            y = card.bottom() + 24.0;
        }
        if total > 0 {
            let label = "Clear history";
            let tw = self.scene.text.width(Face::Regular, 16.0, label);
            let b = rect(x, y, tw + 32.0, 44.0);
            let l = &mut self.scene.ui;
            l.card(b, 12.0);
            l.text_mid(&mut self.scene.text, Face::Regular, 16.0, b.x + b.w / 2.0, b.y + 29.0, TEXT, label);
            self.hit(b, Hit::Sure(Sure::ClearProgress));
            y = b.bottom() + 16.0;
        }
        self.progress_tall = y + self.progress_y + 40.0;
        let most = (self.progress_tall - h).max(0.0);
        if self.progress_y > most {
            self.progress_y = most;
            self.dirty = true;
        }
        // The bar, over whatever scrolled under it.
        let l = &mut self.scene.ui;
        l.fill(rect(0.0, 0.0, w, HEAD), BASE);
        l.fill(rect(0.0, HEAD - EDGE, w, EDGE), TEXT);
        icon(l, BACK, 26.0, HEAD / 2.0, 1.05, TEXT);
        l.text(&mut self.scene.text, Face::SemiBold, 20.0, 64.0, HEAD / 2.0 + 7.0, TEXT, "Progress");
        self.hit(rect(0.0, 0.0, w, HEAD), Hit::Chrome);
        self.hit(rect(2.0, 6.0, 52.0, 52.0), Hit::Home);
    }
}
