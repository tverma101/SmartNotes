//! The SmartNotes AI page: what checking looks like, and what's still to come.
use crate::app::*;
use crate::demo;
use crate::draw::{rect, Face, Rect, EDGE};
use crate::hand;
use crate::icons::*;
use crate::model::{Nib, Point, State};
use crate::paper::{bar_width, ribbon};
use crate::settings::{line, Column, End, Line, Set};
use crate::theme::*;

impl App {
    /// The colour for a result.
    pub(crate) fn mark(&self, s: State) -> Rgba {
        match s {
            State::Unread => IDLE,
            State::Reading => COBALT,
            State::DomainOnly => YELLOW,
            State::Right if self.shelf.prefs.safe => rgb(0x1769c9),
            State::Wrong if self.shelf.prefs.safe => rgb(0xd86a00),
            State::Right => OK,
            State::Wrong => BAD,
        }
    }

    /// Opens the sample note and plays it.
    pub(crate) fn play_demo(&mut self) {
        let old = self.notes.iter().position(|n| n.demo && n.questions.len() == 3 && n.trashed.is_none() && !n.locked);
        let i = old.unwrap_or_else(|| {
            let id = self.new_id();
            let now = crate::store::now();
            let mut note = demo::equations();
            (note.id, note.edited, note.made) = (id, now, now);
            self.notes.push(note);
            self.notes.len() - 1
        });
        self.touch(i);
        self.open(i);
        self.replay();
    }

    pub(crate) fn draw_ai(&mut self, c: &mut Column) {
        self.draw_hero(c);
        self.draw_reader(c);
        let p = &self.shelf.prefs;
        let (answers, bar) = (p.answers, p.bar);
        let a = |on: bool, name: &'static str| (name, Hit::Set(Set::Answers(on)), answers == on);
        let b = |k: u8, name: &'static str| (name, Hit::Set(Set::Bar(k)), bar == k);
        self.group(
            c,
            "Marks",
            vec![
                line("On a wrong line", "Tap the mark to see it", End::Pick(vec![a(false, "Give a hint"), a(true, "Show the answer")])),
                line("Diamond mark", "True wherever both sides are defined", End::Word("yellow".into())),
                line("Mark size", "", End::Pick(vec![b(0, "Thin"), b(1, "Medium"), b(2, "Thick")])),
                line("Blue and orange marks", "Easier to tell apart than green and red", End::Switch(Set::Safe)),
                line("Pop when solved", "A finished question stands out", End::Switch(Set::Party)),
            ],
        );
        self.group(c, "Worksheets", vec![
            line("Box the questions", "When a PDF or photo comes in", End::Switch(Set::Find)),
            line("Room to work", "Blank working space under each question", End::Switch(Set::Room)),
        ]);
        self.group(c, "Typing", vec![line("Work out sums", "Type 12 × 4 = in a text box", End::Switch(Set::Sums))]);
        self.group(c, "Progress", vec![line("Keep a progress history", "Counted on this tablet and kept in your backups", End::Switch(Set::Progress))]);
        self.draw_questions(c);
        // Online explaining is opt-in and bring-your-own-key: core holds the
        // address and model here, the shell holds the key in its secure
        // store. Nothing is sent until the writer taps Explain on a step the
        // checker has already proved wrong, and checks the consent card.
        let shown = self.explainer_preset_shown();
        let presets = crate::explainer::FREE_PRESETS
            .iter()
            .enumerate()
            .map(|(k, p)| (p.name, Hit::ExplainerPreset(k as u8), shown == Some(k)))
            .collect();
        let mut rows = vec![
            line("Free provider", "Fills the address and model; add your own free key", End::Pick(presets)),
            line("Provider address", &self.explain_endpoint_word(), End::Go(Hit::ExplainerEndpoint)),
            line("Model", &self.explain_model_word(), End::Go(Hit::ExplainerModel)),
            line("API key", &self.explain_key_word(), End::Go(Hit::ExplainerKey)),
            line("Save explainer settings", "The key is kept in this device's secure store", End::Go(Hit::ExplainerSaveSettings)),
        ];
        if self.explainer.key_saved || !self.explain_key.is_empty() {
            // Removing the saved key turns online explaining off unless a
            // key from the environment still applies; say which is true.
            let sub = if self.explainer.key_from_environment {
                "Saved key removed; the environment key still applies"
            } else {
                "Online explanations turn off until a new key is saved"
            };
            rows.push(line("Remove saved key", sub, End::Go(Hit::ExplainerRemoveKey)));
        }
        self.group(c, "Online explanations", rows);
        if !self.explainer_error.is_empty() {
            let error = self.explainer_error.clone();
            self.note_under(c, &error);
        }
        self.note_under(
            c,
            "On a proven-wrong step, tap Send on the consent card to request an explanation. Reading and checking stay offline, and the reply never changes a mark.",
        );
        if self.explainer.key_from_environment {
            self.note_under(
                c,
                "A key from the environment is used for the address above as-is. Saving or removing here never saves or removes that key.",
            );
        }
        self.group(
            c,
            "Coming later",
            vec![line("Search handwriting", "Find a word you wrote by hand", End::Soon)],
        );
        self.note_under(c, "A line the checker can't decide stays grey.");
    }

    /// Whether handwriting gets read here, and the switch for it. A shell
    /// that can't download a reader offers no download or delete row: what
    /// it came with is all there is.
    fn draw_reader(&mut self, c: &mut Column) {
        if self.can.reader_download {
            return self.draw_reader_download(c);
        }
        const NAME: &str = "Read my handwriting";
        const WARN: &str = "Stays on this device. It can misread a line.";
        let rows = match self.reader_download {
            ReaderDownload::Ready => vec![
                line(NAME, WARN, End::Word("On".into())),
                line("Turn off reading", "Written lines stay grey. Typed lines are still checked.", End::Go(Hit::ReaderDisable)),
            ],
            ReaderDownload::Disabled => vec![
                line(NAME, "Written lines stay grey. Typed lines are still checked.", End::Word("Off".into())),
                line("Turn on reading", WARN, End::Go(Hit::ReaderEnable)),
            ],
            _ => vec![line(NAME, "This copy has no reader. Written lines stay grey; typed lines are still checked.", End::Word("Not included".into()))],
        };
        self.group(c, "Handwriting reading", rows);
        if let Some(note) = self.reader_note.clone() {
            self.note_under(c, &note);
        }
    }

    /// The opt-in handwriting reader: off until downloaded, then ready,
    /// downloading, failed or deleted, all from this one page. Nothing
    /// but the download touches the network, and reading itself stays
    /// on the device.
    fn draw_reader_download(&mut self, c: &mut Column) {
        const NAME: &str = "Handwriting reading (experimental)";
        const WARN: &str = "Experimental: it can misread lines. Typed checking still works.";
        let mut rows = Vec::new();
        match &self.reader_download {
            ReaderDownload::Off => {
                rows.push(line(NAME, WARN, End::Word("Off".into())));
                rows.push(line(
                    "Download reader",
                    "Once, then reading stays on this device. Ink never leaves the device.",
                    End::Go(Hit::ReaderDownload),
                ));
            }
            ReaderDownload::Downloading(percent) => {
                rows.push(line(NAME, WARN, End::Word(format!("Downloading {percent}%"))));
                rows.push(line("Cancel download", "Nothing partial is installed.", End::Go(Hit::ReaderDownloadCancel)));
            }
            ReaderDownload::Ready => {
                rows.push(line(NAME, WARN, End::Word("Ready".into())));
                rows.push(line("Download again", "Replace the installed reader.", End::Go(Hit::ReaderDownload)));
                rows.push(line("Turn off reading", "Lines stay grey. The download is kept.", End::Go(Hit::ReaderDisable)));
                rows.push(line("Delete reader", "Frees the space. You can download it again.", End::Go(Hit::Sure(Sure::DeleteReader))));
            }
            ReaderDownload::Disabled => {
                rows.push(line(NAME, WARN, End::Word("Off".into())));
                rows.push(line("Turn on reading", "Uses the reader already downloaded.", End::Go(Hit::ReaderEnable)));
                rows.push(line("Delete reader", "Frees the space. You can download it again.", End::Go(Hit::Sure(Sure::DeleteReader))));
            }
            ReaderDownload::Failed(message) => {
                rows.push(line(NAME, WARN, End::Word("Failed".into())));
                rows.push(line("Download again", message, End::Go(Hit::ReaderDownload)));
            }
        }
        self.group(c, "Handwriting reading", rows);
        if let Some(note) = self.reader_note.clone() {
            self.note_under(c, &note);
        }
    }

    /// What checking looks like, with the marks as they're set.
    fn draw_hero(&mut self, c: &mut Column) {
        let two = c.w >= 560.0;
        let h = 356.0;
        let r = rect(c.x, c.y, c.w, h);
        let how = match self.reader_download {
            _ if self.reader_active() => "Write math on any blank page, or box a question to check steps.",
            ReaderDownload::Disabled => "Box a question and type your steps. Reading handwriting is off.",
            _ => "Box a question and type your steps in it.",
        };
        let l = &mut self.scene.ui;
        l.block(r, 20.0);
        l.card(r, 20.0);
        let t = &mut self.scene.text;
        l.text(t, Face::SemiBold, 24.0, r.x + 24.0, r.y + 46.0, TEXT, "Checks your math as you write");
        l.text(t, Face::Regular, 16.0, r.x + 24.0, r.y + 72.0, SOFT, how);

        // A strip of page with a question or two on it.
        let page = rect(r.x + EDGE, r.y + 94.0, r.w - 2.0 * EDGE, 186.0);
        l.fill(page, PAPER);
        l.pattern(page, crate::draw::Pattern::Dots, 22.0, 0.9, rgb(0xd5dcd6));
        l.fill(rect(page.x, page.y, page.w, 1.0), LINE);
        l.fill(rect(page.x, page.bottom(), page.w, 1.0), LINE);
        let half = if two { (page.w - 84.0) / 2.0 } else { page.w - 48.0 };
        let said = if self.shelf.prefs.answers { "It should be 2x + 6 = 14." } else { "Look again at 2(x + 3)." };
        self.draw_sample(rect(page.x + 32.0, page.y + 20.0, half.min(300.0), 144.0), "1", &[("2(x+3)=14", State::Right), ("2x+3=14", State::Wrong)], said);
        if two {
            self.draw_sample(rect(page.x + 52.0 + half, page.y + 20.0, half.min(300.0), 138.0), "2", &[("x+5=9", State::Right), ("x=4", State::Right)], "");
        }
        let b = rect(r.x + 20.0, r.bottom() - 62.0, 192.0, 48.0);
        let l = &mut self.scene.ui;
        l.chosen(b, 14.0);
        icon(l, PLAY, b.x + 28.0, b.y + 24.0, 0.8, CARD);
        l.text(&mut self.scene.text, Face::SemiBold, 17.0, b.x + 50.0, b.y + 30.0, CARD, "Play the demo");
        self.hit(b, Hit::PlayDemo);
        c.y = r.bottom() + 36.0;
    }

    /// One boxed question.
    fn draw_sample(&mut self, f: Rect, number: &str, lines: &[(&str, State)], said: &str) {
        let solved = lines.iter().all(|l| l.1 == State::Right);
        let colors: Vec<Rgba> = lines.iter().map(|l| self.mark(l.1)).collect();
        let (party, bar) = (self.shelf.prefs.party, bar_width(self.shelf.prefs.bar));
        let l = &mut self.scene.ui;
        if solved && party {
            let o = 9.0;
            l.frame(rect(f.x + o, f.y + o, f.w, f.h), EDGE, INK, INK);
            l.frame(f, EDGE, PAPER, INK);
        } else {
            l.frame(f, EDGE, alpha(PAPER, 0.0), INK);
        }
        let step = 46.0;
        for (i, (work, state)) in lines.iter().enumerate() {
            let y = f.y + 62.0 + i as f32 * step;
            for (_, strokes) in hand::write(work, f.x + 58.0, y, 23.0, 11 + i as u32) {
                for s in strokes {
                    let s: Vec<Point> = s.into_iter().map(|p| Point { r: p.r * 0.72, ..p }).collect();
                    ribbon(l, &s, Nib::Ball, 0.0, INK);
                }
            }
            let (top, end) = (if i == 0 { f.y } else { y - 34.0 }, y + step - 34.0);
            let c = colors[i];
            if *state == State::Wrong {
                let x = f.x - 11.0;
                l.fill(rect(x, top, 13.0, end - top), PAPER);
                l.fill(rect(x, top, bar, end - top), c);
                l.fill(rect(x, top, 13.0, bar.min(4.0)), c);
                l.fill(rect(x, end - bar.min(4.0), 13.0, bar.min(4.0)), c);
            } else {
                l.fill(rect(f.x, top, bar, end - top), c);
            }
        }
        let tab = if solved { colors[0] } else { INK };
        if solved {
            l.frame(f, bar.min(4.0), alpha(PAPER, 0.0), tab);
        }
        let t = rect(f.x, f.y, 38.0, 28.0);
        l.fill(t, tab);
        l.text_mid(&mut self.scene.text, Face::SemiBold, 15.0, t.x + 19.0, t.y + 20.0, PAPER, number);
        if !said.is_empty() {
            l.text(&mut self.scene.text, Face::Regular, 15.0, f.x + 58.0, f.bottom() - 10.0, PLUM, said);
        }
    }

    /// Every boxed question, the ones needing a look first.
    fn draw_questions(&mut self, c: &mut Column) {
        let mut all: Vec<(usize, usize, State)> = Vec::new();
        for (i, n) in self.notes.iter().enumerate().filter(|(_, n)| n.trashed.is_none() && !n.locked) {
            all.extend(
                n.alive()
                    .filter(|&q| !n.questions[q].auto)
                    .map(|q| (i, q, n.state(q))),
            );
        }
        let count = |s: State| all.iter().filter(|q| q.2 == s).count();
        let (solved, wrong) = (count(State::Right), count(State::Wrong));
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.0, c.x + 4.0, c.y + 18.0, SOFT, "Your questions");
        c.y += 32.0;
        if all.is_empty() {
            let tip = line("None yet", "In a note, tap the box tool and drag around a question", End::Word(String::new()));
            return self.group(c, "", vec![tip]);
        }
        let w = (c.w - 24.0) / 3.0;
        let tiles = [(all.len(), "Boxed", TEXT), (solved, "Solved", self.mark(State::Right)), (wrong, "To fix", self.mark(State::Wrong))];
        for (i, (n, name, color)) in tiles.into_iter().enumerate() {
            let r = rect(c.x + i as f32 * (w + 12.0), c.y, w, 88.0);
            let l = &mut self.scene.ui;
            l.card(r, 16.0);
            l.text(&mut self.scene.text, Face::SemiBold, 34.0, r.x + 20.0, r.y + 46.0, color, &n.to_string());
            l.text(&mut self.scene.text, Face::Regular, 15.0, r.x + 20.0, r.y + 71.0, SOFT, name);
        }
        c.y += 100.0;
        // Solved ones need nothing more.
        let rank = |s: State| match s {
            State::Wrong => 0,
            State::Reading | State::DomainOnly => 1,
            State::Unread => 2,
            State::Right => 3,
        };
        all.sort_by_key(|q| rank(q.2));
        let lines: Vec<Line> = all
            .iter()
            .filter(|q| q.2 != State::Right)
            .take(5)
            .map(|&(i, q, s)| {
                let n = &self.notes[i];
                let sub = match s {
                    State::Wrong => "Has a mistake",
                    State::Reading => "Started",
                    State::DomainOnly => "True where both sides are defined",
                    _ => "Not checked",
                };
                Line { dot: Some(self.mark(s)), ..line(&format!("{}, question {}", n.name, n.number(q)), sub, End::Go(Hit::GoQuestion(i, q))) }
            })
            .collect();
        if lines.is_empty() {
            c.y += 16.0;
        } else {
            self.group(c, "", lines);
        }
    }
}
