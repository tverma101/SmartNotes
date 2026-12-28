//! A read-only side panel for one question: the printed question, the last
//! line read in its box, and, for a wrong step, the checker's hint with the
//! proved corrected step behind a button. It copies nothing from the note:
//! every frame reads the live texts and verdicts again, so it never shows a
//! stale reading, and writing in the box carries on while it is open.
use crate::app::{check_state, App, CheckState, Hit, Screen};
use crate::check::LineState;
use crate::draw::{rect, Face, Rect, Text};
use crate::icons::{icon, CLOSE};
use crate::model::State;
use crate::theme::*;

/// How wide the docked panel is on a wide screen.
pub(crate) const QUESTION_PANEL_W: f32 = 340.0;
/// Below this width the panel sits at the bottom instead of the side.
pub(crate) const PHONE_W: f32 = 640.0;
const PAD: f32 = 20.0;
/// Maths smaller than this is easier read as words.
const MIN_EM: f32 = 12.0;

/// The open panel's own choices. Everything it shows is read live.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct QPanel {
    pub q: usize,
    /// The corrected step the writer asked to see past the hint. The next
    /// mistake has another one, and waits behind the button again.
    pub shown: Option<String>,
    /// Scroll of the content, in points.
    pub y: f32,
}

/// One drawn row: typeset maths, or words at a size.
enum Row {
    Label(&'static str),
    Math(crate::mathtext::Layout, f32),
    Words(String, f32),
    Show,
}

impl Row {
    fn tall(&self) -> f32 {
        match self {
            Row::Label(_) => 34.0,
            Row::Math(lay, em) => (lay.ascent + lay.descent) * em + 10.0,
            Row::Words(_, size) => size + 6.0,
            Row::Show => 52.0,
        }
    }
}

/// `text` typeset to fit `room`, or as wrapped words when it can't be read
/// as maths at a readable size.
fn maths(text: &str, t: &Text, room: f32, em: f32) -> Vec<Row> {
    if let Some(lay) = crate::mathtext::layout(text, t) {
        let fit = (room / lay.width.max(0.1)).min(em);
        if fit >= MIN_EM {
            return vec![Row::Math(lay, fit)];
        }
    }
    t.wrap(Face::Regular, 16.0, text, room).into_iter().map(|line| Row::Words(line, 16.0)).collect()
}

fn words(text: &str, t: &Text, room: f32, size: f32) -> Vec<Row> {
    t.wrap(Face::Regular, size, text, room).into_iter().map(|line| Row::Words(line, size)).collect()
}

impl App {
    /// Shows the panel for one question.
    pub(crate) fn open_question_panel(&mut self, q: usize) {
        let alive = self.note().is_some_and(|n| n.questions.get(q).is_some_and(|x| x.alive));
        if alive {
            self.qpanel = Some(QPanel { q, shown: None, y: 0.0 });
            self.panel = false;
            self.dirty = true;
        }
    }

    /// Puts the panel away. Focus on its question stays where it was.
    pub(crate) fn close_question_panel(&mut self) {
        if self.qpanel.take().is_some() {
            self.qpanel_rect = rect(0.0, 0.0, 0.0, 0.0);
            self.dirty = true;
        }
    }

    /// The first wrong line of the question the panel shows.
    fn panel_mistake(&self, i: usize, q: usize) -> Option<usize> {
        self.notes[i].line_states().get(&q)?.iter().position(|st| matches!(st, LineState::Wrong { .. }))
    }

    /// Shows the corrected step behind the panel's button.
    pub(crate) fn show_corrected_step(&mut self) {
        let (Screen::Note(i), Some(q)) = (self.screen, self.shown_question_panel()) else { return };
        let Some(l) = self.panel_mistake(i, q) else { return };
        let step = self.cached_feedback(i, q, l).ghost_text.clone();
        if let Some(p) = &mut self.qpanel {
            p.shown = step;
            self.dirty = true;
        }
    }

    /// The question the panel is showing, if it is open.
    pub fn shown_question_panel(&self) -> Option<usize> {
        self.qpanel.as_ref().map(|p| p.q)
    }

    /// Where the panel sits: docked right on a wide screen, at the bottom
    /// of a narrow one, for content `tall` points high.
    fn qpanel_place(&self, tall: f32) -> Rect {
        let top = self.head();
        let floor = self.floor();
        if self.w < PHONE_W {
            let most = ((floor - top) * 0.45).max(160.0);
            let h = (tall + 2.0 * PAD).min(most);
            rect(8.0, floor - h - 8.0, self.w - 16.0, h)
        } else {
            rect(self.w - QUESTION_PANEL_W - 8.0, top + 8.0, QUESTION_PANEL_W, (floor - top - 16.0).max(160.0))
        }
    }

    /// Draws the open panel for note `i`, reading the note afresh. A
    /// question that has gone takes the panel with it.
    pub(crate) fn draw_question_panel(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let Some(panel) = self.qpanel.clone() else { return };
        let q = panel.q;
        let note = &self.notes[i];
        let Some(question) = note.questions.get(q).filter(|x| x.alive) else {
            self.qpanel = None;
            return;
        };
        let all: Vec<usize> = note.alive().filter(|&o| !note.questions[o].auto).collect();
        let title = match all.iter().position(|&o| o == q) {
            Some(k) => format!("Question {}", k + 1),
            None => "This page".to_string(),
        };
        let rows_now = note.row(q);
        let check = check_state(note, q, rows_now.as_deref(), self.reader_seen);
        let status = match check {
            CheckState::Proven => self.mark(State::Right),
            CheckState::Wrong => self.mark(State::Wrong),
            CheckState::DomainOnly => self.mark(State::DomainOnly),
            _ => IDLE,
        };
        let printed = if question.script.is_none() { note.premise_text(q).map(|s| s.trim().to_string()) } else { None };
        let texts = note.line_texts.get(&q).cloned().unwrap_or_default();
        let last = texts.iter().rev().find(|t| !t.trim().is_empty()).cloned();
        let feedback = self.panel_mistake(i, q).map(|l| self.cached_feedback(i, q, l).clone());

        let room = QUESTION_PANEL_W.min(self.w - 16.0) - 2.0 * PAD;
        let t = &self.scene.text;
        let mut rows: Vec<Row> = Vec::new();
        if let Some(printed) = printed.filter(|p| !p.is_empty()) {
            rows.push(Row::Label("Question"));
            rows.extend(maths(&printed, t, room, 22.0));
        }
        if let Some(last) = &last {
            rows.push(Row::Label("Your last line"));
            rows.extend(maths(last, t, room, 22.0));
        }
        if let Some(fb) = &feedback {
            rows.push(Row::Label("Hint"));
            rows.extend(words(&fb.message, t, room, 16.0));
            let behind = fb.ghost_text.as_deref().filter(|g| !g.trim().is_empty());
            match behind {
                Some(step) if panel.shown.as_deref() != Some(step) => rows.push(Row::Show),
                Some(step) => {
                    rows.push(Row::Label("Corrected step"));
                    rows.extend(maths(step, t, room, 22.0));
                    if let Some(answer) = fb.final_answer.as_deref().filter(|a| !a.trim().is_empty() && a.trim() != step.trim()) {
                        rows.push(Row::Label("Answer"));
                        rows.extend(maths(answer, t, room, 22.0));
                    }
                }
                None => {}
            }
        }
        if rows.is_empty() {
            rows.extend(words("Nothing read in this box yet.", t, room, 16.0));
        }
        let head_h = 86.0;
        let content: f32 = rows.iter().map(Row::tall).sum();
        let b = self.qpanel_place(head_h + content);
        self.qpanel_rect = b;
        let view = (b.h - head_h - PAD).max(40.0);
        self.qpanel_max = (content - view).max(0.0);
        let scroll = panel.y.clamp(0.0, self.qpanel_max);

        // Card, title and close.
        self.hit(b, Hit::Chrome);
        let l = &mut self.scene.ui;
        l.raised(b, 18.0, CARD);
        l.text(&mut self.scene.text, Face::SemiBold, 19.0, b.x + PAD, b.y + 36.0, TEXT, &title);
        let close = rect(b.right() - 52.0, b.y + 8.0, 44.0, 44.0);
        icon(l, CLOSE, close.x + 22.0, close.y + 22.0, 0.75, TEXT);
        // Status, shaped as well as coloured.
        l.round(rect(b.x + PAD, b.y + 56.0, 11.0, 11.0), 3.0, 0.0, status, status);
        l.text(&mut self.scene.text, Face::Regular, 15.0, b.x + PAD + 20.0, b.y + 66.0, SOFT, check.words());
        let mut hits = vec![(close, Hit::QuestionPanelClose)];

        // Content, clipped to the card by skipping rows that fall outside.
        let top = b.y + head_h;
        let bottom = b.bottom() - PAD / 2.0;
        let mut y = top - scroll;
        for row in &rows {
            let tall = row.tall();
            if y >= top - 1.0 && y + tall <= bottom + 1.0 {
                let l = &mut self.scene.ui;
                match row {
                    Row::Label(label) => {
                        l.text(&mut self.scene.text, Face::SemiBold, 14.0, b.x + PAD, y + 24.0, SOFT, label);
                    }
                    Row::Math(lay, em) => {
                        crate::mathtext::draw(l, &mut self.scene.text, lay, *em, b.x + PAD, y + lay.ascent * em + 4.0, TEXT);
                    }
                    Row::Words(line, size) => {
                        l.text(&mut self.scene.text, Face::Regular, *size, b.x + PAD, y + size, TEXT, line.trim_end());
                    }
                    Row::Show => {
                        let r = rect(b.x + PAD, y + 6.0, 220.0f32.min(b.w - 2.0 * PAD), 40.0);
                        l.round(r, 10.0, 1.5, CARD, SOFT);
                        l.text_mid(&mut self.scene.text, Face::SemiBold, 15.0, r.x + r.w / 2.0, r.y + 26.0, TEXT, "Show the corrected step");
                        hits.push((r, Hit::QuestionPanelShow));
                    }
                }
            }
            y += tall;
        }
        for (r, h) in hits {
            self.hit(r, h);
        }
    }
}
