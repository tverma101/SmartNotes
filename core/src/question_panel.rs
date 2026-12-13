//! A read-only side panel for one worksheet question: the printed
//! question, the last line read in its box, and the corrected step the
//! checker proved, all typeset. It copies nothing from the note; every
//! frame re-reads the live texts and verdicts, so it can never show a
//! stale reading. Writing in the box carries on while it is open.
use crate::app::{check_state, App, CheckState, Hit};
use crate::check::LineState;
use crate::draw::{rect, Face, Layer, Rect, Text};
use crate::icons::{icon, CLOSE, NEXT, PREV};
use crate::mathtext::Mark;
use crate::paper::{answer_layouts, AnswerRow};
use crate::model::{page_at, page_rect, row_label, RowLabel, State};
use crate::theme::{dark, mix, rgb, stand_out, Rgba};
use std::ops::Range;

/// How wide the docked panel is on a wide screen.
pub(crate) const QUESTION_PANEL_W: f32 = 320.0;
/// Below this width the panel sits at the bottom instead of the side.
pub(crate) const PHONE_W: f32 = 640.0;

/// Maths smaller than this is easier read as words.
const MIN_EM: f32 = 12.0;
/// Title row plus status row, always on show above the scrolling part.
const FIXED_TOP: f32 = 88.0;
/// The previous/next row, or just the bottom padding when there is one
/// question.
const FOOTER_H: f32 = 56.0;
const PAD: f32 = 18.0;

/// The open panel's own state. Everything it shows is read live from the
/// note each frame, so only these choices are kept.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct QPanel {
    pub q: usize,
    /// The writer asked to see the corrected step past the hint.
    pub shown: bool,
    /// Scroll of the middle part, in points.
    pub y: f32,
}

/// One row of the panel's middle.
enum Row {
    /// Typeset maths: its layout, size, indent and coloured part.
    Math { row: AnswerRow, em: f32, mark: Option<Mark> },
    /// Words at a size.
    Words(String, f32),
}

impl Row {
    fn tall(&self) -> f32 {
        match self {
            Row::Math { row, em, .. } => (row.lay.ascent + row.lay.descent) * em + 9.0,
            Row::Words(_, size) => size + 5.5,
        }
    }
}

fn byte_to_char(s: &str, b: usize) -> usize {
    s.char_indices().take_while(|(at, _)| *at < b).count()
}

/// `text` wrapped as words, with the transcript's spellings as signs.
fn words(text: &str, t: &Text, max_w: f32, size: f32) -> Vec<Row> {
    let text = [("sqrt(", "√("), ("!=", "≠"), ("<=", "≤"), (">=", "≥"), ("->", "→")].iter().fold(text.to_string(), |s, (from, to)| s.replace(from, to));
    t.wrap(Face::Regular, size, &text, max_w).into_iter().map(|line| Row::Words(line, size)).collect()
}

/// `text` typeset at `em` in `max_w` points, over more rows when it is
/// long, or as plain words when it can't be read as maths at that width.
/// `mark` is the part of the text with a colour of its own.
fn maths(text: &str, t: &Text, max_w: f32, em: f32, mark: Option<(Range<usize>, Rgba)>) -> Vec<Row> {
    let mark = mark.filter(|(r, _)| r.start < r.end).map(|(chars, color)| Mark { chars, color });
    // A sentence with maths in it wraps between words, not at a sign.
    let sentence = text.split_whitespace().filter(|w| w.len() > 2 && w.chars().all(char::is_alphabetic)).count() > 1;
    match answer_layouts(text, t, em, max_w) {
        Some((rows, em)) if em >= MIN_EM && (rows.len() == 1 || !sentence) => rows.into_iter().map(|row| Row::Math { row, em, mark: mark.clone() }).collect(),
        _ => words(text, t, max_w, 16.0),
    }
}

/// The printed question's text: the accepted premise when there is one,
/// else the printed rows inside the frame. None for a photo page, where
/// the panel must not guess.
fn printed_text(note: &crate::model::Note, q: usize) -> Option<String> {
    let question = note.questions.get(q)?;
    if question.script.is_some() {
        return None;
    }
    if let Some(p) = note.valid_premise(q) {
        let text = p.text.trim().to_string();
        if !text.is_empty() {
            return Some(text);
        }
    }
    let page = page_at(question.frame.y);
    let layer = note.pages.get(page).and_then(|p| p.text.as_ref())?;
    let pr = page_rect(page);
    let f = question.frame;
    let mut out = String::new();
    for span in &layer.spans {
        let abs = rect(pr.x + span.region.x, pr.y + span.region.y, span.region.w, span.region.h);
        let inside = abs.x >= f.x - 0.05
            && abs.y >= f.y - 0.05
            && abs.right() <= f.right() + 0.05
            && abs.bottom() <= f.bottom() + 0.05;
        if !inside || row_label(&span.text) != RowLabel::Other {
            continue;
        }
        let text = span.text.trim();
        if text.is_empty() {
            continue;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(text);
    }
    if out.is_empty() { None } else { Some(out) }
}

/// Status in words, with the checker's own verdicts kept exact. The
/// writer's done mark is shown separately and never as a verdict.
fn panel_status(check: CheckState) -> &'static str {
    match check {
        CheckState::Proven => "Right",
        CheckState::Wrong => "Wrong",
        CheckState::DomainOnly => "True where both sides are defined",
        CheckState::Uncertain => "Unsure",
        CheckState::Context => "Only the starting line",
        CheckState::Pending => "Not read yet",
        CheckState::Unavailable => "Checking unavailable",
        CheckState::NotStarted => "Nothing written yet",
    }
}

/// The status mark's shape, so the verdict is never colour alone.
fn status_icon(l: &mut Layer, check: CheckState, cx: f32, cy: f32, color: Rgba) {
    match check {
        CheckState::Proven => {
            l.path(&[[cx - 6.0, cy + 0.5], [cx - 2.0, cy + 4.5], [cx + 6.0, cy - 5.0]], 2.4, color);
        }
        CheckState::Wrong => {
            l.line(cx - 5.0, cy - 5.0, cx + 5.0, cy + 5.0, 2.4, color);
            l.line(cx + 5.0, cy - 5.0, cx - 5.0, cy + 5.0, 2.4, color);
        }
        CheckState::DomainOnly => {
            l.path(&[[cx, cy - 7.0], [cx + 7.0, cy], [cx, cy + 7.0], [cx - 7.0, cy], [cx, cy - 7.0]], 2.0, color);
        }
        CheckState::Uncertain | CheckState::Context => {
            l.line(cx - 6.0, cy, cx + 6.0, cy, 2.6, color);
        }
        CheckState::Pending => {
            for dx in [-5.5, 0.0, 5.5] {
                l.round(rect(cx + dx - 1.8, cy - 1.8, 3.6, 3.6), 1.8, 0.0, color, color);
            }
        }
        CheckState::Unavailable => {
            l.round(rect(cx - 7.0, cy - 7.0, 14.0, 14.0), 7.0, 1.8, crate::theme::alpha(color, 0.0), color);
            l.line(cx - 5.0, cy + 5.0, cx + 5.0, cy - 5.0, 2.0, color);
        }
        CheckState::NotStarted => {
            l.round(rect(cx - 7.0, cy - 7.0, 14.0, 14.0), 7.0, 1.8, crate::theme::alpha(color, 0.0), color);
        }
    }
}

impl App {
    /// Show the panel for one question, docked right. Focus framing
    /// keeps the question in the space the dock leaves, whichever side
    /// it started on. The page panel makes way for it.
    pub(crate) fn open_question_panel(&mut self, q: usize) {
        let alive = self.note().is_some_and(|n| n.questions.get(q).is_some_and(|x| x.alive));
        if !alive {
            return;
        }
        self.panel = false;
        self.qpanel = Some(QPanel { q, shown: false, y: 0.0 });
        self.qpanel_open.go(1.0, self.now, 0.25);
        self.dirty = true;
    }

    /// Slide the panel away. Focus on its question stays where it was.
    pub(crate) fn close_question_panel(&mut self) {
        if self.qpanel.is_some() {
            self.qpanel_open.go(0.0, self.now, 0.25);
            self.dirty = true;
        }
    }

    /// The panel's previous and next controls: focus and panel move to
    /// the neighbouring question together, stopping at the ends like
    /// the stepper.
    pub(crate) fn question_panel_step(&mut self, next: bool) {
        let Some(p) = &self.qpanel else { return };
        let Some(n) = self.note() else { return };
        let all: Vec<usize> = n.alive().collect();
        let Some(k) = all.iter().position(|&o| o == p.q) else { return };
        let Some(&to) = (if next { all.get(k + 1) } else { k.checked_sub(1).and_then(|k| all.get(k)) }) else {
            return;
        };
        if let Some(p) = &mut self.qpanel {
            p.q = to;
            p.shown = false;
            p.y = 0.0;
        }
        self.look_at(Some(to));
        self.dirty = true;
    }

    /// The question panel's question.
    pub fn shown_question_panel(&self) -> Option<usize> {
        self.qpanel.as_ref().map(|p| p.q)
    }

    /// Whether the panel docks at the bottom (phone width) rather than
    /// the side.
    pub(crate) fn qpanel_bottom(&self) -> bool {
        self.w < PHONE_W
    }

    /// What the open panel takes from the right and from the bottom of the
    /// window, so a question can be framed in what is left.
    pub(crate) fn question_panel_takes(&self) -> (f32, f32) {
        match &self.qpanel {
            None => (0.0, 0.0),
            Some(_) if self.qpanel_bottom() => (0.0, self.qpanel_most()),
            Some(_) => (QUESTION_PANEL_W, 0.0),
        }
    }

    /// The tallest the panel gets at the bottom of a phone: short enough
    /// to leave the question on show above it.
    fn qpanel_most(&self) -> f32 {
        ((self.h - self.head() - self.foot()) * 0.45).max(FIXED_TOP + FOOTER_H + 60.0)
    }

    /// The settled panel rect for content of `tall`, before the slide.
    fn qpanel_settled(&self, content_tall: f32, footer_h: f32) -> Rect {
        if self.qpanel_bottom() {
            let top = self.head();
            let avail = (self.floor() - top - 8.0).max(220.0);
            let h = (FIXED_TOP + footer_h + content_tall.max(60.0)).min(self.qpanel_most()).min(avail).min((self.h - top - 8.0).max(120.0));
            let y = (self.floor() - h).max(top + 8.0);
            rect(8.0, y, self.w - 16.0, (self.floor() - y).max(120.0))
        } else {
            rect(self.w - QUESTION_PANEL_W, self.head(), QUESTION_PANEL_W, self.h - self.head())
        }
    }
}

/// One block of the scrolling middle: an optional label, its rows, and
/// whether a Show answer button follows.
struct Section {
    label: Option<&'static str>,
    rows: Vec<Row>,
    show: bool,
}

impl App {
    /// Draws the panel for its question, reading the note afresh. A
    /// question that has gone takes the panel with it.
    pub(crate) fn draw_question_panel(&mut self, id: usize) {
        let Some(panel) = self.qpanel.clone() else { return };
        let open = self.qpanel_open.now(self.now);
        if open <= 0.001 {
            return;
        }
        let q = panel.q;
        // Everything shown is gathered owned, so the draw below never
        // holds the note borrowed.
        let (paper, number, total, has_prev, has_next, check, done, script, printed, texts, states) = {
            let Some(n) = self.note() else {
                self.qpanel = None;
                return;
            };
            let Some(question) = n.questions.get(q).filter(|x| x.alive) else {
                self.qpanel = None;
                self.qpanel_tall = 0.0;
                return;
            };
            let all: Vec<usize> = n.alive().collect();
            let at = all.iter().position(|&o| o == q).unwrap_or(0);
            let script = question.script.as_ref().map(|s| (s.hint.clone(), s.answer.clone()));
            (
                n.paper_at(question.frame.y),
                n.number(q),
                all.len(),
                at > 0,
                at + 1 < all.len(),
                check_state(n, q, None, self.reader_seen),
                n.completed(q),
                script,
                printed_text(n, q),
                n.line_texts.get(&q).cloned().unwrap_or_default(),
                n.line_states().get(&q).cloned().unwrap_or_default(),
            )
        };
        let revealed = self.shelf.prefs.answers || panel.shown;
        let last = texts.iter().rposition(|t| !t.trim().is_empty());
        let last_wrong = |l: usize| matches!(states.get(l), Some(LineState::Wrong { .. }));
        // The corrected step: the last line's own when it has one, else
        // the first wrong line's, which is where the fix belongs.
        let mut corr: Option<(usize, std::rc::Rc<crate::insight::Correction>)> = None;
        if script.is_none() {
            if let Some(l) = last {
                corr = self.line_correction(id, q, None, l).map(|c| (l, c));
            }
            if corr.is_none() {
                for l in 0..texts.len().min(states.len()) {
                    if let Some(c) = self.line_correction(id, q, None, l) {
                        corr = Some((l, c));
                        break;
                    }
                }
            }
        }
        let green = self.mark_on(State::Right, paper);
        let bad = self.mark_on(State::Wrong, paper);
        let wrong_mark = match (&corr, last) {
            (Some((l, c)), Some(last)) if *l == last && c.sure && last_wrong(last) => {
                let text = &texts[last];
                Some((byte_to_char(text, c.wrong.start)..byte_to_char(text, c.wrong.end), bad))
            }
            _ => None,
        };
        let panel_w = if self.qpanel_bottom() { self.w - 16.0 } else { QUESTION_PANEL_W };
        let inner_w = panel_w - 2.0 * PAD;
        let mut sections: Vec<Section> = Vec::new();
        // At the bottom of a phone the page itself shows the question.
        if let Some(text) = printed.as_ref().filter(|_| !self.qpanel_bottom()) {
            sections.push(Section { label: None, rows: maths(text, &self.scene.text, inner_w, 18.0, None), show: false });
        }
        if let Some(l) = last {
            sections.push(Section { label: Some("Your answer"), rows: maths(&texts[l], &self.scene.text, inner_w, 20.0, wrong_mark), show: false });
        }
        if let Some((l, c)) = &corr {
            if revealed {
                let mark = (byte_to_char(&c.line, c.right.start)..byte_to_char(&c.line, c.right.end), green);
                sections.push(Section { label: Some("Corrected step"), rows: maths(&c.line, &self.scene.text, inner_w, 20.0, Some(mark)), show: false });
            } else {
                let hint = self
                    .located_hint_text(id, q, *l)
                    .filter(|s| !s.trim().is_empty())
                    .or_else(|| {
                        let m = self.live_message(id, q, *l).0;
                        (!m.trim().is_empty()).then_some(m)
                    });
                let rows = hint
                    .map(|h| words(&h, &self.scene.text, inner_w, 15.5))
                    .unwrap_or_default();
                sections.push(Section { label: None, rows, show: true });
            }
        } else if let Some((hint, answer)) = &script {
            if check == CheckState::Wrong {
                if revealed {
                    sections.push(Section { label: Some("Corrected step"), rows: maths(answer, &self.scene.text, inner_w, 20.0, None), show: false });
                } else {
                    sections.push(Section { label: None, rows: words(hint, &self.scene.text, inner_w, 15.5), show: true });
                }
            }
        }
        // The drawing starts a pad below the middle's top; that pad is
        // part of the scrollable content or the last row never shows.
        let mut content_tall = 12.0f32;
        for (i, s) in sections.iter().enumerate() {
            if i > 0 {
                content_tall += 18.0;
            }
            if s.label.is_some() {
                content_tall += 24.0;
            }
            for row in &s.rows {
                content_tall += row.tall() + 2.0;
            }
            if s.show {
                content_tall += 62.0;
            }
        }
        let footer_h = if total > 1 { FOOTER_H } else { 12.0 };
        let settled = self.qpanel_settled(content_tall, footer_h);
        self.qpanel_rect = settled;
        self.qpanel_tall = settled.h;
        let mid_top = settled.y + FIXED_TOP;
        let mid_bottom = settled.bottom() - footer_h;
        let max_scroll = (content_tall - (mid_bottom - mid_top).max(0.0)).max(0.0);
        self.qpanel_max = max_scroll;
        let scroll = panel.y.clamp(0.0, max_scroll);
        if scroll != panel.y {
            if let Some(p) = &mut self.qpanel {
                p.y = scroll;
            }
        }
        let mut r = settled;
        let slide = 1.0 - open;
        if self.qpanel_bottom() {
            r.y += slide * (settled.h + 16.0);
        } else {
            r.x += slide * QUESTION_PANEL_W;
        }
        let hits_on = open > 0.5;
        // Paper colours, kept off the exact constants the dark theme
        // dims, so the panel reads the same in either theme.
        let ink_c = if dark(paper) { rgb(0xf2f5f3) } else { rgb(0x0e1210) };
        let soft_c = stand_out(mix(ink_c, paper, 0.72), &[paper], 4.2);
        let border_c = mix(ink_c, paper, 0.78);
        let fill_btn = mix(ink_c, paper, 0.90);
        let status_c = match check {
            CheckState::Proven => green,
            CheckState::Wrong => bad,
            CheckState::DomainOnly => self.mark_on(State::DomainOnly, paper),
            _ => soft_c,
        };
        if self.qpanel_bottom() {
            self.scene.ui.round(r, 16.0, 1.5, paper, border_c);
        } else {
            self.scene.ui.fill(r, paper);
            self.scene.ui.line(r.x + 0.75, r.y, r.x + 0.75, r.bottom(), 1.5, border_c);
        }
        if hits_on {
            self.hit(r, Hit::Chrome);
        }
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 19.0, r.x + PAD, r.y + 30.0, ink_c, &format!("Question {number}"));
        let close_r = rect(r.right() - 52.0, r.y + 4.0, 44.0, 44.0);
        icon(&mut self.scene.ui, CLOSE, close_r.x + 22.0, close_r.y + 22.0, 0.85, ink_c);
        if hits_on {
            self.hit(close_r, Hit::QuestionPanelClose);
        }
        self.scene.ui.line(r.x + PAD, r.y + 46.0, r.right() - PAD, r.y + 46.0, 1.0, border_c);
        status_icon(&mut self.scene.ui, check, r.x + PAD + 9.0, r.y + 66.0, status_c);
        // The done chip shares the status row only when the words fit
        // beside it; longer verdicts end in an ellipsis, never under it.
        let status = panel_status(check);
        let status_x = r.x + PAD + 26.0;
        let status_max = if done {
            let chip_w = self.scene.text.width(Face::SemiBold, 13.5, "Done") + 28.0;
            (r.right() - PAD - chip_w - 10.0 - status_x).max(40.0)
        } else {
            r.right() - PAD - status_x
        };
        let mut shown_status = status.to_string();
        while shown_status.chars().count() > 1 && self.scene.text.width(Face::SemiBold, 15.5, &shown_status) > status_max {
            // Drop the last real character, keeping the ellipsis last.
            let cut = shown_status.char_indices().nth(shown_status.chars().count() - 2).map(|(i, _)| i).unwrap_or(0);
            shown_status.truncate(cut);
            shown_status.push('…');
        }
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.5, status_x, r.y + 71.0, status_c, &shown_status);
        if done {
            let label = "Done";
            let w = self.scene.text.width(Face::SemiBold, 13.5, label) + 28.0;
            let chip = rect(r.right() - PAD - w, r.y + 50.0, w, 32.0);
            self.scene.ui.round(chip, 16.0, 1.5, paper, soft_c);
            self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 13.5, chip.x + 14.0, chip.y + 21.0, soft_c, label);
        }
        // The scrolling middle. Rows outside it are not drawn, which is
        // the panel's clip; the header and footer stay put.
        let mut cur = mid_top + 12.0 - scroll;
        for section in &sections {
            if cur > mid_bottom {
                break;
            }
            if let Some(label) = section.label {
                if cur >= mid_top && cur + 24.0 <= mid_bottom {
                    self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 13.0, r.x + PAD, cur + 15.0, soft_c, label);
                }
                cur += 24.0;
            }
            for row in &section.rows {
                let th = row.tall();
                if cur >= mid_top && cur + th <= mid_bottom + 0.5 {
                    draw_row(&mut self.scene.ui, &mut self.scene.text, row, r.x + PAD, cur, ink_c);
                }
                cur += th + 2.0;
            }
            cur += if section.show { 8.0 } else { 0.0 };
            if section.show && cur >= mid_top && cur + 44.0 <= mid_bottom {
                let btn = rect(r.x + PAD, cur, inner_w, 44.0);
                self.scene.ui.round(btn, 12.0, 1.5, fill_btn, border_c);
                icon(&mut self.scene.ui, crate::icons::EYE, btn.x + 24.0, btn.y + 22.0, 0.72, ink_c);
                self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.5, btn.x + 44.0, btn.y + 29.0, ink_c, "Show answer");
                if hits_on {
                    self.hit(btn, Hit::QuestionPanelShow);
                }
            }
            cur += if section.show { 70.0 } else { 18.0 };
        }
        if total > 1 {
            self.scene.ui.line(r.x + PAD, mid_bottom, r.right() - PAD, mid_bottom, 1.0, border_c);
            let fy = r.bottom() - 52.0;
            for (off, glyph, label, hit, live) in [
                (12.0, PREV, "Previous", Hit::QuestionPanelPrev, has_prev),
                (r.w - 140.0, NEXT, "Next", Hit::QuestionPanelNext, has_next),
            ] {
                let btn = rect(r.x + off, fy, 128.0, 44.0);
                let fg = if live { ink_c } else { soft_c };
                self.scene.ui.round(btn, 12.0, 1.5, fill_btn, border_c);
                icon(&mut self.scene.ui, glyph, btn.x + 22.0, btn.y + 22.0, 0.72, fg);
                self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.0, btn.x + 42.0, btn.y + 29.0, fg, label);
                if hits_on && live {
                    self.hit(btn, hit);
                }
            }
        }
    }
}

/// Draws one middle row with its top at `top`.
fn draw_row(ui: &mut Layer, t: &mut Text, row: &Row, x: f32, top: f32, ink_c: Rgba) {
    match row {
        Row::Math { row, em, mark } => crate::mathtext::draw_marked(ui, t, &row.lay, *em, x + row.x_off, top + row.lay.ascent * em + 3.0, ink_c, mark.as_slice()),
        Row::Words(s, size) => {
            ui.text(t, Face::Regular, *size, x, top + size + 1.0, ink_c, s);
        }
    }
}
