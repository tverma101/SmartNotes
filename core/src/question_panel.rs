//! A read-only side panel for one worksheet question: the printed
//! question, the last line read in its box, and the corrected step the
//! checker proved, all typeset. It copies nothing from the note; every
//! frame re-reads the live texts and verdicts, so it can never show a
//! stale reading. Writing in the box carries on while it is open.
use crate::app::{check_state, App, CheckState, Hit};
use crate::check::LineState;
use crate::draw::{rect, Face, Layer, Rect, Text};
use crate::icons::{icon, CLOSE, NEXT, PREV};
use crate::mathtext::{layout, Layout, Mark};
use crate::model::{page_at, page_rect, row_label, RowLabel, State};
use crate::theme::{dark, mix, rgb, stand_out, Rgba};
use std::ops::Range;

/// How wide the docked panel is on a wide screen.
pub(crate) const QUESTION_PANEL_W: f32 = 320.0;
/// Below this width the panel sits at the bottom instead of the side.
pub(crate) const PHONE_W: f32 = 640.0;

/// Maths never scales below this, however long the line: past it, the
/// line wraps at a relation sign instead of shrinking away.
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

/// One typeset row of maths, or one plain wrapped line when the text
/// would not lay out.
struct MathRow {
    lay: Option<Layout>,
    em: f32,
    plain: Option<String>,
    mark: Option<Mark>,
    tall: f32,
}

fn byte_to_char(s: &str, mut b: usize) -> usize {
    if b > s.len() {
        b = s.len();
    }
    while b > 0 && !s.is_char_boundary(b) {
        b -= 1;
    }
    s[..b].chars().count()
}

/// Transcript spellings a plain fallback must never show raw.
fn plain_display(s: &str) -> String {
    s.replace("sqrt(", "√(")
        .replace("!=", "≠")
        .replace("<=", "≤")
        .replace(">=", "≥")
        .replace("->", "→")
}

fn local_mark(mark: &Option<(Range<usize>, Rgba)>, start: usize, chars: usize) -> Option<Mark> {
    let (range, color) = mark.as_ref()?;
    let lo = range.start.max(start);
    let hi = range.end.min(start + chars);
    if lo < hi {
        Some(Mark { chars: (lo - start)..(hi - start), color: *color })
    } else {
        None
    }
}

fn plain_rows(rows: &mut Vec<MathRow>, t: &Text, text: &str, max_w: f32, plain_size: f32, sanitize: bool) {
    let shown = if sanitize { plain_display(text) } else { text.to_string() };
    for line in t.wrap(Face::Regular, plain_size, &shown, max_w) {
        rows.push(MathRow { lay: None, em: plain_size, plain: Some(line), mark: None, tall: plain_size + 5.0 });
    }
}

/// Pushes one row of already-packed text: typeset when it lays out,
/// scaled down to fit, hard-split at `MIN_EM` when even that is too
/// wide, plain wrapped when it will not lay out.
#[allow(clippy::too_many_arguments)]
fn push_row(
    rows: &mut Vec<MathRow>,
    t: &Text,
    text: &str,
    start: usize,
    max_w: f32,
    em: f32,
    mark: &Option<(Range<usize>, Rgba)>,
    plain_size: f32,
    sanitize: bool,
) {
    let Some(lay) = layout(text, t) else {
        plain_rows(rows, t, text, max_w, plain_size, sanitize);
        return;
    };
    let chars = text.chars().count();
    let mut e = em;
    if lay.width * e > max_w {
        e = (max_w / lay.width).clamp(MIN_EM, em);
    }
    if lay.width * e <= max_w + 0.5 {
        let m = local_mark(mark, start, chars);
        let tall = (lay.ascent + lay.descent) * e + 9.0;
        rows.push(MathRow { lay: Some(lay), em: e, plain: None, mark: m, tall });
        return;
    }
    // Too wide even at the floor: split by characters into rows that fit.
    let mut chunk = String::new();
    let mut chunk_start = start;
    for (at, c) in (start..).zip(text.chars()) {
        let trial = format!("{chunk}{c}");
        let fits = layout(&trial, t).is_some_and(|l| l.width * MIN_EM <= max_w + 0.5);
        if !fits && !chunk.is_empty() {
            emit_chunk(rows, t, &chunk, chunk_start, max_w, mark, plain_size, sanitize);
            chunk = String::new();
            chunk_start = at;
        }
        chunk.push(c);
    }
    if !chunk.is_empty() {
        emit_chunk(rows, t, &chunk, chunk_start, max_w, mark, plain_size, sanitize);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_chunk(rows: &mut Vec<MathRow>, t: &Text, chunk: &str, start: usize, max_w: f32, mark: &Option<(Range<usize>, Rgba)>, plain_size: f32, sanitize: bool) {
    match layout(chunk, t) {
        Some(lay) => {
            let m = local_mark(mark, start, chunk.chars().count());
            let tall = (lay.ascent + lay.descent) * MIN_EM + 9.0;
            rows.push(MathRow { lay: Some(lay), em: MIN_EM, plain: None, mark: m, tall });
        }
        None => plain_rows(rows, t, chunk, max_w, plain_size, sanitize),
    }
}

/// Pieces of a line cut after each relation sign or space, so a long
/// line can wrap at a relation instead of inside a fraction. The pieces
/// join back to the whole text exactly, with their character offsets.
fn split_pieces(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut start = 0usize;
    let mut at = 0usize;
    for c in text.chars() {
        cur.push(c);
        at += 1;
        if matches!(c, '=' | '<' | '>' | ',' | ';' | ':') || c == ' ' {
            out.push((start, std::mem::take(&mut cur)));
            start = at;
        }
    }
    if !cur.is_empty() {
        out.push((start, cur));
    }
    out
}

/// Typesets one line at `em`, scaling down to `max_w`, then wrapping at
/// relation signs. A line that will not lay out at all comes back as
/// plain wrapped lines (sanitised when `sanitize`).
#[allow(clippy::too_many_arguments)]
fn math_block(text: &str, t: &Text, max_w: f32, em: f32, mark: Option<(Range<usize>, Rgba)>, plain_size: f32, sanitize: bool) -> Vec<MathRow> {
    let mut rows = Vec::new();
    if let Some(lay) = layout(text, t) {
        let chars = text.chars().count();
        if lay.width * em <= max_w + 0.5 {
            let tall = (lay.ascent + lay.descent) * em + 9.0;
            rows.push(MathRow { lay: Some(lay), em, plain: None, mark: local_mark(&mark, 0, chars), tall });
            return rows;
        }
        let e = (max_w / lay.width).clamp(MIN_EM, em);
        if lay.width * e <= max_w + 0.5 {
            let tall = (lay.ascent + lay.descent) * e + 9.0;
            rows.push(MathRow { lay: Some(lay), em: e, plain: None, mark: local_mark(&mark, 0, chars), tall });
            return rows;
        }
    }
    // Pack the pieces into rows no wider than the panel. Text whose
    // first piece will not lay out either is prose as printed, not
    // long maths: wrapping it piece by piece would give a row a word.
    let pieces = split_pieces(text);
    if layout(text, t).is_none()
        && !pieces.iter().find(|(_, p)| !p.trim().is_empty()).is_some_and(|(_, p)| layout(p, t).is_some())
    {
        plain_rows(&mut rows, t, text, max_w, plain_size, sanitize);
        return rows;
    }
    let em_use = if layout(text, t).is_some() { MIN_EM } else { em };
    let (mut cur, mut cur_start) = (String::new(), 0usize);
    for (start, piece) in pieces {
        if cur.is_empty() {
            cur_start = start;
        }
        let cand = format!("{cur}{piece}");
        match layout(&cand, t) {
            Some(l) if l.width * em_use <= max_w + 0.5 => cur = cand,
            Some(_) if cur.is_empty() => cur = cand,
            Some(_) => {
                push_row(&mut rows, t, &cur, cur_start, max_w, em_use, &mark, plain_size, sanitize);
                cur = piece;
                cur_start = start;
            }
            None if cur.is_empty() => plain_rows(&mut rows, t, &piece, max_w, plain_size, sanitize),
            None => {
                push_row(&mut rows, t, &cur, cur_start, max_w, em_use, &mark, plain_size, sanitize);
                cur = piece;
                cur_start = start;
                if layout(&cur, t).is_none() {
                    plain_rows(&mut rows, t, &cur, max_w, plain_size, sanitize);
                    cur = String::new();
                }
            }
        }
    }
    if !cur.is_empty() {
        push_row(&mut rows, t, &cur, cur_start, max_w, em_use, &mark, plain_size, sanitize);
    }
    if rows.is_empty() {
        plain_rows(&mut rows, t, text, max_w, plain_size, sanitize);
    }
    rows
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

    /// The part of the window the panel leaves for framing a question:
    /// its left edge and width. The whole window when it is closed or
    /// docked at the bottom.
    pub(crate) fn question_panel_avail(&self) -> (f32, f32) {
        match &self.qpanel {
            Some(_) if !self.qpanel_bottom() => (0.0, (self.w - QUESTION_PANEL_W).max(160.0)),
            _ => (0.0, self.w),
        }
    }

    /// The settled panel rect for content of `tall`, before the slide.
    fn qpanel_settled(&self, content_tall: f32, footer_h: f32) -> Rect {
        if self.qpanel_bottom() {
            let top = self.head();
            let avail = (self.floor() - top - 8.0).max(220.0);
            let want = FIXED_TOP + footer_h + content_tall;
            let min_h = (FIXED_TOP + footer_h + 60.0).min(avail);
            let h = want.min(avail).max(min_h).min((self.h - top - 8.0).max(120.0));
            let y = (self.floor() - h).max(top + 8.0);
            rect(8.0, y, self.w - 16.0, (self.floor() - y).max(120.0))
        } else {
            let y = self.head();
            let bottom = self.floor().max(y + 200.0).min((self.h - 8.0).max(y + 120.0));
            rect(self.w - QUESTION_PANEL_W, y, QUESTION_PANEL_W, bottom - y)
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

enum Row {
    Math(MathRow),
    /// One plain wrapped line of 15.5pt text.
    Text(String),
}

impl Row {
    fn tall(&self) -> f32 {
        match self {
            Row::Math(m) => m.tall,
            Row::Text(_) => 21.0,
        }
    }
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
        if let Some(text) = &printed {
            let rows = math_block(text, &self.scene.text, inner_w, 18.0, None, 16.0, false);
            sections.push(Section { label: None, rows: rows.into_iter().map(Row::Math).collect(), show: false });
        }
        if let Some(l) = last {
            let rows = math_block(&texts[l], &self.scene.text, inner_w, 20.0, wrong_mark, 16.0, true);
            sections.push(Section { label: Some("Your answer"), rows: rows.into_iter().map(Row::Math).collect(), show: false });
        }
        if let Some((l, c)) = &corr {
            if revealed {
                let mark = (byte_to_char(&c.line, c.right.start)..byte_to_char(&c.line, c.right.end), green);
                let rows = math_block(&c.line, &self.scene.text, inner_w, 20.0, Some(mark), 16.0, true);
                sections.push(Section { label: Some("Corrected step"), rows: rows.into_iter().map(Row::Math).collect(), show: false });
            } else {
                let hint = self
                    .located_hint_text(id, q, *l)
                    .filter(|s| !s.trim().is_empty())
                    .or_else(|| {
                        let m = self.live_message(id, q, *l).0;
                        (!m.trim().is_empty()).then_some(m)
                    });
                let rows = hint
                    .map(|h| self.scene.text.wrap(Face::Regular, 15.5, &h, inner_w).into_iter().map(Row::Text).collect())
                    .unwrap_or_default();
                sections.push(Section { label: None, rows, show: true });
            }
        } else if let Some((hint, answer)) = &script {
            if check == CheckState::Wrong {
                if revealed {
                    let rows = self.scene.text.wrap(Face::Regular, 15.5, answer, inner_w).into_iter().map(Row::Text).collect();
                    sections.push(Section { label: Some("Corrected step"), rows, show: false });
                } else {
                    let rows = self.scene.text.wrap(Face::Regular, 15.5, hint, inner_w).into_iter().map(Row::Text).collect();
                    sections.push(Section { label: None, rows, show: true });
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
                content_tall += 54.0;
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
            let chip_w = self.scene.text.width(Face::SemiBold, 13.5, "Marked done") + 46.0;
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
            let label = "Marked done";
            let w = self.scene.text.width(Face::SemiBold, 13.5, label) + 46.0;
            let chip = rect(r.right() - PAD - w, r.y + 50.0, w, 32.0);
            self.scene.ui.round(chip, 16.0, 1.5, paper, soft_c);
            self.scene.ui.round(rect(chip.x + 10.0, chip.y + 10.0, 12.0, 12.0), 3.0, 1.8, crate::theme::alpha(paper, 0.0), soft_c);
            self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 13.5, chip.x + 28.0, chip.y + 21.0, soft_c, label);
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
        Row::Math(m) => match &m.lay {
            Some(lay) => {
                let baseline = top + lay.ascent * m.em + 3.0;
                match &m.mark {
                    Some(mark) => crate::mathtext::draw_marked(ui, t, lay, m.em, x, baseline, ink_c, std::slice::from_ref(mark)),
                    None => crate::mathtext::draw(ui, t, lay, m.em, x, baseline, ink_c),
                }
            }
            None => {
                if let Some(s) = &m.plain {
                    ui.text(t, Face::Regular, m.em, x, top + m.em + 2.0, ink_c, s);
                }
            }
        },
        Row::Text(s) => {
            ui.text(t, Face::Regular, 15.5, x, top + 16.0, ink_c, s);
        }
    }
}


