//! Steps that unfold under a line when two fingers spread on it: first the
//! next one, and with the fingers wide apart every step to the answer.
//!
//! What unfolds is drawn, never written: it is not ink, is not saved and
//! changes no verdict. Every step is one the checker proved.

use crate::app::{App, Ease, Phase, Screen};
use crate::check::LineState;
use crate::draw::{rect, Face};
use crate::insight;
use crate::math::is_derivative;
use crate::model::{Body, Note, State, PAGE_W};
use crate::paper::{answer_baselines, answer_em, answer_layouts, chars_of, AnswerRow};
use crate::theme::alpha;
use crate::tools::Gap;
use crate::worked;
use std::ops::Range;
use std::rc::Rc;

/// Finger travel that shows one more step, in dp, and the least and the most
/// it takes to show them all. The whole way must fit a phone held in one hand.
const STEP_TRAVEL: f32 = 34.0;
const ALL_LEAST: f32 = 60.0;
const ALL_MOST: f32 = 190.0;
/// How far apart a trackpad's fingers count as starting, and how far they
/// have to go to mean anything, in dp.
const PAD_SPAN: f32 = 150.0;
const PAD_LEAST: f32 = 8.0;
/// How long the rows take to settle once the fingers lift.
const SETTLE: f64 = 0.26;
/// The gap above the first row and below the last.
const PAD: f32 = 10.0;

/// A place where lines of working are checked: a box, loose handwriting or
/// a typed box.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Work {
    Boxed(usize),
    Loose(u64),
    Typed(usize),
}

/// One row: a line of maths with what was done to get there, or only words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub line: Option<String>,
    pub why: String,
    /// The stretch of a corrected line that was put right.
    pub fixed: Option<Range<usize>>,
}

impl Row {
    fn step(line: impl Into<String>, why: impl Into<String>) -> Row {
        Row { line: Some(line.into()), why: in_words(&why.into()), fixed: None }
    }

    /// The row in plain text.
    pub fn text(&self) -> &str {
        self.line.as_deref().unwrap_or(&self.why)
    }
}

/// A reason as it reads in a sentence: `Divide both sides by 3x^2.` with the
/// power raised, and the signs a book would print.
fn in_words(why: &str) -> String {
    let raised = |c: char| "⁰¹²³⁴⁵⁶⁷⁸⁹".chars().nth(c.to_digit(10)? as usize);
    let c: Vec<char> = why.chars().collect();
    let (mut out, mut i) = (String::with_capacity(why.len()), 0);
    while i < c.len() {
        let before = i.checked_sub(1).map(|b| c[b]);
        if c[i].is_ascii_alphabetic() {
            let end = (i..c.len()).find(|&k| !c[k].is_ascii_alphabetic()).unwrap_or(c.len());
            let word: String = c[i..end].iter().collect();
            match word.as_str() {
                "pi" => out.push('π'),
                "inf" => out.push('∞'),
                "sqrt" if c.get(end) == Some(&'(') => out.push('√'),
                _ => out.push_str(&word),
            }
            i = end;
        } else if c[i] == '^' {
            let end = (i + 1..c.len()).find(|&k| !c[k].is_ascii_digit()).unwrap_or(c.len());
            // `x^2.5` is not x squared; a full stop after a power is.
            let decimal = c.get(end) == Some(&'.') && c.get(end + 1).is_some_and(char::is_ascii_digit);
            if end == i + 1 || decimal {
                out.push('^');
                i += 1;
            } else {
                out.extend(c[i + 1..end].iter().filter_map(|d| raised(*d)));
                i = end;
            }
        } else if c[i] == '-' && c.get(i + 1) == Some(&'>') {
            out.push('→');
            i += 2;
        } else if c[i] == '-' && !before.is_some_and(|b| b.is_alphabetic()) {
            out.push('−');
            i += 1;
        } else {
            out.push(c[i]);
            i += 1;
        }
    }
    out
}

fn holds(state: &LineState) -> bool {
    matches!(state, LineState::Premise) || worked::plainly_right(state)
}

/// What unfolds under line `at` of a checked page. Empty when there is
/// nothing the writer has not already written, or nothing is proved.
///
/// Under a wrong line: where it slipped, the line it should have been, and
/// on to the answer. Under a right one: the steps skipped before the next
/// line, then whatever is left.
pub fn rows(page: &[&str], states: &[LineState], at: usize) -> Vec<Row> {
    if states.len() != page.len() || page.get(at).is_none_or(|line| line.trim().is_empty()) {
        return Vec::new();
    }
    let found = rows_from(page, states, at);
    if !found.is_empty() {
        return found;
    }
    // Earlier work on the same page may be another question altogether.
    match states[..=at].iter().rposition(|s| matches!(s, LineState::Premise)) {
        Some(start) if start > 0 => rows_from(&page[start..], &states[start..], at - start),
        _ => found,
    }
}

fn rows_from(page: &[&str], states: &[LineState], at: usize) -> Vec<Row> {
    let (line, state) = (page[at], &states[at]);
    // Only what is right carries the working on.
    let mut good: Vec<&str> = (0..at).filter(|&k| holds(&states[k])).map(|k| page[k]).collect();
    match state {
        LineState::Wrong { .. } => instead(page, at, &good),
        LineState::Carried { .. } => named(good.last().copied(), worked::rest(&good)),
        _ if holds(state) => {
            good.push(line);
            onward(page, states, at, good)
        }
        _ if asks(line) => {
            // `A = pi r^2` claims nothing by itself, so the checker may have
            // no word on it until `dA/dt` is asked of it.
            let given: Vec<&str> = (0..at).filter(|&k| !matches!(states[k], LineState::Wrong { .. } | LineState::Carried { .. })).map(|k| page[k]).collect();
            let rows = [good, given]
                .into_iter()
                .map(|mut lines| {
                    let before = lines.last().copied();
                    lines.push(line);
                    named(before, worked::rest(&lines))
                })
                .find(|rows| !rows.is_empty())
                .unwrap_or_default();
            // Nothing to show once every step of it is on the page.
            let written = |row: &Row| page[at + 1..].iter().any(|l| insight::norm(l) == insight::norm(row.text()));
            if rows.iter().all(written) {
                Vec::new()
            } else {
                rows
            }
        }
        _ => Vec::new(),
    }
}

/// `dy/dx =`, or `lim_{x->0} sin(x)/x` on its own: a question the writer has
/// put down and not yet answered.
fn asks(line: &str) -> bool {
    let line = line.trim();
    let asked = line.strip_suffix('=').unwrap_or(line).replace("->", "");
    !asked.trim().is_empty() && !asked.contains(['=', '<', '>', '≤', '≥', '≠'])
}

/// Rows for worked steps that follow `before`.
fn named(before: Option<&str>, steps: Vec<worked::Step>) -> Vec<Row> {
    let mut last = before.map(str::to_string);
    let mut rows = Vec::with_capacity(steps.len());
    for step in steps {
        let why = if step.why.is_empty() { last.as_deref().and_then(|b| worked::why(b, &step.line)).unwrap_or_default() } else { step.why };
        last = Some(step.line.clone());
        rows.push(Row::step(step.line, why));
    }
    rows
}

/// The skipped steps between two lines that are both right. One plain move
/// skips nothing.
fn skipped(from: &str, to: &str) -> Vec<Row> {
    if worked::why(from, to).is_some() {
        return Vec::new();
    }
    named(Some(from), insight::between(from, to).into_iter().map(|line| worked::Step { line, why: String::new() }).collect())
}

/// Under a wrong line.
fn instead(page: &[&str], at: usize, good: &[&str]) -> Vec<Row> {
    let line = page[at];
    let before = match good.last() {
        Some(before) => *before,
        None if is_derivative(line) => line,
        None => "",
    };
    let mut rows = Vec::new();
    match insight::page_correction(page, at, before) {
        Some(right) => {
            if !good.is_empty() {
                rows.extend(skipped(before, &right.line));
            }
            let last = rows.last().and_then(|r| r.line.clone()).unwrap_or_else(|| before.to_string());
            let why = worked::why(&last, &right.line).unwrap_or_default();
            let mut whole = good.to_vec();
            whole.push(&right.line);
            let rest = named(Some(&right.line), worked::rest(&whole));
            rows.push(Row { line: Some(right.line.clone()), why: in_words(&why), fixed: Some(right.right.clone()) });
            rows.extend(rest);
        }
        None => rows.extend(named(good.last().copied(), worked::instead(good, line))),
    }
    if !rows.is_empty() && !before.is_empty() {
        // Where to look comes first, so a small spread gives no answer away.
        if let Some(slip) = insight::locate(before, line) {
            rows.insert(0, Row { line: None, why: insight::located_hint(&slip), fixed: None });
        }
    }
    rows
}

/// Under a right line, or the one that was given.
fn onward<'a>(page: &[&'a str], states: &[LineState], at: usize, mut good: Vec<&'a str>) -> Vec<Row> {
    let mut rows: Vec<Row> = Vec::new();
    // How many rows end with something the writer has not written.
    let mut fresh = 0;
    for k in at + 1..page.len() {
        if !worked::plainly_right(&states[k]) {
            break;
        }
        let (from, to) = (good[good.len() - 1], page[k]);
        let between = skipped(from, to);
        if !between.is_empty() {
            rows.extend(between);
            fresh = rows.len();
        }
        let last = rows.last().and_then(|r| r.line.clone()).unwrap_or_else(|| from.to_string());
        rows.push(Row::step(to, worked::why(&last, to).unwrap_or_default()));
        good.push(to);
    }
    let rest = named(good.last().copied(), worked::rest(&good));
    if !rest.is_empty() {
        rows.extend(rest);
        fresh = rows.len();
    }
    rows.truncate(fresh);
    rows
}

/// The rows unfolded under one line, and how far.
#[derive(Clone)]
pub(crate) struct Unfolded {
    pub work: Work,
    pub line: usize,
    pub rows: Rc<Vec<Row>>,
    /// How many rows are showing, part rows too while fingers are moving.
    pub open: Ease,
    /// The characters that slipped, when the line is wrong.
    pub located: Option<insight::Located>,
    page: Rc<Page>,
    laid: Rc<Laid>,
}

/// The lines of one place and what the checker said of each.
#[derive(Clone, Debug, PartialEq)]
struct Page {
    lines: Vec<String>,
    states: Vec<LineState>,
    /// How many lines of the page are the printed question, not the writer's.
    printed: usize,
}

/// The rows set out once, in page units from the top of the space.
struct Laid {
    rows: Vec<LaidRow>,
    x: f32,
    width: f32,
    /// The bottom of each row, so the space opens by whole rows.
    ends: Vec<f32>,
}

struct LaidRow {
    maths: Option<(Vec<AnswerRow>, f32, Vec<f32>)>,
    /// The words beside or under the maths: lines of them, from `at`.
    words: Vec<String>,
    at: [f32; 2],
    size: f32,
}

impl Unfolded {
    /// The room the rows take when `open` of them show.
    fn height(&self, now: f64) -> f32 {
        let open = self.open.now(now);
        if open <= 0.0 {
            return 0.0;
        }
        let whole = open.floor() as usize;
        let end = |n: usize| n.checked_sub(1).and_then(|n| self.laid.ends.get(n)).copied().unwrap_or(0.0);
        end(whole) + (end((whole + 1).min(self.rows.len())) - end(whole)) * open.fract() + 2.0 * PAD * open.min(1.0)
    }

    pub(crate) fn closing(&self) -> bool {
        self.open.to <= 0.0
    }
}

/// How many rows a spread of `change` dp shows, from `base` of `all`. Coming
/// back in is measured against how far apart the fingers started, as they
/// cannot close further than that.
pub(crate) fn reach(base: f32, all: usize, change: f32, start: f32) -> f32 {
    let all = all as f32;
    let step = if change >= 0.0 { (all * STEP_TRAVEL).clamp(ALL_LEAST, ALL_MOST) / all } else { (start * 0.6).clamp(24.0, ALL_MOST) / base.max(1.0) };
    (base + change / step).clamp(0.0, all)
}

/// A trackpad pinch moving the steps under one line: how many were out when
/// it began, how many there are, and how wide it has gone since.
#[derive(Clone, Copy)]
pub(crate) struct Pad {
    pub base: f32,
    pub all: usize,
    pub wide: f32,
}

impl App {
    /// What unfolds under line `l`, worked out once per page of lines.
    pub(crate) fn rows_under(&self, work: Work, l: usize) -> Option<Rc<Vec<Row>>> {
        let page = self.page_of(work)?;
        Some(self.rows_of(&page, l)).filter(|rows| !rows.is_empty())
    }

    fn rows_of(&self, page: &Page, l: usize) -> Rc<Vec<Row>> {
        let key = (page.lines.join("\n"), l, format!("{:?}", page.states));
        if let Some(known) = self.unfolds.borrow().get(&key) {
            return known.clone();
        }
        let lines: Vec<&str> = page.lines.iter().map(String::as_str).collect();
        let found = Rc::new(rows(&lines, &page.states, l + page.printed));
        let mut kept = self.unfolds.borrow_mut();
        if kept.len() >= 256 {
            kept.clear();
        }
        kept.insert(key, found.clone());
        found
    }

    /// How many steps are left in the question in front, counted from its
    /// last line while that line is right. None when nothing is proved to
    /// follow, which is not the same as being finished.
    pub fn steps_left(&self) -> Option<usize> {
        let page = self.page_of(Work::Boxed(self.focus?))?;
        let last = page.lines.len().checked_sub(1)?;
        if !holds(&page.states[last]) && !asks(&page.lines[last]) {
            return None;
        }
        let left = self.rows_of(&page, last.checked_sub(page.printed)?);
        (!left.is_empty() && left.iter().all(|row| row.line.is_some())).then_some(left.len())
    }

    /// The checked lines of one place, with the printed question first when
    /// the writer has said which it is.
    fn page_of(&self, work: Work) -> Option<Page> {
        let Screen::Note(i) = self.screen else { return None };
        let n = &self.notes[i];
        let (mut texts, mut states) = match work {
            Work::Boxed(q) => {
                if !n.questions.get(q).is_some_and(|q| q.alive && q.script.is_none()) {
                    return None;
                }
                (n.line_texts.get(&q)?.clone(), n.line_states().get(&q)?.clone())
            }
            Work::Loose(key) => (n.auto_texts.get(&key)?.clone(), n.auto_states.get(&key)?.clone()),
            Work::Typed(item) => {
                let Body::Words { text, .. } = &n.items().get(item)?.body else { return None };
                let unread = LineState::Unsupported(crate::math::StepError::NoContext);
                (text.split('\n').map(|s| s.trim().to_string()).collect(), crate::words::checks(text).into_iter().map(|s| s.unwrap_or_else(|| unread.clone())).collect())
            }
        };
        // A line written since the last reading has no words yet.
        let read = texts.len().min(states.len());
        texts.truncate(read);
        states.truncate(read);
        let mut page = Page { lines: texts, states, printed: 0 };
        if let Work::Boxed(q) = work {
            if let Some(asked) = n.premise_text(q) {
                page.lines.insert(0, asked.to_string());
                page.states.insert(0, LineState::Premise);
                page.printed = 1;
            }
        }
        Some(page)
    }

    /// Whether a line is a question that is still open and that the working
    /// is known for.
    pub(crate) fn unanswered(&self, work: Work, l: usize) -> bool {
        self.line_in(work, l).is_some_and(|(line, _, state)| {
            !holds(&state) && !matches!(state, LineState::Wrong { .. } | LineState::Carried { .. }) && asks(&line)
        }) && self.rows_under(work, l).is_some()
    }

    /// One line, the last line before it that was right, and what the
    /// checker said of it.
    pub(crate) fn line_in(&self, work: Work, l: usize) -> Option<(String, Option<String>, LineState)> {
        let page = self.page_of(work)?;
        let at = l + page.printed;
        let before = (0..at.min(page.states.len())).rev().find(|&k| holds(&page.states[k])).map(|k| page.lines[k].clone());
        Some((page.lines.get(at)?.clone(), before, page.states.get(at)?.clone()))
    }

    /// Where a line of one place is: its left, top, right and bottom.
    pub(crate) fn line_at(&self, work: Work, l: usize) -> Option<[f32; 4]> {
        let Screen::Note(i) = self.screen else { return None };
        let n = &self.notes[i];
        match work {
            Work::Boxed(q) => n.lines(q).get(l).map(|l| [l.left, l.top, l.right, l.bottom]),
            Work::Loose(key) => self.auto_specs().iter().find(|s| s.key == key)?.lines.get(l).map(|l| [l.left, l.top, l.right, l.bottom]),
            Work::Typed(item) => {
                let item = n.items().get(item).filter(|it| it.alive)?;
                let Body::Words { text, size, look, ticks, .. } = &item.body else { return None };
                let runs = crate::words::runs(&self.scene.text, text, *size, look, *ticks, item.bounds.w, self.shelf.prefs.sums);
                let row = runs.iter().rfind(|r| r.para == l)?;
                let b = item.bounds;
                Some([b.x + row.x, b.y + row.y, b.x + row.x + row.w, b.y + row.y + row.h])
            }
        }
    }

    /// Begins unfolding under line `l`, with nothing showing yet.
    pub(crate) fn begin_unfold(&mut self, work: Work, l: usize) -> bool {
        if self.unfolded.as_ref().is_some_and(|u| (u.work, u.line) == (work, l) && !u.closing()) {
            return true;
        }
        let Some(page) = self.page_of(work) else { return false };
        let rows = self.rows_of(&page, l);
        if rows.is_empty() {
            return false;
        }
        let Some(laid) = self.lay_rows(work, l, &rows, page.lines.get(l + page.printed).map_or("", String::as_str)) else { return false };
        self.hint = None;
        self.live_tip = None;
        self.word_hint = None;
        self.hint_open = Ease::at(0.0);
        let at = l + page.printed;
        let located = matches!(page.states.get(at), Some(LineState::Wrong { .. }))
            .then(|| page.states[..at].iter().rposition(holds))
            .flatten()
            .and_then(|before| insight::locate(&page.lines[before], &page.lines[at]));
        self.unfolded = Some(Unfolded { work, line: l, rows, located, open: Ease::at(0.0), page: Rc::new(page), laid: Rc::new(laid) });
        self.ink_stale = true;
        self.dirty = true;
        true
    }

    /// Follows the fingers: `open` rows show, part of one included.
    pub(crate) fn unfold_to(&mut self, open: f32) {
        if let Some(u) = &mut self.unfolded {
            u.open = Ease::at(open);
            self.dirty = true;
        }
    }

    /// A trackpad pinch at the pointer, `by` times as wide as a moment ago.
    /// Over a line with steps it opens and folds them, as two fingers on a
    /// screen do, and anywhere else it zooms.
    pub fn pinch(&mut self, x: f32, y: f32, by: f32, phase: Phase) {
        if phase == Phase::Down {
            self.trackpad = None;
            self.pad_decided = false;
        }
        let by = if by.is_finite() && by > 0.0 { by } else { 1.0 };
        if by != 1.0 && !self.pad_decided {
            self.pad_decided = true;
            self.trackpad = self.steps_near(x, y, by > 1.0);
        }
        let Some(mut pad) = self.trackpad else {
            if by != 1.0 {
                self.zoom(x, y, by);
            }
            return;
        };
        pad.wide *= by;
        let change = (pad.wide - 1.0) * PAD_SPAN;
        self.trackpad = Some(pad);
        self.unfold_to(reach(pad.base, pad.all, change, PAD_SPAN));
        if matches!(phase, Phase::Up | Phase::Cancel) {
            self.trackpad = None;
            if phase == Phase::Cancel || change.abs() < PAD_LEAST {
                self.unfold_to(pad.base);
                self.settle_unfold(false);
            } else {
                self.settle_unfold(change > 0.0);
            }
        }
    }

    /// The fingers have lifted: the nearest whole number of rows stays. A
    /// spread that got anywhere shows at least one.
    pub(crate) fn settle_unfold(&mut self, outward: bool) {
        let now = self.now;
        let Some(u) = &mut self.unfolded else { return };
        let open = u.open.now(now);
        let mut to = open.round();
        if outward && open > 0.0 {
            to = to.max(1.0);
        }
        u.open.go(to, now, SETTLE);
        self.dirty = true;
        if outward {
            self.bring_steps_up(to);
        }
    }

    /// Lifts the page when the steps would end behind the tools, as far as
    /// their line can go without leaving the top.
    fn bring_steps_up(&mut self, open: f32) {
        let Some(u) = &self.unfolded else { return };
        let Some([left, top, _, bottom]) = self.line_at(u.work, u.line) else { return };
        let Some(end) = (open as usize).checked_sub(1).and_then(|n| u.laid.ends.get(n)) else { return };
        let end = bottom + end + 2.0 * PAD;
        let (from, to) = (self.camera.to_screen(rect(left, top, 1.0, 1.0)).y, self.camera.to_screen(rect(left, end, 1.0, 1.0)).y);
        let over = (to - self.floor() + 8.0).min(from - self.head() - 16.0);
        if over > 0.0 {
            self.glide(-over);
        }
    }

    /// Folds the steps away.
    pub(crate) fn fold(&mut self) {
        let now = self.now;
        if let Some(u) = &mut self.unfolded {
            u.open.go(0.0, now, SETTLE);
            self.dirty = true;
        }
    }

    /// Puts folded steps out of mind, and folds steps whose lines have changed.
    pub(crate) fn tend_unfolded(&mut self) {
        let now = self.now;
        let Some(u) = &self.unfolded else { return };
        if u.closing() && !u.open.moving(now) && !self.pinch_unfolding() {
            self.unfolded = None;
            self.ink_stale = true;
            return;
        }
        let still = self.page_of(u.work).is_some_and(|p| p == *u.page);
        if !still {
            // Their place may be gone too, so there is nothing to ease into.
            self.unfolded = None;
            self.ink_stale = true;
            self.dirty = true;
        }
    }

    /// The steps showing under a line, for tests and the shell.
    pub fn shown_steps(&self) -> Option<Vec<&str>> {
        let u = self.unfolded.as_ref().filter(|u| !u.closing())?;
        Some(u.rows.iter().take(u.open.to.round() as usize).map(Row::text).collect())
    }

    /// The room open between two lines of a box for its steps.
    pub(crate) fn unfolded_gap(&self, n: &Note) -> Option<Gap> {
        let u = self.unfolded.as_ref()?;
        Some(match u.work {
            Work::Boxed(q) => Gap::open(n, q, u.line, u.height(self.now)),
            // Loose and typed work has no box to grow: its steps lie over the page.
            Work::Loose(_) | Work::Typed(_) => Gap::default(),
        })
    }

    /// How far below the line the steps reach, for a finger resting on them.
    pub(crate) fn unfolded_height(&self) -> f32 {
        self.unfolded.as_ref().map_or(0.0, |u| u.height(self.now))
    }

    /// Sets the rows out once, at the size of the line they go under.
    fn lay_rows(&self, work: Work, l: usize, rows: &[Row], wrote: &str) -> Option<Laid> {
        let [left, top, _, bottom] = self.line_at(work, l)?;
        let fonts = &self.scene.text;
        let edge = match work {
            Work::Boxed(q) => self.note()?.questions[q].frame.right() - 20.0,
            Work::Loose(_) | Work::Typed(_) => (left + 640.0).min(PAGE_W - 20.0),
        };
        let x = left.min(edge - 180.0).max(16.0);
        let avail = edge - x;
        let want = answer_em(wrote, fonts, bottom - top).min(40.0);
        let near = self.near();
        let size = (want * 0.6).clamp(15.0, 19.0) * near;
        // The words stand in one column past the widest line, or under each
        // line when that leaves them no room.
        let maths: Vec<Option<(Vec<AnswerRow>, f32)>> = rows.iter().map(|r| r.line.as_deref().and_then(|line| answer_layouts(line, fonts, want, avail))).collect();
        let wide = |(rows, em): &(Vec<AnswerRow>, f32)| rows.iter().map(|r| r.x_off + r.lay.width * em).fold(0.0, f32::max);
        let widest = maths.iter().flatten().map(wide).fold(0.0, f32::max);
        let longest = rows.iter().filter(|r| r.line.is_some()).map(|r| fonts.width(Face::Regular, size, &r.why)).fold(0.0, f32::max);
        let beside = widest + 28.0 + longest <= avail;
        let mut laid = Laid { rows: Vec::new(), x, width: 0.0, ends: Vec::new() };
        let mut y = 0.0;
        for (row, maths) in rows.iter().zip(maths) {
            let from = y;
            let (words, at, size, maths) = match maths {
                Some((parts, em)) => {
                    let (lines, foot) = answer_baselines(&parts, em, from + 9.0);
                    laid.width = laid.width.max(wide(&(Vec::new(), em)).max(parts.iter().map(|r| r.x_off + r.lay.width * em).fold(0.0, f32::max)));
                    y = foot + 9.0;
                    let first = lines.first().copied().unwrap_or(foot);
                    let maths = Some((parts, em, lines));
                    if row.why.is_empty() {
                        (Vec::new(), [0.0; 2], size, maths)
                    } else if beside {
                        laid.width = laid.width.max(widest + 28.0 + fonts.width(Face::Regular, size, &row.why));
                        (vec![row.why.clone()], [widest + 28.0, first], size, maths)
                    } else {
                        let words = fonts.wrap(Face::Regular, size, &row.why, avail);
                        laid.width = laid.width.max(words.iter().map(|w| fonts.width(Face::Regular, size, w)).fold(0.0, f32::max));
                        let at = y + size * 0.8;
                        y += words.len() as f32 * size * 1.3 + 6.0;
                        (words, [0.0, at], size, maths)
                    }
                }
                // Words alone, or a line that will not typeset.
                None => {
                    let size = 21.0 * near;
                    let words = fonts.wrap(Face::Regular, size, row.text(), avail);
                    laid.width = laid.width.max(words.iter().map(|w| fonts.width(Face::Regular, size, w)).fold(0.0, f32::max));
                    let at = from + size * 1.2;
                    y = from + words.len() as f32 * size * 1.28 + 8.0;
                    (words, [0.0, at], size, None)
                }
            };
            // A row of one short line still takes a finger's worth of air.
            y = y.max(from + 34.0);
            laid.rows.push(LaidRow { maths, words, at, size });
            laid.ends.push(y);
        }
        Some(laid)
    }

    /// Draws the steps in the space opened for them. Only ever drawn: never
    /// saved, never exported.
    pub(crate) fn draw_unfolded(&mut self) {
        let Some(u) = self.unfolded.clone() else { return };
        let height = u.height(self.now);
        let Some([_, _, _, bottom]) = self.line_at(u.work, u.line) else { return };
        if height <= 0.0 {
            return;
        }
        let top = match u.work {
            Work::Boxed(_) => self.gap().cut,
            Work::Loose(_) | Work::Typed(_) => bottom + 4.0,
        };
        let [paper, plum, _, soft, rule] = self.help_inks(bottom);
        let good = self.mark_on(State::Right, paper);
        let x = u.laid.x;
        // Work below must not show through where no room was made.
        let cover = rect(x - 10.0, top, u.laid.width + 20.0, height);
        if matches!(u.work, Work::Boxed(_)) {
            self.scene.over.fill(cover, paper);
        } else {
            self.help_paper(cover, paper);
        }
        // A quiet rule down the side holds the steps together as one aside.
        self.scene.over.fill(rect(x - 10.0, top + PAD, 2.0, (height - 2.0 * PAD).max(0.0)), rule);
        for (i, row) in u.laid.rows.iter().enumerate() {
            // Each row comes up as the room for it opens.
            let from = i.checked_sub(1).map_or(0.0, |p| u.laid.ends[p]);
            let k = ((height - 2.0 * PAD - from) / (u.laid.ends[i] - from)).clamp(0.0, 1.0);
            if k <= 0.0 {
                break;
            }
            let k = k * k;
            let y = top + PAD;
            let (t, l) = (&mut self.scene.text, &mut self.scene.over);
            if let Some((parts, em, lines)) = &row.maths {
                let marks: Vec<crate::mathtext::Mark> = u.rows[i]
                    .fixed
                    .as_ref()
                    .zip(u.rows[i].line.as_ref())
                    .map(|(fixed, line)| crate::mathtext::Mark { chars: chars_of(line, fixed), color: alpha(good, k) })
                    .into_iter()
                    .collect();
                for (part, at) in parts.iter().zip(lines) {
                    crate::mathtext::draw_marked(l, t, &part.lay, *em, x + part.x_off, y + at, alpha(plum, k), &marks);
                }
            }
            let ink = if row.maths.is_some() { soft } else { plum };
            let lead = if row.maths.is_some() { row.size * 1.3 } else { row.size * 1.28 };
            for (n, words) in row.words.iter().enumerate() {
                l.text(t, Face::Regular, row.size, x + row.at[0], y + row.at[1] + n as f32 * lead, alpha(ink, k), words.trim_end());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::in_words;
    use crate::draw::Face;

    #[test]
    fn a_reason_reads_like_a_sentence() {
        for (from, to) in [
            ("Divide both sides by (3y^2 - 6x), where that is not 0.", "Divide both sides by (3y² − 6x), where that is not 0."),
            ("Divide by x^12.", "Divide by x¹²."),
            ("Put in x = -2.", "Put in x = −2."),
            ("Multiply by sqrt(x) and pi/2.", "Multiply by √(x) and π/2."),
            ("Let u = x^2.5 as x->inf.", "Let u = x^2.5 as x→∞."),
            ("The left-hand limit of sin(x)^n.", "The left-hand limit of sin(x)^n."),
            ("Put it in, keeping the spin.", "Put it in, keeping the spin."),
        ] {
            assert_eq!(in_words(from), to);
        }
        let t = crate::draw::Text::default();
        for c in "⁰¹²³⁴⁵⁶⁷⁸⁹−√π∞→".chars() {
            assert!(t.glyph_em(Face::Regular, c).is_some(), "the reasons are set in a face with no {c}");
        }
    }

    /// Steps a student opens are maths, set as maths.
    #[test]
    fn every_calculus_step_typesets() {
        let t = crate::draw::Text::default();
        let mut bad = Vec::new();
        for page in [
            "lim_{x->0} (sqrt(x+4)-2)/x =",
            "lim_{x->0+} x ln(x) =",
            "lim_{x->3-} 1/(x-3) =",
            "lim_{x->inf} (3x^2-x)/(x^2+5) =",
            "lim_{x->0} sin(3x)/x =",
            "lim_{x->0} x^2 sin(1/x) =",
            "lim_{h->0} ((x+h)^2-x^2)/h =",
            "lim_{h->0} (sin(x+h)-sin(x))/h =",
            "lim_{h->0} (cos(x+h)-cos(x))/h =",
            "lim_{h->0} (1/(x+h)-1/x)/h =",
            "lim_{x->0} (1+x)^(1/x) =",
            "lim_{x->0+} x^x =",
            "lim_{x->inf} (sqrt(x^2+x)-x) =",
            "int_0^{pi/2} cos(x) dx =",
            "int 2x (x^2+1)^3 dx =",
            "int x e^x dx =",
            "int 1/x dx =",
            "int_0^2 (3x^2-2x+1) dx =",
            "int sec(x)^2 dx =",
            "int ln(x)/x dx =",
            "int sin(x)^2 dx =",
            "int tan(x)^2 dx =",
            "int 1/(x^2+4) dx =",
            "int x/sqrt(x^2+1) dx =",
            "int e^x sin(x) dx =",
            "int x^2 ln(x) dx =",
            "int_0^1 (3x^2+2x+1) dx =",
            "d/dx (x^2 sin(x)) =",
            "d/dx (e^(-x^2)) =",
            "d/dx ((x+1)/(x^2+1)) =",
            "d/dx (ln(x^2+1)/x) =",
            "d/dx sqrt(x^2+1) =",
            "x^3+y^3=6xy;dy/dx =",
            "V=4/3 pi r^3;dV/dt =",
            "A = pi r^2;dA/dt =",
            "f(x)=x^3-3x;f'(x) =",
        ] {
            let steps = crate::worked::rest(&page.split(';').collect::<Vec<_>>());
            if steps.is_empty() {
                bad.push(format!("{page}: no steps"));
            }
            for s in steps {
                if crate::mathtext::layout(&s.line, &t).is_none() {
                    bad.push(format!("{page}: {}", s.line));
                }
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    }
}
