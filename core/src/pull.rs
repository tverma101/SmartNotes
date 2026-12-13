//! Tap a line and drag it, or rest on it and drag: the correct answer
//! comes out with the drag, under what was done or what went wrong. Let go
//! early and it goes back in.
//!
//! What comes out is a help card like the one a tap opens. It is drawn,
//! never written, and changes no verdict.

use crate::app::{App, Ease, Hit, Kind, LiveTip, Pointer, Screen, Tool, WordHint};
use crate::check::LineState;
use crate::insight::Correction;
use crate::model::Body;
use crate::shapes::Shape;
use crate::unfold::{Unfolded, Work};
use crate::worked;
use std::rc::Rc;

/// How far a drag goes, in dp, to bring the whole card out.
const WAY: f32 = 96.0;
/// Where a drag starts when the line's card is already open.
const OPEN: f32 = 0.35;
/// How soon after a tap its line can be dragged, and how near to the tap a
/// pen has to land, as a dot can be followed by writing.
const AFTER_TAP: f64 = 0.6;
const PEN_NEAR: f32 = 40.0;
/// How long a finger rests before its drag pulls rather than scrolls, and
/// how far it may stray while it rests.
const REST: f64 = 0.3;
pub(crate) const STRAY: f32 = 6.0;
/// Let go past half way, or while still moving out this fast, and it stays.
const FLICK: f32 = 2.2;
/// After this long without writing, a pen tapping a line asks about it.
/// Until then it is a dot.
const QUIET: f64 = 0.8;

/// What the last touches were, to tell a pull from a scroll or a stroke.
#[derive(Default)]
pub(crate) struct Pulls {
    /// When and for how long the press on a line has been still.
    pub pressed: f64,
    pub stirred: Option<f64>,
    /// The last line tapped, when and where.
    pub tapped: Option<(Hit, f64, [f32; 2])>,
    /// When the last ink was finished.
    pub wrote: Option<f64>,
    pub held: Option<Pull>,
    /// A press on a typed line, which has no button of its own there.
    pub typed: Option<(i32, Hit, [f32; 2])>,
}

/// A line being dragged.
pub(crate) struct Pull {
    pub id: i32,
    from: [f32; 2],
    base: f32,
    open: f32,
    /// How fast it is coming out, in cards a second, and since when.
    speed: f32,
    at: f64,
    before: Before,
}

/// What was open before, put back when the drag comes to nothing.
struct Before {
    tip: Option<LiveTip>,
    word: Option<WordHint>,
    steps: Option<Unfolded>,
}

impl App {
    /// Whether this pointer draws where it lands.
    fn inks(&self, kind: Kind) -> bool {
        let tool = matches!(self.tool, Tool::Pen | Tool::Marker) || self.tool == Tool::Shape && self.shelf.kit.shape == Shape::Any;
        tool && !self.reading && matches!(kind, Kind::Pen | Kind::Mouse | Kind::Finger) && (kind != Kind::Finger || self.shelf.kit.finger)
    }

    /// The place and line a press on a line of working is about.
    fn line_of(&self, h: Hit) -> Option<(Work, usize)> {
        match h {
            Hit::LiveStep(q, l) => Some((Work::Boxed(q), l)),
            Hit::LiveStepAuto(key, l) => Some((Work::Loose(key), l)),
            Hit::Word(item, para) => Some((Work::Typed(item), para)),
            _ => None,
        }
    }

    /// Whether a tap on a line is a dot to write and not a question about
    /// it: decimal points and the dots of i and ÷ land on lines all the time.
    pub(crate) fn tap_writes(&self, h: Hit, p: &Pointer) -> bool {
        if !self.inks(p.kind) {
            return false;
        }
        if matches!(h, Hit::PrintLine(..)) {
            return self.pulls.wrote.is_some_and(|t| self.now - t < QUIET);
        }
        let Some((work, l)) = self.line_of(h).filter(|(work, _)| !matches!(work, Work::Typed(_))) else { return false };
        let busy = self.pulls.wrote.is_some_and(|t| self.now - t < QUIET);
        let Some([left, top, right, bottom]) = self.line_at(work, l) else { return busy };
        let Screen::Note(i) = self.screen else { return false };
        let n = &self.notes[i];
        let [x, y] = self.camera.to_world(p.x, p.y);
        let y = y - self.gap().unshift(n, x, y).unwrap_or(0.0);
        // The mark past the end of the line is there to be tapped.
        let marked = self.line_in(work, l).is_some_and(|(_, _, state)| !matches!(state, LineState::Premise));
        if marked && (x - right - 18.0).abs() < 13.0 && (y - (top + bottom) / 2.0).abs() < 13.0 {
            return false;
        }
        if busy {
            return true;
        }
        if matches!(work, Work::Boxed(q) if n.formatted(q)) {
            return false;
        }
        // Past the ink there is nothing to ask about.
        !(x >= left && x <= right && y >= top && y <= bottom)
    }

    /// The typed line under a press that a drag could bring an answer out
    /// of. Not where the press would draw or move a selection.
    pub(crate) fn typed_row_at(&self, p: &Pointer) -> Option<Hit> {
        let blocked = self.reading || self.typing.is_some() || self.menu.is_some() || self.touches_down() > 0 || matches!(p.kind, Kind::Eraser | Kind::Button);
        if blocked || self.inks(p.kind) || p.kind != Kind::Finger && self.tool != Tool::Words || self.on_selection(p.x, p.y) {
            return None;
        }
        // A tap with the text tool opens the line to type in, and the page may
        // move to make room. A drag from the same spot is still about it.
        if let Some((h @ Hit::Word(k, para), at, [x, y])) = self.pulls.tapped.filter(|_| self.tool == Tool::Words) {
            if self.now - at < AFTER_TAP && (p.x - x).hypot(p.y - y) < PEN_NEAR && self.told(Work::Typed(k), para).is_some() {
                return Some(h);
            }
        }
        let [x, y] = self.camera.to_world(p.x, p.y);
        let gap = self.gap();
        let n = self.note()?;
        n.items().iter().enumerate().rev().filter(|(_, item)| item.alive && self.focus.is_none_or(|q| item.question == Some(q))).find_map(|(k, item)| {
            let Body::Words { text, size, look, ticks, .. } = &item.body else { return None };
            let [mx, my] = item.middle();
            let (x, y) = (x - item.bounds.x, y - item.bounds.y - gap.shift(item.question, mx, my));
            let runs = crate::words::runs(&self.scene.text, text, *size, look, *ticks, item.bounds.w, self.shelf.prefs.sums);
        let row = runs.iter().find(|r| r.para_state.is_some() && y >= r.y && y < r.y + r.h && x >= r.x - 12.0 && x <= r.x + r.w + 12.0)?;
            (!self.ignored(k, row.para) && self.told(Work::Typed(k), row.para).is_some()).then_some(Hit::Word(k, row.para))
        })
    }

    /// A press on a typed line has moved. True once it is a pull.
    pub(crate) fn pull_typed(&mut self, p: &Pointer) -> bool {
        let Some((_, h, from)) = self.pulls.typed.filter(|(id, ..)| *id == p.id) else { return false };
        let gone = (p.x - from[0]).hypot(p.y - from[1]);
        if gone > STRAY && self.pulls.stirred.is_none() {
            self.pulls.stirred = Some(self.now);
        }
        if gone <= 18.0 {
            return false;
        }
        self.pulls.typed = None;
        if !self.begin_pull(h, from, p) {
            return false;
        }
        if self.live.is_some() {
            self.cancel();
        }
        true
    }

    /// A drag has left the spot on line `h` where it was pressed. Takes it
    /// as a pull when the line was tapped just before, when a finger
    /// rested on it first, or when its card is open and it is drawn down.
    pub(crate) fn begin_pull(&mut self, h: Hit, from: [f32; 2], p: &Pointer) -> bool {
        if self.reading || self.typing.is_some() || matches!(p.kind, Kind::Eraser | Kind::Button) || self.tool == Tool::Eraser || self.touches_down() > 1 {
            return false;
        }
        let Some((work, l)) = self.line_of(h) else { return false };
        let hand = p.kind == Kind::Finger && !self.inks(p.kind);
        let tapped = self.pulls.tapped.is_some_and(|(was, at, [x, y])| was == h && self.pulls.pressed - at < AFTER_TAP && (hand || (from[0] - x).hypot(from[1] - y) < PEN_NEAR));
        // Dragging on a text box does nothing else with a mouse or a pen.
        let typed = p.kind != Kind::Finger && self.tool == Tool::Words && matches!(work, Work::Typed(_));
        let rested = hand && self.pulls.stirred.unwrap_or(self.now) - self.pulls.pressed >= REST;
        let open = self.hint_open.to == 1.0
            && match work {
                Work::Boxed(q) => self.live_tip.as_ref().is_some_and(|t| (t.auto, t.q, t.line) == (None, q, l)),
                Work::Loose(key) => self.live_tip.as_ref().is_some_and(|t| (t.auto, t.line) == (Some(key), l)),
                Work::Typed(item) => self.word_hint.as_ref().is_some_and(|t| (t.item, t.para) == (item, l)),
            };
        let (dx, dy) = (p.x - from[0], p.y - from[1]);
        let drawn_down = hand && open && dy > dx.abs();
        if !(tapped || rested || typed || drawn_down) {
            return false;
        }
        let Some(told) = self.told(work, l) else { return false };
        let before = Before { tip: self.live_tip.clone(), word: self.word_hint.clone(), steps: self.unfolded.clone() };
        self.open_help(h);
        // A typed line with nothing wrong has no card of its own.
        if let Work::Typed(item) = work {
            if self.word_hint.as_ref().is_none_or(|card| (card.item, card.para) != (item, l)) {
                self.open_plain_card(item, l, told.words.clone().unwrap_or_default());
            }
        }
        let level = self.answer_level();
        match work {
            Work::Typed(item) => match &mut self.word_hint {
                Some(card) if (card.item, card.para) == (item, l) => {
                    card.level = level;
                    card.explain = None;
                    card.goal = told.goal;
                }
                _ => return false,
            },
            _ => match &mut self.live_tip {
                Some(tip) if tip.line == l => {
                    tip.level = level;
                    tip.explain = None;
                    tip.goal = told.goal;
                    if let Some(words) = told.words {
                        tip.message = words;
                    }
                }
                _ => return false,
            },
        }
        let base = if open { OPEN } else { 0.0 };
        self.pulls.held = Some(Pull { id: p.id, from, base, open: base, speed: 0.0, at: self.now, before });
        self.pulls.tapped = None;
        self.forget_touches();
        self.pull_to(p);
        true
    }

    /// The card comes out as far as the drag has gone, whichever way.
    pub(crate) fn pull_to(&mut self, p: &Pointer) {
        let now = self.now;
        let Some(pull) = &mut self.pulls.held else { return };
        let open = (pull.base + (p.x - pull.from[0]).hypot(p.y - pull.from[1]) / WAY).clamp(0.02, 1.0);
        if now > pull.at {
            pull.speed = pull.speed * 0.5 + 0.5 * (open - pull.open) / (now - pull.at).max(0.004) as f32;
            (pull.at, pull.open) = (now, open);
        }
        self.hint_open = Ease::at(open);
        self.dirty = true;
    }

    /// Let go: the card stays out, or what was there before comes back.
    pub(crate) fn end_pull(&mut self, p: &Pointer) {
        self.pull_to(p);
        let Some(pull) = self.pulls.held.take() else { return };
        // A drag that stopped before letting go was not a flick.
        let flung = pull.speed > FLICK && self.now - pull.at < 0.06;
        if pull.open >= 0.5 || flung {
            self.hint_open.go(1.0, self.now, 0.2);
        } else {
            self.put_back(pull);
        }
    }

    /// The pull was taken away: a second finger, or the pen.
    pub(crate) fn drop_pull(&mut self) {
        if let Some(pull) = self.pulls.held.take() {
            self.put_back(pull);
        }
    }

    fn put_back(&mut self, pull: Pull) {
        self.dirty = true;
        // The ink may have changed under the drag and closed the card.
        if self.live_tip.is_none() && self.word_hint.is_none() {
            return;
        }
        let Before { tip, word, steps } = pull.before;
        if tip.is_none() && word.is_none() && steps.is_none() {
            return self.hint_open.go(0.0, self.now, 0.2);
        }
        let open = tip.is_some() || word.is_some();
        (self.live_tip, self.word_hint, self.unfolded) = (tip, word, steps);
        self.hint_open = Ease::at(if open { pull.open } else { 0.0 });
        if open {
            self.hint_open.go(1.0, self.now, 0.2);
        }
        self.ink_stale = true;
    }

    /// What a pull has to say about a line, or nothing when the checker has
    /// not decided it.
    fn told(&self, work: Work, l: usize) -> Option<Told> {
        let (line, before, state) = self.line_in(work, l)?;
        let rows = self.rows_under(work, l);
        let maths = |r: &crate::unfold::Row| r.line.clone().map(|line| Rc::new(Correction { right: 0..0, wrong: 0..0, sure: false, line }));
        let asked = self.unanswered(work, l);
        let last = rows.as_ref().and_then(|rows| rows.iter().rev().find_map(maths));
        Some(match state {
            // The card already has the corrected line when one change mends
            // it; otherwise this is the line it should have been.
            LineState::Wrong { .. } => Told { goal: rows.as_ref().and_then(|rows| rows.iter().find_map(maths)), words: None },
            LineState::Carried { .. } => Told { goal: last, words: None },
            LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => Told { goal: None, words: None },
            state if matches!(state, LineState::Premise) || asked || worked::plainly_right(&state) => {
                let done = before.and_then(|before| worked::why(&before, &line)).map(|why| format!("This step: {why}"));
                let first = || rows.as_ref().and_then(|rows| rows.iter().map(|r| r.why.as_str()).find(|why| !why.is_empty())).map(|why| format!("Start here: {why}"));
                let words = match (done, &last) {
                    (Some(done), _) => Some(done),
                    (None, Some(_)) if asked || matches!(state, LineState::Premise) => first().or(Some("Worked out from this line.".into())),
                    (None, Some(_)) => Some("This step is right. Worked out from here.".into()),
                    (None, None) => None,
                };
                // With nothing to add, a pull is not worth having.
                if words.is_none() && last.is_none() && matches!(state, LineState::Premise) {
                    return None;
                }
                Told { goal: last, words }
            }
            _ => return None,
        })
    }

    /// The correct answer the open card shows as maths, for tests and the
    /// shell: the corrected line, or where the working leads.
    pub fn shown_answer(&self) -> Option<&str> {
        let (line, shown) = match (&self.live_tip, &self.word_hint) {
            (Some(t), _) => (t.shown()?, self.shows_answer(t.level, t.explain.is_some())),
            (None, Some(h)) => (h.shown()?, self.shows_answer(h.level, h.explain.is_some())),
            (None, None) => return None,
        };
        shown.then_some(line.line.as_str())
    }
}

/// What a pull adds to the card a tap opens.
struct Told {
    goal: Option<Rc<Correction>>,
    words: Option<String>,
}

impl LiveTip {
    /// The maths the card shows at its answer level.
    pub(crate) fn shown(&self) -> Option<&Rc<Correction>> {
        self.correction.as_ref().or(self.goal.as_ref())
    }
}

impl WordHint {
    /// [`LiveTip::shown`] for a typed line.
    pub(crate) fn shown(&self) -> Option<&Rc<Correction>> {
        self.correction.as_ref().or(self.goal.as_ref())
    }
}
