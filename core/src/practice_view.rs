//! The practice screen: what is due today, the topics, and one set at a
//! time. Questions come from `practice` (math) and `quiz` (a note's own
//! typed text). Right and wrong colours come only from `App::mark`, so
//! the blue/orange setting works here too.

use crate::app::{App, Ask, Field, Hit, Keys, Screen, Typing};
use crate::concepts::Concept;
use crate::draw::{rect, Face, Rect};
use crate::icons::{icon, BACK};
use crate::model::{Body, Id, Note, State};
use crate::practice::{self, Question, Verdict};
use crate::quiz::Card;
use crate::theme::{CARD, SOFT, TEXT};

pub(crate) enum Item {
    Math(Question),
    Quiz { card: Card, note: Id, hash: u64 },
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Show {
    Right,
    Wrong,
    NotThereYet,
    CannotTell,
    Showed,
}

/// One sitting: a topic set, a due review, or one note's quiz.
pub struct PracticeSession {
    pub(crate) items: Vec<Item>,
    pub(crate) index: usize,
    pub(crate) right: usize,
    pub(crate) missed: usize,
    pub(crate) draft: String,
    pub(crate) attempts: u32,
    pub(crate) verdict: Option<Show>,
    pub(crate) decided: bool,
    pub(crate) review: bool,
    pub finished: bool,
}

impl PracticeSession {
    fn new(items: Vec<Item>, review: bool) -> Self {
        PracticeSession {
            items,
            index: 0,
            right: 0,
            missed: 0,
            draft: String::new(),
            attempts: 0,
            verdict: None,
            decided: false,
            review,
            finished: false,
        }
    }

    pub fn current_prompt(&self) -> String {
        match self.items.get(self.index) {
            Some(Item::Math(q)) => q.prompt.clone(),
            Some(Item::Quiz { card, .. }) => card.prompt.clone(),
            None => String::new(),
        }
    }

    /// The known answer of the current question (for tests and tools).
    pub fn current_answer(&self) -> Option<String> {
        match self.items.get(self.index) {
            Some(Item::Math(q)) => Some(q.answer.clone()),
            Some(Item::Quiz { card, .. }) => Some(card.answer.clone()),
            None => None,
        }
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

fn note_typed_text(note: &Note) -> String {
    let mut parts: Vec<String> = Vec::new();
    for item in &note.items {
        if let Body::Words { text, .. } = &item.body {
            parts.push(text.clone());
        }
    }
    parts.join("\n")
}

impl App {
    fn practice_today(&self) -> i64 {
        crate::store::today()
    }

    fn visible_notes(&self) -> Vec<Id> {
        self.notes
            .iter()
            .filter(|n| n.trashed.is_none() && !n.locked)
            .map(|n| n.id)
            .collect()
    }

    pub(crate) fn practice_due_count(&self) -> usize {
        self.pstore.due_count(self.practice_today(), &self.visible_notes())
    }

    /// The quiz cards a note yields, with pair hashes. Empty for a
    /// trashed note, and for a locked note that is still locked (the
    /// note itself is not open).
    pub(crate) fn quiz_cards_for(&self, idx: usize) -> Vec<(Card, u64)> {
        let Some(note) = self.notes.get(idx) else { return Vec::new() };
        if note.trashed.is_some() {
            return Vec::new();
        }
        if note.locked && self.screen != Screen::Note(idx) {
            return Vec::new();
        }
        crate::quiz::questions(&note_typed_text(note))
            .into_iter()
            .map(|c| {
                let h = crate::quiz::pair_hash(&c.term, &c.definition);
                (c, h)
            })
            .collect()
    }

    /// Whether the "Quiz me" row shows for this note: at least two
    /// cards, and the note is not locked away.
    pub(crate) fn quiz_gate(&self, idx: usize) -> bool {
        self.quiz_cards_for(idx).len() >= 2
    }

    fn sync_note_cards(&mut self, idx: usize) {
        let Some(note) = self.notes.get(idx) else { return };
        let id = note.id;
        let hashes: Vec<u64> = self.quiz_cards_for(idx).into_iter().map(|(_, h)| h).collect();
        let today = self.practice_today();
        self.pstore.sync_cards(id, &hashes, today);
    }

    /// Opens a set of five for a topic. This is the entry point other
    /// screens (the progress screen) call.
    pub fn open_practice(&mut self, topic: Concept) {
        self.practice_sets = self.practice_sets.wrapping_add(1);
        let seed = (crate::store::now())
            ^ ((Concept::ALL.iter().position(|c| *c == topic).unwrap_or(0) as u64) + 1)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ self.practice_sets.wrapping_mul(0x2545_f491_4f6c_dd1d);
        self.open_practice_topic(topic, seed);
    }

    fn open_practice_topic(&mut self, topic: Concept, seed: u64) {
        let misses = self.pstore.misses_for(topic);
        let items: Vec<Item> = practice::set_including(topic, seed, 5, &misses)
            .into_iter()
            .map(Item::Math)
            .collect();
        if items.is_empty() {
            return;
        }
        self.leave();
        self.practice = Some(PracticeSession::new(items, false));
        self.screen = Screen::Practice;
        self.fade_in();
    }

    fn open_review(&mut self) {
        let today = self.practice_today();
        let visible = self.visible_notes();
        let mut quiz_items: Vec<Item> = Vec::new();
        for idx in 0..self.notes.len() {
            if !visible.contains(&self.notes[idx].id) {
                continue;
            }
            self.sync_note_cards(idx);
            let note_id = self.notes[idx].id;
            for (card, hash) in self.quiz_cards_for(idx) {
                let due = self
                    .pstore
                    .card_sched(note_id, hash)
                    .is_none_or(|s| s.is_due(today));
                if due {
                    quiz_items.push(Item::Quiz { card, note: note_id, hash });
                }
            }
        }
        let mut math_items: Vec<Item> = self
            .pstore
            .misses()
            .iter()
            .filter(|m| m.sched.is_due(today))
            .map(|m| Item::Math(m.q.clone()))
            .collect();
        // Alternate math and quiz so neither kind waits at the back.
        let mut items: Vec<Item> = Vec::new();
        while !math_items.is_empty() || !quiz_items.is_empty() {
            if !math_items.is_empty() {
                items.push(math_items.remove(0));
            }
            if !quiz_items.is_empty() {
                items.push(quiz_items.remove(0));
            }
            if items.len() > 100 {
                break;
            }
        }
        if items.is_empty() {
            return;
        }
        self.leave();
        self.practice = Some(PracticeSession::new(items, true));
        self.screen = Screen::Practice;
        self.fade_in();
    }

    pub(crate) fn open_quiz(&mut self, idx: usize) {
        self.sync_note_cards(idx);
        let today = self.practice_today();
        let Some(note) = self.notes.get(idx) else { return };
        let note_id = note.id;
        let mut cards = self.quiz_cards_for(idx);
        if cards.is_empty() {
            return;
        }
        // Due today first, then the rest, keeping text order within each.
        cards.sort_by_key(|(_, h)| {
            if self.pstore.card_sched(note_id, *h).is_none_or(|s| s.is_due(today)) { 0 } else { 1 }
        });
        cards.truncate(50);
        let items: Vec<Item> = cards
            .into_iter()
            .map(|(card, hash)| Item::Quiz { card, note: note_id, hash })
            .collect();
        self.leave();
        self.practice = Some(PracticeSession::new(items, false));
        self.screen = Screen::Practice;
        self.fade_in();
    }

    /// Called exactly once per decided math question, so the lead can
    /// feed it to the history record. Quiz questions have no topic, so
    /// they do not come through here.
    pub fn practice_result(&mut self, topic: Concept, right: bool, first_try: bool, helped: bool) {
        let _ = (topic, right, first_try, helped);
    }

    fn typed_answer(&self) -> String {
        if let Some(t) = &self.typing {
            if matches!(t.field, Field::PracticeAnswer) {
                return t.text.clone();
            }
        }
        self.practice.as_ref().map_or_else(String::new, |s| s.draft.clone())
    }

    fn start_answer_typing(&mut self) {
        if matches!(self.typing.as_ref().map(|t| &t.field), Some(Field::PracticeAnswer)) {
            return;
        }
        let cur = self.practice.as_ref().map_or_else(String::new, |s| s.draft.clone());
        let caret = cur.chars().count();
        self.typing = Some(Typing { field: Field::PracticeAnswer, text: cur, caret });
        self.asks.push(Ask::Keyboard(Keys::Literal));
    }

    fn decide(&mut self, right: bool, helped: bool) {
        let (is_math, topic, qid, note, hash) = {
            let Some(s) = self.practice.as_ref() else { return };
            if s.decided {
                return;
            }
            match s.items.get(s.index) {
                Some(Item::Math(q)) => (true, q.topic, q.id, 0, 0),
                Some(Item::Quiz { note, hash, .. }) => (false, Concept::Arithmetic, 0, *note, *hash),
                None => return,
            }
        };
        let question = if is_math {
            self.practice
                .as_ref()
                .and_then(|s| match s.items.get(s.index) {
                    Some(Item::Math(q)) => Some(q.clone()),
                    _ => None,
                })
        } else {
            None
        };
        let today = self.practice_today();
        if let Some(s) = self.practice.as_mut() {
            s.decided = true;
            if right {
                s.right += 1;
            } else {
                s.missed += 1;
            }
        }
        if is_math {
            let first_try = self.practice.as_ref().is_none_or(|s| s.attempts == 0) && !helped;
            self.practice_result(topic, right, first_try, helped);
            if right {
                self.pstore.record_right(qid);
            } else if helped {
                if let Some(q) = &question {
                    self.pstore.record_miss(q, today);
                }
            }
        } else {
            self.pstore.review_card(note, hash, right, today);
        }
    }

    pub(crate) fn practice_check(&mut self) {
        let typed = self.typed_answer();
        if typed.trim().is_empty() {
            self.say("Type an answer first");
            return;
        }
        let Some(idx) = self.practice.as_ref().map(|s| s.index) else { return };
        let verdict = match self.practice.as_ref().and_then(|s| s.items.get(idx)) {
            Some(Item::Math(q)) => practice::grade(q, &typed),
            Some(Item::Quiz { card, .. }) => {
                if crate::quiz::matches(&typed, &card.answer) {
                    Verdict::Right
                } else {
                    Verdict::Wrong
                }
            }
            None => return,
        };
        match verdict {
            Verdict::Empty => self.say("Type an answer first"),
            Verdict::Right => {
                self.decide(true, false);
                if let Some(s) = self.practice.as_mut() {
                    s.verdict = Some(Show::Right);
                }
            }
            Verdict::Wrong => {
                if let Some(s) = self.practice.as_mut() {
                    s.attempts += 1;
                    s.verdict = Some(Show::Wrong);
                }
            }
            Verdict::NotThereYet => {
                if let Some(s) = self.practice.as_mut() {
                    s.verdict = Some(Show::NotThereYet);
                }
            }
            Verdict::CannotTell => {
                if let Some(s) = self.practice.as_mut() {
                    s.verdict = Some(Show::CannotTell);
                }
            }
        }
    }

    fn practice_again(&mut self) {
        if let Some(s) = self.practice.as_mut() {
            if !s.decided {
                s.verdict = None;
            }
        }
    }

    fn practice_show(&mut self) {
        let is_math = matches!(
            self.practice.as_ref().and_then(|s| s.items.get(s.index)),
            Some(Item::Math(_))
        );
        if !is_math {
            return;
        }
        self.decide(false, true);
        if let Some(s) = self.practice.as_mut() {
            s.verdict = Some(Show::Showed);
        }
    }

    fn practice_i_was_right(&mut self) {
        self.decide(true, false);
        if let Some(s) = self.practice.as_mut() {
            s.verdict = Some(Show::Right);
        }
    }

    fn practice_next(&mut self) {
        let (done, last) = match self.practice.as_ref() {
            Some(s) => (s.finished, s.index + 1 >= s.items.len()),
            None => return,
        };
        if done {
            return;
        }
        if last {
            self.stop_typing(true);
            if let Some(s) = self.practice.as_mut() {
                s.finished = true;
            }
            return;
        }
        if let Some(s) = self.practice.as_mut() {
            s.index += 1;
            s.draft.clear();
            s.attempts = 0;
            s.verdict = None;
            s.decided = false;
        }
        if let Some(t) = self.typing.as_mut() {
            if matches!(t.field, Field::PracticeAnswer) {
                t.text.clear();
                t.caret = 0;
            }
        }
    }

    pub(crate) fn practice_back(&mut self) {
        self.stop_typing(true);
        if self.practice.is_some() {
            self.practice = None;
            self.fade_in();
        } else {
            self.go_home();
        }
    }

    pub(crate) fn practice_cleanup(&mut self) {
        let live: Vec<Id> = self.notes.iter().map(|n| n.id).collect();
        self.pstore.retain_notes(&live);
    }

    /// Merges the practice file a restored backup carried, re-keying
    /// quiz cards to the notes that hold their pairs now.
    pub(crate) fn practice_merge_backup(&mut self, from: &std::path::Path) {
        let other = practice::Store::load(from);
        let mut known: Vec<(Id, u64)> = Vec::new();
        for idx in 0..self.notes.len() {
            let note_id = self.notes[idx].id;
            for (_, h) in self.quiz_cards_for(idx) {
                known.push((note_id, h));
            }
        }
        self.pstore.merge(other, &known);
    }

    pub(crate) fn tap_practice(&mut self, hit: Hit) {
        match hit {
            Hit::PracticeOpen => {
                self.leave();
                self.practice = None;
                self.screen = Screen::Practice;
                self.scroll_y = 0.0;
                self.fade_in();
            }
            Hit::PracticeTopic(topic) => self.open_practice(topic),
            Hit::PracticeDue => self.open_review(),
            Hit::PracticeBack => self.practice_back(),
            Hit::PracticeAnswer => self.start_answer_typing(),
            Hit::PracticeCheck => self.practice_check(),
            Hit::PracticeAgain => self.practice_again(),
            Hit::PracticeShow => self.practice_show(),
            Hit::PracticeNext => self.practice_next(),
            Hit::QuizRight => self.practice_i_was_right(),
            Hit::QuizMe(idx) => self.open_quiz(idx),
            _ => {}
        }
    }

    fn practice_column(&self) -> (f32, f32) {
        let w = (self.w - 48.0).clamp(200.0, 720.0);
        ((self.w - w) / 2.0, w)
    }

    fn practice_header(&mut self, title: &str) {
        let b = rect(20.0, 20.0, 52.0, 52.0);
        self.scene.ui.card(b, 14.0);
        icon(&mut self.scene.ui, BACK, b.x + 26.0, b.y + 26.0, 1.0, TEXT);
        self.hit(b, Hit::PracticeBack);
        let l = &mut self.scene.ui;
        l.text_mid(&mut self.scene.text, Face::SemiBold, 26.0, self.w / 2.0, 58.0, TEXT, title);
    }

    fn practice_button(&mut self, r: Rect, label: &str, primary: bool, hit: Hit) {
        if primary {
            self.scene.ui.chosen(r, 14.0);
        } else {
            self.scene.ui.card(r, 14.0);
        }
        let l = &mut self.scene.ui;
        l.text_mid(
            &mut self.scene.text,
            Face::SemiBold,
            17.0,
            r.x + r.w / 2.0,
            r.y + r.h / 2.0 + 6.0,
            if primary { CARD } else { TEXT },
            label,
        );
        self.hit(r, hit);
    }

    pub(crate) fn draw_practice(&mut self) {
        self.bare();
        match self.practice.as_ref().map(|s| (s.finished, s.items.is_empty())) {
            Some((true, _)) => self.draw_practice_summary(),
            Some((false, false)) => self.draw_practice_question(),
            _ => self.draw_practice_home(),
        }
    }

    fn draw_practice_home(&mut self) {
        self.practice_header("Practice");
        let (x, colw) = self.practice_column();
        let today = self.practice_today();
        let due = self.practice_due_count();
        let mut y = 92.0;
        // What is due today.
        let card = rect(x, y, colw, 64.0);
        self.scene.ui.card(card, 16.0);
        {
            let l = &mut self.scene.ui;
            if due > 0 {
                let label = format!("Due today: {due}");
                l.text(&mut self.scene.text, Face::SemiBold, 19.0, x + 20.0, y + 40.0, TEXT, &label);
            } else {
                l.text(&mut self.scene.text, Face::Regular, 19.0, x + 20.0, y + 40.0, SOFT, "Nothing due today");
            }
        }
        if due > 0 {
            self.hit(card, Hit::PracticeDue);
        }
        y += 80.0;
        if self.pstore.misses().is_empty() && self.pstore.cards().is_empty() {
            let l = &mut self.scene.ui;
            l.text(&mut self.scene.text, Face::Regular, 16.0, x, y + 4.0, SOFT, "Pick a topic to start.");
            l.text(
                &mut self.scene.text,
                Face::Regular,
                16.0,
                x,
                y + 24.0,
                SOFT,
                "Missed questions come back here.",
            );
            y += 44.0;
        }
        // The topics, in a small grid that fits the screen.
        let cols = if colw < 520.0 { 2.0 } else { 3.0 };
        let gap = 12.0;
        let cellw = (colw - (cols - 1.0) * gap) / cols;
        let row_h = 56.0;
        for (i, topic) in Concept::ALL.iter().enumerate() {
            let col = i as f32 % cols;
            let row = (i as f32 / cols).floor();
            let cx = x + col * (cellw + gap);
            let cy = y + row * (row_h + gap);
            let cell = rect(cx, cy, cellw, row_h);
            self.scene.ui.card(cell, 14.0);
            let n_due = self.pstore.topic_due(*topic, today);
            // Short names for the grid; the fit only reserves badge room
            // when a badge is actually drawn.
            let name = match topic {
                Concept::LinearEquations => "Linear eq.",
                Concept::Systems => "Systems",
                Concept::Exponents => "Exponents",
                Concept::Geometry => "Coordinates",
                other => other.name(),
            };
            let room = if n_due > 0 { cellw - 52.0 } else { cellw - 28.0 };
            let label = self.scene.text.fit(Face::SemiBold, 16.0, name, room);
            let l = &mut self.scene.ui;
            l.text(&mut self.scene.text, Face::SemiBold, 16.0, cx + 14.0, cy + 35.0, TEXT, &label);
            if n_due > 0 {
                let badge = n_due.to_string();
                let bw = self.scene.text.width(Face::SemiBold, 15.0, &badge);
                l.text(&mut self.scene.text, Face::SemiBold, 15.0, cx + cellw - 14.0 - bw, cy + 35.0, SOFT, &badge);
            }
            self.hit(cell, Hit::PracticeTopic(*topic));
        }
    }

    fn draw_practice_summary(&mut self) {
        self.practice_header("Practice");
        let (x, colw) = self.practice_column();
        let (right, missed) = self.practice.as_ref().map_or((0, 0), |s| (s.right, s.missed));
        let l = &mut self.scene.ui;
        let line1 = format!("{right} right");
        l.text_mid(&mut self.scene.text, Face::SemiBold, 26.0, self.w / 2.0, 190.0, TEXT, &line1);
        let line2 = if missed == 0 {
            "Nothing missed. Well done.".to_string()
        } else {
            format!("{missed} to review")
        };
        l.text_mid(&mut self.scene.text, Face::Regular, 19.0, self.w / 2.0, 228.0, SOFT, &line2);
        let _ = (x, colw);
        let bw = 200.0;
        let btn = rect((self.w - bw) / 2.0, 274.0, bw, 54.0);
        self.practice_button(btn, "Done", true, Hit::PracticeBack);
    }

    fn draw_practice_question(&mut self) {
        let (index, total, instruction, verdict, is_quiz, prompt_math, review) = {
            let Some(s) = self.practice.as_ref() else { return };
            let item = &s.items[s.index];
            match item {
                Item::Math(q) => (
                    s.index,
                    s.items.len(),
                    q.instruction.clone(),
                    s.verdict,
                    false,
                    Some(q.math),
                    s.review,
                ),
                Item::Quiz { card, .. } => (
                    s.index,
                    s.items.len(),
                    if card.prompt.contains("_____") { "Fill in the blank".into() } else { "What is this?".into() },
                    s.verdict,
                    true,
                    None,
                    s.review,
                ),
            }
        };
        let _ = prompt_math;
        self.practice_header("Practice");
        let (x, colw) = self.practice_column();
        let mut y = 96.0;
        {
            let l = &mut self.scene.ui;
            let prog = if review {
                format!("Review · question {} of {total}", index + 1)
            } else {
                format!("Question {} of {total}", index + 1)
            };
            l.text_mid(&mut self.scene.text, Face::Regular, 15.0, self.w / 2.0, y, SOFT, &prog);
        }
        y += 34.0;
        {
            let l = &mut self.scene.ui;
            let instr = self.scene.text.fit(Face::SemiBold, 20.0, &instruction, colw);
            l.text_mid(&mut self.scene.text, Face::SemiBold, 20.0, self.w / 2.0, y, TEXT, &instr);
        }
        y += 30.0;
        // The prompt: typeset math when it can be, plain text otherwise.
        let prompt = self.practice.as_ref().map_or_else(String::new, |s| s.current_prompt());
        let prompt_h: f32 = if is_quiz {
            let lines = self.scene.text.wrap(Face::Regular, 20.0, &prompt, colw);
            let l = &mut self.scene.ui;
            for (i, line) in lines.iter().enumerate() {
                l.text_mid(&mut self.scene.text, Face::Regular, 20.0, self.w / 2.0, y + 24.0 + i as f32 * 28.0, TEXT, line);
            }
            24.0 + (lines.len() as f32) * 28.0
        } else {
            let math = matches!(
                self.practice.as_ref().and_then(|s| s.items.get(s.index)),
                Some(Item::Math(q)) if q.math
            );
            let mut cy = y;
            for line in prompt.lines() {
                let laid = if math { crate::mathtext::layout(line, &self.scene.text) } else { None };
                match laid {
                    Some(lay) if lay.width > 0.0 => {
                        let em = (colw / lay.width).clamp(12.0, 32.0);
                        crate::mathtext::draw(
                            &mut self.scene.ui,
                            &mut self.scene.text,
                            &lay,
                            em,
                            self.w / 2.0 - lay.width * em / 2.0,
                            cy + em,
                            TEXT,
                        );
                        cy += em + 14.0;
                    }
                    _ => {
                        let fitted = self.scene.text.fit(Face::Regular, 24.0, line, colw);
                        let l = &mut self.scene.ui;
                        l.text_mid(&mut self.scene.text, Face::Regular, 24.0, self.w / 2.0, cy + 26.0, TEXT, &fitted);
                        cy += 40.0;
                    }
                }
            }
            (cy - y).max(40.0)
        };
        y += prompt_h + 22.0;
        // The answer box.
        if !matches!(verdict, Some(Show::Right) | Some(Show::Showed)) {
            let boxr = rect(x, y, colw, 58.0);
            self.scene.ui.card(boxr, 14.0);
            let typed = self.typed_answer();
            let typing = matches!(self.typing.as_ref().map(|t| &t.field), Some(Field::PracticeAnswer));
            let l = &mut self.scene.ui;
            if typed.is_empty() {
                l.text(&mut self.scene.text, Face::Regular, 19.0, x + 16.0, y + 38.0, SOFT, "Type your answer");
            } else {
                let fitted = self.scene.text.fit(Face::Regular, 19.0, &typed, colw - 48.0);
                l.text(&mut self.scene.text, Face::Regular, 19.0, x + 16.0, y + 38.0, TEXT, &fitted);
                if typing {
                    let tw = self.scene.text.width(Face::Regular, 19.0, &typed);
                    l.line(x + 18.0 + tw, y + 18.0, x + 18.0 + tw, y + 40.0, 2.0, crate::theme::COBALT);
                }
            }
            self.hit(boxr, Hit::PracticeAnswer);
            y += 74.0;
            // Check, until the question is decided.
            let bw = 200.0;
            let btn = rect((self.w - bw) / 2.0, y, bw, 52.0);
            self.practice_button(btn, "Check", true, Hit::PracticeCheck);
            y += 68.0;
        }
        // The result, then what comes next.
        match verdict {
            None => {}
            Some(Show::Right) => {
                let ok = self.mark(State::Right);
                let l = &mut self.scene.ui;
                l.text_mid(&mut self.scene.text, Face::SemiBold, 21.0, self.w / 2.0, y + 8.0, ok, "Right");
                let bw = 200.0;
                let btn = rect((self.w - bw) / 2.0, y + 26.0, bw, 52.0);
                self.practice_button(btn, "Next", true, Hit::PracticeNext);
            }
            Some(Show::Wrong) => {
                let bad = self.mark(State::Wrong);
                let answer = self.practice.as_ref().and_then(|s| s.current_answer()).unwrap_or_default();
                let l = &mut self.scene.ui;
                l.text_mid(&mut self.scene.text, Face::SemiBold, 21.0, self.w / 2.0, y + 8.0, bad, "Wrong");
                if is_quiz {
                    let line = self.scene.text.fit(Face::Regular, 17.0, &format!("The answer is: {answer}"), colw);
                    l.text_mid(&mut self.scene.text, Face::Regular, 17.0, self.w / 2.0, y + 38.0, TEXT, &line);
                    let bw = 170.0;
                    let gap = 12.0;
                    let total_b = bw * 2.0 + gap;
                    let x0 = (self.w - total_b) / 2.0;
                    self.practice_button(rect(x0, y + 54.0, bw, 50.0), "I was right", true, Hit::QuizRight);
                    self.practice_button(rect(x0 + bw + gap, y + 54.0, bw, 50.0), "Try again", false, Hit::PracticeAgain);
                } else {
                    let bw = 170.0;
                    let gap = 12.0;
                    let total_b = bw * 2.0 + gap;
                    let x0 = (self.w - total_b) / 2.0;
                    self.practice_button(rect(x0, y + 26.0, bw, 50.0), "Try again", false, Hit::PracticeAgain);
                    self.practice_button(rect(x0 + bw + gap, y + 26.0, bw, 50.0), "Show answer", true, Hit::PracticeShow);
                }
            }
            Some(Show::NotThereYet) => {
                let l = &mut self.scene.ui;
                l.text_mid(&mut self.scene.text, Face::Regular, 18.0, self.w / 2.0, y + 8.0, SOFT, "Not there yet");
                let bw = 200.0;
                let btn = rect((self.w - bw) / 2.0, y + 26.0, bw, 50.0);
                self.practice_button(btn, "Try again", false, Hit::PracticeAgain);
            }
            Some(Show::CannotTell) => {
                let l = &mut self.scene.ui;
                l.text_mid(&mut self.scene.text, Face::Regular, 18.0, self.w / 2.0, y + 8.0, SOFT, "Could not tell yet");
                let bw = 200.0;
                let btn = rect((self.w - bw) / 2.0, y + 26.0, bw, 50.0);
                self.practice_button(btn, "Try again", false, Hit::PracticeAgain);
            }
            Some(Show::Showed) => {
                let answer = self.practice.as_ref().and_then(|s| s.current_answer()).unwrap_or_default();
                let l = &mut self.scene.ui;
                let line = self.scene.text.fit(Face::Regular, 18.0, &format!("The answer is: {answer}"), colw);
                l.text_mid(&mut self.scene.text, Face::Regular, 18.0, self.w / 2.0, y + 8.0, TEXT, &line);
                let bw = 200.0;
                let btn = rect((self.w - bw) / 2.0, y + 30.0, bw, 52.0);
                self.practice_button(btn, "Next", true, Hit::PracticeNext);
            }
        }
    }
}
