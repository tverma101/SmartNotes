//! The practice screen: what is due today, the topics, and one set at a
//! time. Questions come from `practice` (math) and `quiz` (a note's own
//! typed text). Right and wrong colours come only from `App::mark`, so
//! the blue/orange setting works here too.

use crate::app::{App, Ask, Field, Hit, Keys, Screen, Typing, HEAD};
use crate::concepts::Concept;
use crate::draw::{rect, Face, Rect, EDGE};
use crate::icons::{icon, BACK};
use crate::model::{Body, Id, Note, State};
use crate::practice::{self, Question, Verdict};
use crate::quiz::Card;
use crate::theme::{BASE, CARD, COBALT, SOFT, TEXT};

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
    /// The answer the verdict was given for. Changing it clears the verdict.
    judged: String,
    /// Where Back goes.
    from: Screen,
    pub finished: bool,
}

impl PracticeSession {
    fn new(items: Vec<Item>, review: bool, from: Screen) -> Self {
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
            judged: String::new(),
            from,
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

    fn quiz(&self) -> bool {
        matches!(self.items.get(self.index), Some(Item::Quiz { .. }))
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

/// The cards a note's own typed text yields, with pair hashes.
fn cards_in(note: &Note) -> Vec<(Card, u64)> {
    let mut text = String::new();
    for item in note.items.iter().filter(|i| i.alive) {
        if let Body::Words { text: t, .. } = &item.body {
            text.push_str(t);
            text.push('\n');
        }
    }
    crate::quiz::questions(&text)
        .into_iter()
        .map(|c| {
            let h = crate::quiz::pair_hash(&c.term, &c.definition);
            (c, h)
        })
        .collect()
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
        cards_in(note)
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
        // Asked for from the Progress screen, it goes back there.
        let from = if self.screen == Screen::Progress { Screen::Progress } else { Screen::Practice };
        self.begin_practice(items, false, from);
    }

    fn begin_practice(&mut self, items: Vec<Item>, review: bool, from: Screen) {
        self.leave();
        self.practice = Some(PracticeSession::new(items, review, from));
        self.screen = Screen::Practice;
        self.practice_y = 0.0;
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
        self.begin_practice(items, true, Screen::Practice);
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
        // Back to the note it came from, unless that now needs the PIN.
        let from = if self.notes[idx].locked { Screen::Library } else { self.screen };
        self.begin_practice(items, false, from);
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

    /// Settles the current question, once: got, or to be asked again.
    fn decide(&mut self, right: bool) {
        let today = self.practice_today();
        let Some(s) = self.practice.as_mut() else { return };
        if s.decided {
            return;
        }
        let Some(item) = s.items.get(s.index) else { return };
        match item {
            Item::Math(q) if right => self.pstore.record_right(q.id),
            Item::Math(q) => self.pstore.record_miss(q, today),
            Item::Quiz { note, hash, .. } => self.pstore.review_card(*note, *hash, right, today),
        }
        s.decided = true;
        if right {
            s.right += 1;
        } else {
            s.missed += 1;
        }
        self.save_at = Some(self.now + 0.8);
    }

    /// The verdict to show: none once the answer it was for has changed.
    fn practice_verdict(&self) -> Option<Show> {
        let s = self.practice.as_ref()?;
        (s.decided || s.judged == self.typed_answer()).then_some(s.verdict).flatten()
    }

    pub(crate) fn practice_check(&mut self) {
        if self.practice.as_ref().is_some_and(|s| s.decided) {
            return self.practice_next();
        }
        // The same answer again gets the same verdict, and is no new try.
        if self.practice_verdict().is_some() {
            return;
        }
        let typed = self.typed_answer();
        let Some(s) = self.practice.as_ref() else { return };
        let first = s.attempts == 0;
        let (verdict, math) = match s.items.get(s.index) {
            Some(Item::Math(q)) => (practice::grade(q, &typed), Some(q.clone())),
            Some(Item::Quiz { .. }) if typed.trim().is_empty() => (Verdict::Empty, None),
            Some(Item::Quiz { card, .. }) if crate::quiz::matches(&typed, &card.answer) => (Verdict::Right, None),
            Some(Item::Quiz { .. }) => (Verdict::Wrong, None),
            None => return,
        };
        let show = match verdict {
            Verdict::Empty => return self.say("Type an answer first"),
            Verdict::Right => Show::Right,
            Verdict::Wrong => Show::Wrong,
            Verdict::NotThereYet => Show::NotThereYet,
            Verdict::CannotTell => Show::CannotTell,
        };
        if let Some(q) = math.filter(|_| matches!(show, Show::Right | Show::Wrong)) {
            self.record_practice(q.topic, q.id, &typed, show == Show::Right, first);
            if show == Show::Wrong {
                // Kept even if the sitting ends here; a right answer clears it.
                let today = self.practice_today();
                self.pstore.record_miss(&q, today);
                self.save_at = Some(self.now + 0.8);
            }
        }
        if show == Show::Right {
            self.decide(true);
        }
        let Some(s) = self.practice.as_mut() else { return };
        if show == Show::Wrong {
            s.attempts += 1;
        }
        s.verdict = Some(show);
        s.judged = typed;
        // A quiz shows its answer now, so there is nothing more to type.
        if s.quiz() && show == Show::Wrong {
            self.stop_typing(true);
            if let Some(s) = self.practice.as_mut() {
                s.judged = s.draft.clone();
            }
        }
    }

    fn practice_again(&mut self) {
        if let Some(s) = self.practice.as_mut() {
            if !s.decided {
                s.verdict = None;
            }
        }
        self.start_answer_typing();
    }

    fn practice_show(&mut self) {
        if self.practice.as_ref().is_none_or(|s| s.quiz()) {
            return;
        }
        self.stop_typing(true);
        self.decide(false);
        if let Some(s) = self.practice.as_mut() {
            s.verdict = Some(Show::Showed);
        }
    }

    fn practice_next(&mut self) {
        // Moving on from a quiz card without claiming it is a miss.
        self.decide(false);
        let Some(s) = self.practice.as_mut() else { return };
        if s.finished {
            return;
        }
        self.practice_y = 0.0;
        if s.index + 1 >= s.items.len() {
            s.finished = true;
            return self.stop_typing(true);
        }
        s.index += 1;
        s.draft.clear();
        s.judged.clear();
        s.attempts = 0;
        s.verdict = None;
        s.decided = false;
        if let Some(t) = self.typing.as_mut() {
            if matches!(t.field, Field::PracticeAnswer) {
                t.text.clear();
                t.caret = 0;
            }
        }
    }

    pub(crate) fn practice_back(&mut self) {
        self.stop_typing(true);
        // A quiz card whose answer was shown has been used up.
        if self.practice.as_ref().is_some_and(|s| s.quiz() && s.verdict == Some(Show::Wrong)) {
            self.decide(false);
        }
        let from = self.practice.take().map(|s| s.from);
        self.practice_y = 0.0;
        match from {
            Some(Screen::Practice) => self.fade_in(),
            Some(Screen::Progress) => self.open_progress(),
            Some(Screen::Note(i)) if i < self.notes.len() => self.open(i),
            _ => self.go_home(),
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
        // Locked notes too: only their schedule is kept, nothing is shown.
        for note in &self.notes {
            known.extend(cards_in(note).into_iter().map(|(_, h)| (note.id, h)));
        }
        self.pstore.merge(other, &known);
    }

    pub(crate) fn tap_practice(&mut self, hit: Hit) {
        match hit {
            Hit::PracticeOpen => {
                self.leave();
                self.practice = None;
                self.screen = Screen::Practice;
                self.practice_y = 0.0;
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
            Hit::QuizRight => {
                self.decide(true);
                self.practice_next();
            }
            Hit::QuizMe(idx) => self.open_quiz(idx),
            _ => {}
        }
    }

    fn practice_column(&self) -> (f32, f32) {
        let w = (self.w - 48.0).clamp(200.0, 720.0);
        ((self.w - w) / 2.0, w)
    }

    /// The bar, over whatever scrolled under it, and how far that goes.
    fn practice_header(&mut self, bottom: f32) {
        self.practice_tall = bottom + self.practice_y + 32.0;
        let most = (self.practice_tall - self.h).max(0.0);
        if self.practice_y > most {
            self.practice_y = most;
            self.dirty = true;
        }
        let w = self.w;
        let l = &mut self.scene.ui;
        l.fill(rect(0.0, 0.0, w, HEAD), BASE);
        l.fill(rect(0.0, HEAD - EDGE, w, EDGE), TEXT);
        icon(l, BACK, 26.0, HEAD / 2.0, 1.05, TEXT);
        l.text(&mut self.scene.text, Face::SemiBold, 20.0, 64.0, HEAD / 2.0 + 7.0, TEXT, "Practice");
        self.hit(rect(0.0, 0.0, w, HEAD), Hit::Chrome);
        self.hit(rect(2.0, 6.0, 52.0, 52.0), Hit::PracticeBack);
    }

    /// Two buttons side by side, or one in the middle. The last is drawn strong.
    fn practice_buttons(&mut self, y: f32, buttons: &[(&str, Hit)]) -> f32 {
        let (bw, gap) = (170.0, 12.0);
        let n = buttons.len() as f32;
        let mut x = (self.w - bw * n - gap * (n - 1.0)) / 2.0;
        for (i, &(label, hit)) in buttons.iter().enumerate() {
            self.practice_button(rect(x, y, bw, 52.0), label, i + 1 == buttons.len(), hit);
            x += bw + gap;
        }
        y + 52.0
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
        let (x, colw) = self.practice_column();
        let today = self.practice_today();
        let due = self.practice_due_count();
        let mut y = HEAD + 24.0 - self.practice_y;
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
        let rows = (Concept::ALL.len() as f32 / cols).ceil();
        self.practice_header(y + rows * (row_h + gap) - gap);
    }

    fn draw_practice_summary(&mut self) {
        let (right, missed) = self.practice.as_ref().map_or((0, 0), |s| (s.right, s.missed));
        let y = HEAD + 110.0 - self.practice_y;
        let l = &mut self.scene.ui;
        l.text_mid(&mut self.scene.text, Face::SemiBold, 26.0, self.w / 2.0, y, TEXT, &format!("{right} right"));
        let rest = if missed == 0 { "Nothing missed. Well done.".to_string() } else { format!("{missed} to review") };
        l.text_mid(&mut self.scene.text, Face::Regular, 19.0, self.w / 2.0, y + 38.0, SOFT, &rest);
        let bottom = self.practice_buttons(y + 74.0, &[("Done", Hit::PracticeBack)]);
        self.practice_header(bottom);
    }

    fn draw_practice_question(&mut self) {
        let Some(s) = self.practice.as_ref() else { return };
        let (place, quiz) = (format!("{} of {}", s.index + 1, s.items.len()), s.quiz());
        let place = if s.review { format!("Review · question {place}") } else { format!("Question {place}") };
        let (instruction, math) = match &s.items[s.index] {
            Item::Math(q) => (q.instruction.clone(), q.math),
            Item::Quiz { card, .. } => (if card.prompt.contains("_____") { "Fill in the blank" } else { "What is this?" }.to_string(), false),
        };
        let prompt = s.current_prompt();
        let answer = s.current_answer().unwrap_or_default();
        let verdict = self.practice_verdict();
        let (x, colw) = self.practice_column();
        let mid = self.w / 2.0;
        let mut y = HEAD + 30.0 - self.practice_y;
        self.practice_line(Face::Regular, 15.0, y, SOFT, &place);
        y += 34.0;
        self.practice_line(Face::SemiBold, 20.0, y, TEXT, &instruction);
        y += 30.0;
        // The prompt: typeset math when it can be, plain text otherwise.
        let top = y;
        for line in prompt.lines() {
            let laid = if math { crate::mathtext::layout(line, &self.scene.text) } else { None };
            if let Some(lay) = laid.filter(|l| l.width > 0.0) {
                let em = (colw / lay.width).clamp(12.0, 32.0);
                let at = mid - lay.width * em / 2.0;
                crate::mathtext::draw(&mut self.scene.ui, &mut self.scene.text, &lay, em, at, y + em, TEXT);
                y += em + 14.0;
            } else {
                y = self.practice_words(if quiz { 20.0 } else { 24.0 }, y, TEXT, line);
            }
        }
        y = y.max(top + 40.0) + 22.0;
        // The answer box, until there is nothing more to try.
        let over = matches!(verdict, Some(Show::Right | Show::Showed)) || quiz && verdict == Some(Show::Wrong);
        if !over {
            self.draw_practice_box(rect(x, y, colw, 58.0));
            y += 74.0;
            if verdict.is_none() {
                y = self.practice_buttons(y, &[("Check", Hit::PracticeCheck)]);
            }
        }
        // The result, then what comes next.
        match verdict {
            None => {}
            Some(Show::Right) => {
                // Only the checker's answer earns the colour.
                let (word, color) = if quiz { ("Matches your note", TEXT) } else { ("Right", self.mark(State::Right)) };
                self.practice_line(Face::SemiBold, 21.0, y + 16.0, color, word);
                y = self.practice_buttons(y + 38.0, &[("Next", Hit::PracticeNext)]);
            }
            Some(Show::Wrong) if quiz => {
                // Other words can mean the same, so the writer is the judge.
                let typed = self.typed_answer();
                y = self.practice_words(18.0, y, SOFT, &format!("You wrote: {typed}"));
                y = self.practice_words(18.0, y, TEXT, &format!("Your note says: {answer}"));
                y = self.practice_buttons(y + 18.0, &[("I was right", Hit::QuizRight), ("I missed it", Hit::PracticeNext)]);
            }
            Some(Show::Showed) => {
                y = self.practice_words(18.0, y - 10.0, TEXT, &format!("The answer is: {answer}"));
                y = self.practice_buttons(y + 18.0, &[("Next", Hit::PracticeNext)]);
            }
            Some(v) => {
                let (word, color) = match v {
                    Show::Wrong => ("Wrong", self.mark(State::Wrong)),
                    Show::NotThereYet => ("Not there yet", SOFT),
                    _ => ("Could not tell yet", SOFT),
                };
                self.practice_line(Face::SemiBold, 21.0, y + 16.0, color, word);
                y = self.practice_buttons(y + 38.0, &[("Show answer", Hit::PracticeShow), ("Try again", Hit::PracticeAgain)]);
            }
        }
        self.practice_header(y);
    }

    /// One centred line, cut short if it has to be.
    fn practice_line(&mut self, face: Face, size: f32, y: f32, color: [u8; 4], s: &str) {
        let s = self.scene.text.fit(face, size, s, self.practice_column().1);
        self.scene.ui.text_mid(&mut self.scene.text, face, size, self.w / 2.0, y, color, &s);
    }

    /// Centred words on as many lines as they need. Returns where they end.
    fn practice_words(&mut self, size: f32, y: f32, color: [u8; 4], s: &str) -> f32 {
        let lines = self.scene.text.wrap(Face::Regular, size, s, self.practice_column().1);
        let step = (size * 1.4).round();
        for (i, line) in lines.iter().enumerate() {
            self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, size, self.w / 2.0, y + size + i as f32 * step, color, line);
        }
        y + lines.len() as f32 * step + 4.0
    }

    /// What has been typed so far. The end, where typing goes, stays in view.
    fn draw_practice_box(&mut self, r: Rect) {
        const SIZE: f32 = 19.0;
        self.scene.ui.card(r, 14.0);
        let typed = self.typed_answer();
        let typing = self.typing.as_ref().is_some_and(|t| matches!(t.field, Field::PracticeAnswer));
        let mut shown = typed.as_str();
        while self.scene.text.width(Face::Regular, SIZE, shown) > r.w - 36.0 {
            let first = shown.chars().next().map_or(0, char::len_utf8);
            shown = &shown[first..];
        }
        let end = self.scene.text.width(Face::Regular, SIZE, shown);
        let (shown, color) = if typed.is_empty() { ("Type your answer", SOFT) } else { (shown, TEXT) };
        let l = &mut self.scene.ui;
        l.text(&mut self.scene.text, Face::Regular, SIZE, r.x + 16.0, r.y + 36.0, color, shown);
        if typing {
            let x = r.x + 17.0 + end;
            l.line(x, r.y + 17.0, x, r.y + 41.0, 2.0, COBALT);
        }
        self.hit(r, Hit::PracticeAnswer);
    }
}
