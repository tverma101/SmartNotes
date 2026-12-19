//! Schedules line reads after a pen pause.
//!
//! Jobs are only issued for a line whose stable fingerprint has not been read.
//! A line still being written keeps pushing the pause back, so one settled
//! version produces one job. No reader, network or persistent result lives
//! here.

use crate::model::{Id, Line, Note};
use std::collections::{HashMap, HashSet};

/// A line ready to be read. The fingerprint identifies the exact ink.
#[derive(Clone, Debug, PartialEq)]
pub struct Job {
    pub note: Id,
    pub question: usize,
    pub top: f32,
    pub bottom: f32,
    pub left: f32,
    pub right: f32,
    pub fingerprint: u64,
    /// Every line in the question when the job was made, so a reply cannot
    /// outlive a change to a sibling.
    pub stamp: u64,
}

/// The exact line set a reader would see for a question.
pub fn stamp(note: &Note, q: usize) -> u64 {
    // The premise is part of the identity: changing it (or losing its
    // binding) changes the stamp, so reads taken under the old premise
    // are dropped and the question is read again.
    let h = stamp_of(&note.lines(q));
    let fp = note.premise_fingerprint(q);
    if fp == 0 {
        h
    } else {
        (h ^ fp).wrapping_mul(0x0000_0100_0000_01b3)
    }
}

fn stamp_of(lines: &[Line]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325;
    for line in lines {
        h ^= line.fingerprint;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// The exact identity of a question's ink: its stamp and where each line
/// sits. Two questions keep the same verdicts only while both still match,
/// so a renumbered box can be recognised by its ink rather than its index.
pub(crate) type Sig = (u64, Vec<(f32, f32, f32, f32)>);

pub(crate) fn signature(note: &Note, q: usize) -> Sig {
    let lines = note.lines(q);
    sig_for(note, q, &lines)
}

fn sig_for(note: &Note, q: usize, lines: &[Line]) -> Sig {
    let h = stamp_of(lines);
    let fp = note.premise_fingerprint(q);
    let s = if fp == 0 {
        h
    } else {
        (h ^ fp).wrapping_mul(0x0000_0100_0000_01b3)
    };
    (s, lines.iter().map(|l| (l.top, l.bottom, l.left, l.right)).collect())
}

pub struct Scheduler {
    pause: f64,
    due: Option<(Id, f64)>,
    open: Option<Id>,
    seen: HashMap<(Id, usize), HashSet<u64>>,
    /// The ink and premise each question was last primed or emitted for. An
    /// edit or premise change makes the live signature differ, which is how an
    /// undo excursion or accepted premise still schedules a fresh read.
    emitted: HashMap<(Id, usize), Sig>,
    /// The premise fingerprint each question was last primed or emitted with,
    /// so attaching/changing/removing a premise clears `seen` even when every
    /// ink line's own fingerprint is unchanged.
    premises: HashMap<(Id, usize), u64>,
    jobs: Vec<Job>,
}

impl Default for Scheduler {
    fn default() -> Self {
        Self::new()
    }
}

impl Scheduler {
    pub fn new() -> Self {
        Scheduler { pause: 0.8, due: None, open: None, seen: HashMap::new(), emitted: HashMap::new(), premises: HashMap::new(), jobs: Vec::new() }
    }

    /// How long the pen must rest before a line is read.
    pub fn set_pause(&mut self, seconds: f64) {
        self.pause = seconds.max(0.0);
    }

    /// When a frame is next needed, or None when no read is waiting.
    pub fn due(&self) -> Option<f64> {
        self.due.map(|(_, t)| t)
    }

    /// The read jobs produced so far, in the order their lines appear.
    pub fn take(&mut self) -> Vec<Job> {
        std::mem::take(&mut self.jobs)
    }

    /// Drops all cached fingerprints for a destroyed note so closed/deleted
    /// notes do not accumulate unboundedly across a long session.
    pub(crate) fn forget_note(&mut self, id: Id) {
        self.seen.retain(|(nid, _), _| *nid != id);
        self.emitted.retain(|(nid, _), _| *nid != id);
        self.premises.retain(|(nid, _), _| *nid != id);
        self.jobs.retain(|j| j.note != id);
        if self.due.is_some_and(|(nid, _)| nid == id) {
            self.due = None;
        }
        if self.open == Some(id) {
            self.open = None;
        }
    }

    /// Opening saved work schedules fresh checks of its handwritten questions.
    pub(crate) fn reopen(&mut self, note: &Note, now: f64) {
        self.open = Some(note.id);
        self.jobs.clear();
        self.seen.retain(|(id, _), _| *id != note.id);
        self.emitted.retain(|(id, _), _| *id != note.id);
        self.premises.retain(|(id, _), _| *id != note.id);
        let mut has_ink = false;
        for (q, _) in note.writing() {
            if note.questions.get(q).is_some_and(|question| question.alive && question.script.is_none()) {
                self.seen.entry((note.id, q)).or_default();
                has_ink = true;
            }
        }
        self.due = has_ink.then_some((note.id, now + self.pause));
    }

    /// Notes a change to `note` and restarts the pause. Stale queued jobs for
    /// lines that no longer exist are dropped.
    pub fn ink_changed(&mut self, note: Option<&Note>, now: f64) {
        let Some(n) = note else {
            self.due = None;
            self.open = None;
            self.jobs.clear();
            return;
        };
        if self.open != Some(n.id) {
            self.open = Some(n.id);
            self.jobs.clear();
        }
        self.cancel_stale(n);
        // A question whose ink moved forgets the fingerprints that are no
        // longer on the page, so an undo excursion cannot strand a later
        // redo on a fingerprint scheduled before the excursion. Lines that
        // never moved stay seen, and unchanged siblings are untouched. The
        // app also invalidates questions whose verdicts it dropped.
        for q in n.alive() {
            let key = (n.id, q);
            let lines = n.lines(q);
            let premise_fp = n.premise_fingerprint(q);
            if self.premises.get(&key).is_some_and(|&prev| prev != premise_fp) {
                self.seen.entry(key).or_default().clear();
                self.emitted.remove(&key);
                self.premises.insert(key, premise_fp);
            } else if !self.emitted.get(&key).is_some_and(|e| *e == sig_for(n, q, &lines)) {
                let current: HashSet<u64> = lines.iter().map(|l| l.fingerprint).collect();
                self.seen.entry(key).or_default().retain(|fp| current.contains(fp));
            } else {
                self.seen.entry(key).or_default();
            }
        }
        self.due = Some((n.id, now + self.pause));
    }

    /// Advances the clock, emitting jobs once the pause has elapsed.
    pub fn frame(&mut self, note: Option<&Note>, now: f64) {
        let Some(n) = note else {
            self.due = None;
            self.open = None;
            self.jobs.clear();
            return;
        };
        if self.open != Some(n.id) {
            self.open = Some(n.id);
            self.jobs.clear();
            self.due = None;
        }
        self.prime(n);
        let Some((id, at)) = self.due else { return };
        if id != n.id || now < at {
            return;
        }
        self.due = None;
        for q in n.alive() {
            let key = (n.id, q);
            let lines = n.lines(q);
            let sig = sig_for(n, q, &lines);
            let seen = self.seen.entry(key).or_default();
            for line in &lines {
                if seen.insert(line.fingerprint) {
                    self.jobs.push(Job { note: n.id, question: q, top: line.top, bottom: line.bottom, left: line.left, right: line.right, fingerprint: line.fingerprint, stamp: sig.0 });
                }
            }
            self.emitted.insert(key, sig);
            self.premises.insert(key, n.premise_fingerprint(q));
        }
    }

    /// The question's verdicts were dropped because its ink changed: forget
    /// its seen lines entirely so the pause re-reads the whole question.
    pub(crate) fn invalidate_question(&mut self, note: Id, question: usize) {
        self.seen.entry((note, question)).or_default().clear();
        self.emitted.remove(&(note, question));
        self.premises.remove(&(note, question));
    }

    pub(crate) fn retry_question(&mut self, job: &Job) {
        if let Some(seen) = self.seen.get_mut(&(job.note, job.question)) {
            seen.clear();
        }
    }

    /// A newly framed question may already contain ink that was outside it.
    pub(crate) fn reframe(&mut self, note: Id, question: usize) {
        self.seen.entry((note, question)).or_default().clear();
        self.emitted.remove(&(note, question));
        self.premises.remove(&(note, question));
    }

    /// Boxing can renumber every question. Carry each seen set to the box
    /// now holding the same ink, and start boxes whose ink is new with
    /// nothing seen, so their adopted writing is read instead of primed.
    pub(crate) fn remap(&mut self, note: &Note, before: &[Option<Sig>]) {
        let after: Vec<Option<Sig>> = (0..note.questions.len())
            .map(|q| note.questions[q].alive.then(|| signature(note, q)))
            .collect();
        let mut used = vec![false; before.len()];
        let mut seen: HashMap<(Id, usize), HashSet<u64>> = HashMap::new();
        let mut emitted: HashMap<(Id, usize), Sig> = HashMap::new();
        let mut premises: HashMap<(Id, usize), u64> = HashMap::new();
        for (new_q, sig) in after.iter().enumerate() {
            let Some(sig) = sig else { continue };
            let old = before.iter().enumerate().find(|(old_q, b)| !used[*old_q] && b.as_ref() == Some(sig)).map(|(old_q, _)| old_q);
            match old {
                Some(old_q) => {
                    used[old_q] = true;
                    if let Some(s) = self.seen.remove(&(note.id, old_q)) {
                        seen.insert((note.id, new_q), s);
                    }
                    if let Some(e) = self.emitted.remove(&(note.id, old_q)) {
                        emitted.insert((note.id, new_q), e);
                    }
                    if let Some(p) = self.premises.remove(&(note.id, old_q)) {
                        premises.insert((note.id, new_q), p);
                    }
                }
                None => {
                    seen.insert((note.id, new_q), HashSet::new());
                }
            }
        }
        self.seen.retain(|(id, _), _| *id != note.id);
        self.emitted.retain(|(id, _), _| *id != note.id);
        self.premises.retain(|(id, _), _| *id != note.id);
        self.seen.extend(seen);
        self.emitted.extend(emitted);
        self.premises.extend(premises);
    }

    /// Existing ink is context, not a new edit: seed it without reading it.
    fn prime(&mut self, n: &Note) {
        for q in n.alive() {
            let key = (n.id, q);
            if let std::collections::hash_map::Entry::Vacant(e) = self.seen.entry(key) {
                let lines = n.lines(q);
                e.insert(lines.iter().map(|l| l.fingerprint).collect());
                self.emitted.insert(key, sig_for(n, q, &lines));
                self.premises.insert(key, n.premise_fingerprint(q));
            }
        }
    }

    fn cancel_stale(&mut self, n: &Note) {
        if self.jobs.is_empty() {
            return;
        }
        let current: HashSet<(usize, u64, u64)> = n
            .alive()
            .flat_map(|q| {
                let lines = n.lines(q);
                let s = sig_for(n, q, &lines).0;
                lines.into_iter().map(move |l| (q, l.fingerprint, s))
            })
            .collect();
        let stale: Vec<(usize, u64)> = self
            .jobs
            .iter()
            .filter(|j| j.note == n.id && !current.contains(&(j.question, j.fingerprint, j.stamp)))
            .map(|j| (j.question, j.fingerprint))
            .collect();
        self.jobs.retain(|j| j.note != n.id || current.contains(&(j.question, j.fingerprint, j.stamp)));
        for (q, fingerprint) in stale {
            if let Some(seen) = self.seen.get_mut(&(n.id, q)) {
                seen.remove(&fingerprint);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::draw::rect;
    use crate::model::{Body, Item, Nib, Point, Question};
    use crate::theme::INK;

    fn blank() -> Note {
        let mut n = Note::blank(7, "test", INK);
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        n.items_mut().push(stroke(40.0, 50.0));
        n
    }

    fn stroke(x: f32, y: f32) -> Item {
        let points = vec![Point { x, y, r: 2.0 }, Point { x: x + 60.0, y, r: 2.0 }];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        item
    }

    fn move_ink(n: &mut Note, x: f32) {
        let items = n.items_mut();
        let Body::Ink { points, .. } = &mut items[0].body else { panic!("ink") };
        for p in points {
            p.x += x;
        }
        items[0].bounds.x += x;
    }

    #[test]
    fn one_settled_edit_makes_one_job() {
        let mut n = blank();
        let mut s = Scheduler::new();
        s.set_pause(0.3);
        s.frame(Some(&n), 0.0);
        assert!(s.take().is_empty());
        move_ink(&mut n, 10.0);
        s.ink_changed(Some(&n), 0.1);
        s.frame(Some(&n), 0.25);
        assert!(s.take().is_empty());
        move_ink(&mut n, 10.0);
        s.ink_changed(Some(&n), 0.2);
        s.frame(Some(&n), 0.4);
        assert!(s.take().is_empty());
        s.frame(Some(&n), 0.5);
        let jobs = s.take();
        assert_eq!(jobs.len(), 1);
        assert_eq!(jobs[0].question, 0);
        assert_eq!(jobs[0].fingerprint, n.lines(0)[0].fingerprint);
    }

    #[test]
    fn a_stale_job_is_replaced_not_added() {
        let mut n = blank();
        let mut s = Scheduler::new();
        s.set_pause(0.2);
        s.frame(Some(&n), 0.0);
        move_ink(&mut n, 10.0);
        s.ink_changed(Some(&n), 0.1);
        s.frame(Some(&n), 0.35);
        let old = s.jobs[0].fingerprint;
        move_ink(&mut n, 10.0);
        s.ink_changed(Some(&n), 0.4);
        s.frame(Some(&n), 0.65);
        let jobs = s.take();
        assert_eq!(jobs.len(), 1);
        assert_ne!(jobs[0].fingerprint, old);
        assert_eq!(jobs[0].fingerprint, n.lines(0)[0].fingerprint);
    }

    #[test]
    fn undo_and_redo_back_to_the_same_ink_emits_again() {
        let mut n = blank();
        let mut s = Scheduler::new();
        s.set_pause(0.2);
        s.frame(Some(&n), 0.0);
        move_ink(&mut n, 10.0);
        s.ink_changed(Some(&n), 0.1);
        s.frame(Some(&n), 0.35);
        let first = s.take();
        assert_eq!(first.len(), 1);
        let fingerprint = first[0].fingerprint;
        // Undo takes the ink back to a state that was seen before; redo
        // restores the checked ink exactly. Neither may be treated as
        // already read just because its fingerprint was scheduled once.
        move_ink(&mut n, -10.0);
        s.ink_changed(Some(&n), 0.4);
        s.frame(Some(&n), 0.65);
        let _ = s.take();
        move_ink(&mut n, 10.0);
        s.ink_changed(Some(&n), 0.7);
        s.frame(Some(&n), 0.95);
        let jobs = s.take();
        assert_eq!(jobs.len(), 1, "the redone ink is scheduled again");
        assert_eq!(jobs[0].fingerprint, fingerprint);
    }

    #[test]
    fn an_edit_emits_only_the_changed_question() {
        let mut n = blank();
        n.questions.push(Question { frame: rect(20.0, 300.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        let mut second = stroke(40.0, 350.0);
        second.question = Some(1);
        n.items_mut().push(second);
        let mut s = Scheduler::new();
        s.set_pause(0.2);
        s.frame(Some(&n), 0.0);
        let items = n.items_mut();
        let Body::Ink { points, .. } = &mut items[1].body else { panic!("ink") };
        for p in points {
            p.x += 10.0;
        }
        items[1].bounds.x += 10.0;
        s.ink_changed(Some(&n), 0.1);
        s.frame(Some(&n), 0.35);
        let jobs = s.take();
        assert_eq!(jobs.len(), 1, "the settled sibling is not reread");
        assert_eq!(jobs[0].question, 1);
    }

    #[test]
    fn opening_another_note_drops_old_jobs() {
        let mut a = blank();
        let mut b = Note::blank(8, "other", INK);
        b.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        let mut s = Scheduler::new();
        s.set_pause(0.1);
        s.frame(Some(&a), 0.0);
        move_ink(&mut a, 10.0);
        s.ink_changed(Some(&a), 0.0);
        s.frame(Some(&a), 0.2);
        assert_eq!(s.jobs.len(), 1);
        s.frame(Some(&b), 0.3);
        assert!(s.take().is_empty());
    }

    #[test]
    fn attaching_or_changing_a_premise_re_emits_settled_ink_and_cancels_stale_jobs() {
        use crate::model::{PageText, SpanText};
        let mut n = blank();
        n.pages[0].back = Some(1);
        n.pages[0].text = Some(PageText {
            spans: vec![
                SpanText { text: "2x + 6 = 14".into(), region: rect(24.0, 24.0, 200.0, 24.0) },
                SpanText { text: "3x + 6 = 15".into(), region: rect(24.0, 52.0, 200.0, 24.0) },
            ],
            fingerprint: 77,
        });
        let mut s = Scheduler::new();
        s.set_pause(0.2);
        // Prime settled ink with no premise.
        s.frame(Some(&n), 0.0);
        assert!(s.take().is_empty());

        // Attaching a premise to already-settled ink must schedule a read even
        // though the stroke fingerprints themselves did not change.
        n.set_premise(0, 0).expect("valid premise 0");
        s.ink_changed(Some(&n), 0.1);
        s.frame(Some(&n), 0.35);
        assert_eq!(s.jobs.len(), 1, "premise attach emits a fresh job");
        let first_stamp = s.jobs[0].stamp;

        // Changing the premise again while the previous job is still queued
        // must supersede the stale job and re-emit with the new stamp.
        n.set_premise(0, 1).expect("valid premise 1");
        s.ink_changed(Some(&n), 0.4);
        assert!(s.jobs.is_empty(), "stale job for old premise is cancelled immediately");
        s.frame(Some(&n), 0.65);
        let jobs = s.take();
        assert_eq!(jobs.len(), 1, "updated premise emits a fresh job");
        assert_ne!(jobs[0].stamp, first_stamp);
        assert_eq!(jobs[0].stamp, stamp(&n, 0));
    }
}
