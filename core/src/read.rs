//! Schedules line reads after a pen pause.
//!
//! Jobs are only issued for a line whose stable fingerprint has not been read.
//! A line still being written keeps pushing the pause back, so one settled
//! version produces one job. No reader, network or persistent result lives
//! here.

use crate::model::{Id, Note};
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
    let mut h = 0xcbf2_9ce4_8422_2325;
    for line in note.lines(q) {
        h ^= line.fingerprint;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

pub struct Scheduler {
    pause: f64,
    due: Option<(Id, f64)>,
    open: Option<Id>,
    seen: HashMap<(Id, usize), HashSet<u64>>,
    jobs: Vec<Job>,
}

impl Default for Scheduler {
    fn default() -> Self {
        Self::new()
    }
}

impl Scheduler {
    pub fn new() -> Self {
        Scheduler { pause: 0.8, due: None, open: None, seen: HashMap::new(), jobs: Vec::new() }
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

    /// Opening saved work schedules fresh checks of its handwritten questions.
    pub(crate) fn reopen(&mut self, note: &Note, now: f64) {
        self.open = Some(note.id);
        self.jobs.clear();
        self.seen.retain(|(id, _), _| *id != note.id);
        let mut has_ink = false;
        for item in note.live_items().filter(|item| item.is_writing()) {
            if let Some(q) = item.question.filter(|&q| note.questions.get(q).is_some_and(|question| question.alive && question.script.is_none())) {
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
            let seen = self.seen.entry(key).or_default();
            let stamp = stamp(n, q);
            for line in n.lines(q) {
                if seen.insert(line.fingerprint) {
                    self.jobs.push(Job {
                        note: n.id,
                        question: q,
                        top: line.top,
                        bottom: line.bottom,
                        left: line.left,
                        right: line.right,
                        fingerprint: line.fingerprint,
                        stamp,
                    });
                }
            }
        }
    }

    pub(crate) fn retry_question(&mut self, job: &Job) {
        if let Some(seen) = self.seen.get_mut(&(job.note, job.question)) {
            seen.clear();
        }
    }

    /// A newly framed question may already contain ink that was outside it.
    pub(crate) fn reframe(&mut self, note: Id, question: usize) {
        self.seen.entry((note, question)).or_default().clear();
    }

    /// Existing ink is context, not a new edit: seed it without reading it.
    fn prime(&mut self, n: &Note) {
        for q in n.alive() {
            self.seen.entry((n.id, q)).or_insert_with(|| n.lines(q).iter().map(|l| l.fingerprint).collect());
        }
    }

    fn cancel_stale(&mut self, n: &Note) {
        if self.jobs.is_empty() {
            return;
        }
        let current: HashSet<(usize, u64)> = n
            .alive()
            .flat_map(|q| n.lines(q).into_iter().map(move |l| (q, l.fingerprint)))
            .collect();
        let stale: Vec<(usize, u64)> = self
            .jobs
            .iter()
            .filter(|j| j.note == n.id && !current.contains(&(j.question, j.fingerprint)))
            .map(|j| (j.question, j.fingerprint))
            .collect();
        self.jobs.retain(|j| j.note != n.id || current.contains(&(j.question, j.fingerprint)));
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
        n.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false });
        n.items.push(stroke(40.0, 50.0));
        n
    }

    fn stroke(x: f32, y: f32) -> Item {
        let points = vec![Point { x, y, r: 2.0 }, Point { x: x + 60.0, y, r: 2.0 }];
        let mut item = Item::ink(points, Nib::Ball, INK);
        item.question = Some(0);
        item
    }

    fn move_ink(n: &mut Note, x: f32) {
        let Body::Ink { points, .. } = &mut n.items[0].body else { panic!("ink") };
        for p in points {
            p.x += x;
        }
        n.items[0].bounds.x += x;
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
    fn opening_another_note_drops_old_jobs() {
        let mut a = blank();
        let mut b = Note::blank(8, "other", INK);
        b.questions.push(Question { frame: rect(20.0, 20.0, 300.0, 200.0), alive: true, script: None, completed: false, formatted: false });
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
}
