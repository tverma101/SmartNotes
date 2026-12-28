//! Locked notes, and the number pad that opens them.
use crate::app::*;
use crate::draw::{rect, Face, EDGE};
use crate::icons::*;
use crate::theme::*;
use serde::{Deserialize, Serialize};

const LONG: usize = 4;

/// A PIN, stirred so it isn't lying about in plain sight. There are only ten
/// thousand of them, so this stops a glance at the file, not an attack on it.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Pin {
    salt: u64,
    hash: u64,
}

impl Pin {
    fn new(digits: &str) -> Pin {
        let time = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
        let salt = time.map_or(7, |t| t.as_nanos() as u64);
        Pin { salt, hash: stir(salt, digits) }
    }
    fn is(&self, digits: &str) -> bool {
        stir(self.salt, digits) == self.hash
    }
}

fn stir(salt: u64, digits: &str) -> u64 {
    let mut h = 0xcbf29ce484222325 ^ salt;
    for _ in 0..20_000 {
        for b in digits.bytes().chain(salt.to_le_bytes()) {
            h = (h ^ b as u64).wrapping_mul(0x100000001b3);
        }
    }
    h
}

/// What the PIN is for.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Goal {
    Open(usize),
    Lock(usize),
    Unlock(usize),
    Set,
    Drop,
    Backup,
}

enum Stage {
    Check,
    New,
    Again(String),
}

pub(crate) struct Pad {
    goal: Goal,
    stage: Stage,
    typed: String,
    wrong: &'static str,
}

impl App {
    pub(crate) fn ask_pin(&mut self, goal: Goal) {
        let stage = match (self.shelf.prefs.pin, goal) {
            (None, Goal::Set | Goal::Lock(_)) => Stage::New,
            // If the library was lost, the notes must stay recoverable, but
            // do not silently open or export a note still marked locked.
            (None, Goal::Open(_) | Goal::Unlock(_) | Goal::Backup) => {
                return self.say("Set a PIN in Lock settings first");
            }
            (None, Goal::Drop) => return self.granted(goal),
            _ => Stage::Check,
        };
        self.pad = Some(Pad { goal, stage, typed: String::new(), wrong: "" });
        self.dirty = true;
    }

    pub(crate) fn lock_note(&mut self, i: usize) {
        if self.notes[i].locked {
            // Already inside, so already asked.
            let goal = Goal::Unlock(i);
            if self.screen == Screen::Note(i) { self.granted(goal) } else { self.ask_pin(goal) }
        } else if self.shelf.prefs.pin.is_some() {
            self.granted(Goal::Lock(i));
        } else {
            self.ask_pin(Goal::Lock(i));
        }
    }

    fn granted(&mut self, goal: Goal) {
        self.pad = None;
        match goal {
            Goal::Open(i) => self.open(i),
            Goal::Lock(i) | Goal::Unlock(i) => {
                let on = matches!(goal, Goal::Lock(_));
                self.notes[i].locked = on;
                self.touch(i);
                self.say(if on { "Locked" } else { "Unlocked" });
            }
            Goal::Set => self.say("PIN saved"),
            Goal::Backup => self.backup_notes(),
            Goal::Drop => {
                self.shelf.prefs.pin = None;
                self.shelf_changed();
                for i in 0..self.notes.len() {
                    if self.notes[i].locked {
                        self.notes[i].locked = false;
                        self.touch(i);
                    }
                }
                self.say("PIN removed");
            }
        }
    }

    /// The tablet's own lock says it's really them, so a forgotten PIN can go.
    pub fn owner_here(&mut self) {
        match &mut self.pad {
            Some(Pad { goal: Goal::Drop, .. }) => self.granted(Goal::Drop),
            Some(p) => (p.stage, p.typed, p.wrong) = (Stage::New, String::new(), ""),
            None => {}
        }
        self.dirty = true;
    }

    /// Digits from a real keyboard.
    pub(crate) fn pad_key(&mut self, c: char) {
        match c {
            '0'..='9' => self.tap_pad(Hit::Digit(c as u8 - b'0')),
            '\u{8}' => self.tap_pad(Hit::DigitBack),
            '\u{1b}' => self.tap_pad(Hit::Dismiss),
            _ => {}
        }
    }

    pub(crate) fn tap_pad(&mut self, h: Hit) {
        self.dirty = true;
        let Some(p) = &mut self.pad else { return };
        match h {
            Hit::Digit(d) => {
                p.wrong = "";
                p.typed.push((b'0' + d) as char);
                if p.typed.len() == LONG {
                    self.pad_full();
                }
            }
            Hit::DigitBack => {
                p.typed.pop();
            }
            Hit::Forgot => self.asks.push(Ask::Owner),
            Hit::Dismiss => self.pad = None,
            _ => {}
        }
    }

    fn pad_full(&mut self) {
        let Some(p) = &mut self.pad else { return };
        let (typed, goal) = (std::mem::take(&mut p.typed), p.goal);
        match &p.stage {
            Stage::Check if !self.shelf.prefs.pin.is_some_and(|k| k.is(&typed)) => p.wrong = "Wrong PIN",
            Stage::Check if goal == Goal::Set => p.stage = Stage::New,
            Stage::Check => self.granted(goal),
            Stage::New => p.stage = Stage::Again(typed),
            Stage::Again(first) if *first != typed => (p.stage, p.wrong) = (Stage::New, "Those didn't match"),
            Stage::Again(_) => {
                self.shelf.prefs.pin = Some(Pin::new(&typed));
                self.shelf_changed();
                self.save();
                self.granted(goal);
            }
        }
    }

    pub(crate) fn draw_pad(&mut self) {
        let Some(p) = &self.pad else { return };
        let (title, forgot) = match p.stage {
            Stage::Check if p.goal == Goal::Backup => ("PIN to export backup", self.can.owner),
            Stage::Check => ("Enter your PIN", self.can.owner),
            Stage::New => ("Choose a screen PIN", false),
            Stage::Again(_) => ("Enter it again", false),
        };
        let creating = !matches!(p.stage, Stage::Check);
        let (n, wrong) = (p.typed.len(), p.wrong);
        let all = rect(0.0, 0.0, self.w, self.h);
        self.scene.ui.fill(all, alpha(INK, 0.45));
        self.hit(all, Hit::Dismiss);
        const KEY: f32 = 76.0;
        let full_w: f32 = 3.0 * KEY + 56.0 + 24.0;
        let extra = if creating { 24.0 } else { 0.0 };
        let full_h: f32 = 112.0 + extra + 4.0 * 68.0 + if forgot { 60.0 } else { 20.0 };
        let w = full_w.min((self.w - 16.0).max(180.0));
        let h = full_h.min((self.h - 16.0).max(240.0));
        let sx = (w / full_w).min(1.0);
        let sy = (h / full_h).min(1.0);
        let pad_x = 28.0 * sx;
        let gap_x = 12.0 * sx;
        let key_w = ((w - 2.0 * pad_x - 2.0 * gap_x) / 3.0).max(20.0);
        let top_h = (104.0 + extra) * sy;
        let foot_h = (if forgot { 60.0 } else { 20.0 }) * sy;
        let row_h = ((h - top_h - foot_h) / 4.0).max(24.0);
        let key_h = (row_h - 10.0 * sy).max(20.0);
        let b = rect(((self.w - w) / 2.0).max(8.0).round(), ((self.h - h) / 2.0).max(8.0).round(), w, h);
        let l = &mut self.scene.ui;
        l.raised(b, 20.0, CARD);
        self.hit(b, Hit::Chrome);
        let l = &mut self.scene.ui;
        let t = &mut self.scene.text;
        let cx = b.x + w / 2.0;
        let (said, c) = if wrong.is_empty() { (title, TEXT) } else { (wrong, BAD) };
        let said = t.fit(Face::SemiBold, 19.0, said, (w - 32.0).max(24.0));
        l.text_mid(t, Face::SemiBold, 19.0, cx, b.y + 44.0 * sy, c, &said);
        if creating {
            let size = (13.0 * sy).max(9.0);
            let warning = t.fit(Face::Regular, size, "Not file or backup encryption", (w - 32.0).max(24.0));
            l.text_mid(t, Face::Regular, size, cx, b.y + 64.0 * sy, SOFT, &warning);
        }
        for i in 0..LONG {
            let r = rect(cx - 47.0 + i as f32 * 26.0, b.y + (66.0 + extra) * sy, 16.0, 16.0);
            let on = i < n;
            l.round(r, 8.0, EDGE, if on { PICK } else { CARD }, TEXT);
        }
        let keys = [Some(1), Some(2), Some(3), Some(4), Some(5), Some(6), Some(7), Some(8), Some(9), None, Some(0), None];
        for (i, k) in keys.into_iter().enumerate() {
            let r = rect(b.x + pad_x + (i % 3) as f32 * (key_w + gap_x), b.y + top_h + (i / 3) as f32 * row_h, key_w, key_h);
            let l = &mut self.scene.ui;
            match k {
                Some(d) => {
                    l.card(r, 14.0);
                    l.text_mid(&mut self.scene.text, Face::SemiBold, 22.0, r.x + key_w / 2.0, r.y + key_h * 0.64, TEXT, &d.to_string());
                    self.hit(r, Hit::Digit(d));
                }
                None if i == 11 => {
                    icon(l, BACK, r.x + key_w / 2.0, r.y + key_h / 2.0, 1.0, TEXT);
                    self.hit(r, Hit::DigitBack);
                }
                None => {
                    let cancel = self.scene.text.fit(Face::Regular, 16.0, "Cancel", (key_w - 4.0).max(16.0));
                    l.text_mid(&mut self.scene.text, Face::Regular, 16.0, r.x + key_w / 2.0, r.y + key_h * 0.6, SOFT, &cancel);
                    self.hit(r, Hit::Dismiss);
                }
            }
        }
        if forgot {
            let fh = (48.0f32 * sy).max(24.0);
            let r = rect(b.x + 24.0, b.bottom() - foot_h, (w - 48.0).max(40.0), fh);
            self.scene.ui.text_mid(&mut self.scene.text, Face::Regular, 16.0, cx, r.y + fh * 0.6, SOFT, "Forgot it?");
            self.hit(r, Hit::Forgot);
        }
    }

    // ---- are you sure? ----

    pub(crate) fn draw_sure(&mut self) {
        let Some(s) = self.sure else { return };
        let (title, sub, go, hit) = match s {
            Sure::EmptyTrash => ("Empty the trash?".to_string(), "Its notes will be gone for good.", "Empty", Hit::EmptyTrash),
            Sure::DestroyPicked => ("Delete these notes?".to_string(), "They will be gone for good.", "Delete", Hit::DestroyPicked),
            Sure::Destroy(i) => (format!("Delete {}?", self.notes[i].name), "It will be gone for good.", "Delete", Hit::Destroy(i)),
            Sure::DropFolder(i) => (format!("Remove {}?", self.shelf.folders[i].name), "Its notes will be in All notes.", "Remove", Hit::DropFolder(i)),
            Sure::DropClip(i, k) => (format!("Delete recording {}?", k + 1), "It will be gone for good.", "Delete", Hit::DropClipSure(i, k)),
            Sure::ResetSettings => ("Reset settings?".into(), "Your notes, pens and PIN stay.", "Reset", Hit::ResetSettings),
            Sure::DropPin => ("Remove your PIN?".into(), "Every locked note will be unlocked.", "Remove", Hit::DropPin),
            Sure::ClearProgress => ("Clear progress history?".into(), "Checked-line counts for every topic will be gone. Your notes stay.", "Clear", Hit::ClearProgress),
            Sure::DeleteReader => ("Delete the reader?".into(), "Handwriting reading turns off and lines stay grey. You can download it again.", "Delete", Hit::ReaderDelete),
        };
        let all = rect(0.0, 0.0, self.w, self.h);
        self.scene.ui.fill(all, alpha(INK, 0.45));
        self.hit(all, Hit::Dismiss);
        let w = 420f32.min(self.w - 40.0);
        let b = rect(((self.w - w) / 2.0).round(), (self.h * 0.34).round(), w, 178.0);
        let l = &mut self.scene.ui;
        l.raised(b, 18.0, CARD);
        self.hit(b, Hit::Chrome);
        let l = &mut self.scene.ui;
        let t = &mut self.scene.text;
        let title = t.fit(Face::SemiBold, 20.0, &title, w - 56.0);
        l.text(t, Face::SemiBold, 20.0, b.x + 28.0, b.y + 46.0, TEXT, &title);
        l.text(t, Face::Regular, 17.0, b.x + 28.0, b.y + 78.0, SOFT, sub);
        for (k, (name, hit)) in [("Cancel", Hit::Dismiss), (go, hit)].into_iter().enumerate() {
            let c = rect(b.x + 16.0 + k as f32 * (w - 24.0) / 2.0, b.bottom() - 66.0, (w - 40.0) / 2.0, 48.0);
            let l = &mut self.scene.ui;
            if k == 1 {
                l.chosen(c, 12.0);
            } else {
                l.card(c, 12.0);
            }
            l.text_mid(&mut self.scene.text, Face::SemiBold, 17.0, c.x + c.w / 2.0, c.y + 30.0, if k == 1 { CARD } else { TEXT }, name);
            self.hit(c, hit);
        }
    }
}
