//! Settings: what there is to set, and the pages it's set on.
use crate::app::*;
use crate::chrome::on_pick;
use crate::draw::{rect, Face, EDGE};
use crate::icons::*;
use crate::lock::{Goal, Pin};
use crate::model::{Nib, Template};
use crate::paper::rule;
use crate::store::{self, View};
use crate::theme::*;
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum Theme {
    #[default]
    Light,
    Dark,
    /// Whatever the tablet is.
    Tablet,
}

/// What the button on the pen does.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum Button {
    #[default]
    Erase,
    Select,
    Highlight,
    Nothing,
}

/// A pen kept for later.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Saved {
    pub nib: Nib,
    pub color: Rgba,
    pub size: u8,
}

pub const MOST_PENS: usize = 5;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Prefs {
    pub theme: Theme,
    /// Paper for new notes.
    pub template: Template,
    pub tint: u8,
    /// New notes are named after the day.
    pub dated: bool,
    pub button: Button,
    /// Holding the pen still tidies a shape.
    pub tidy: bool,
    /// Straighten graphs as they're drawn.
    pub graphs: bool,
    /// Tools leave while the pen is down.
    pub hide: bool,
    /// How much to smooth an unsteady hand.
    pub steady: u8,
    /// How much to neaten each pen stroke as it lifts; 0 is off.
    pub neaten: u8,
    /// Two fingers don't zoom.
    pub still: bool,
    /// Keep the screen on in a note.
    pub awake: bool,
    pub stars_first: bool,
    pub cards: u8,
    /// Days until the trash empties itself. 0 is never.
    pub keep: u16,
    pub pin: Option<Pin>,
    /// Show the answer on a wrong line, not just a hint.
    pub answers: bool,
    /// Handwriting reading stays on in a later launch when a reader bundle
    /// is installed. Turning it off keeps the downloaded files.
    pub reader_on: bool,
    /// How thick the marks are.
    pub bar: u8,
    /// Blue and orange in place of green and red.
    pub safe: bool,
    /// Solved questions pop.
    pub party: bool,
    /// Typed sums show what they come to.
    pub sums: bool,
    /// A new worksheet gets its questions boxed.
    pub find: bool,
    /// Keep a private history of checked lines, on this tablet only.
    /// On unless turned off; an old shelf without the field means on.
    #[serde(default = "progress_default")]
    pub progress: bool,
    /// A handwritten sum ending in a bare '=' shows its answer.
    #[serde(default)]
    pub live_sums: bool,
    /// Each boxed question gets working room under its print.
    pub room: bool,
    pub pens: Vec<Saved>,
    /// Colours mixed lately.
    pub inks: Vec<Rgba>,
}

fn progress_default() -> bool {
    true
}

impl Default for Prefs {
    fn default() -> Self {
        Prefs {
            theme: Theme::Light,
            template: Template::Dots,
            tint: 0,
            dated: false,
            button: Button::Erase,
            tidy: true,
            graphs: true,
            hide: false,
            steady: 0,
            neaten: crate::neaten::DEFAULT,
            still: false,
            awake: false,
            stars_first: false,
            cards: 1,
            keep: 30,
            pin: None,
            answers: false,
            reader_on: true,
            bar: 1,
            safe: false,
            party: true,
            sums: true,
            find: true,
            progress: true,
            live_sums: false,
            room: true,
            pens: Vec::new(),
            inks: Vec::new(),
        }
    }
}

/// A change to one setting. Those with nothing to choose flip.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Set {
    Theme(Theme),
    Template(Template),
    Tint(u8),
    Dated(bool),
    Button(Button),
    Tidy,
    Graphs,
    Hide,
    Steady(u8),
    Neaten(u8),
    Still,
    Awake,
    StarsFirst,
    Cards(u8),
    Keep(u16),
    Answers(bool),
    Bar(u8),
    Safe,
    Party,
    Sums,
    Find,
    Progress,
    LiveSums,
    Room,
    Finger,
    /// Sort the other way round.
    Flipped,
    Sort(store::Sort),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Topic {
    Ai,
    Look,
    Writing,
    Notes,
    Lock,
    Backup,
    About,
}

pub const TOPICS: [Topic; 7] = [Topic::Ai, Topic::Look, Topic::Writing, Topic::Notes, Topic::Lock, Topic::Backup, Topic::About];

impl Topic {
    fn face(self) -> (Icon, &'static str, &'static str) {
        match self {
            Topic::Ai => (SPARK, "SmartNotes AI", "AI"),
            Topic::Look => (GRID, "Look", "Look"),
            Topic::Writing => (PEN, "Writing", "Writing"),
            Topic::Notes => (NOTE, "New notes", "Notes"),
            Topic::Lock => (LOCK, "Lock", "Lock"),
            Topic::Backup => (VAULT, "Backup and trash", "Backup"),
            Topic::About => (INFO, "About", "About"),
        }
    }
}

/// What sits at the end of a row.
pub(crate) enum End {
    Switch(Set),
    Pick(Vec<(&'static str, Hit, bool)>),
    Go(Hit),
    Word(String),
    Soon,
}

pub(crate) struct Line {
    pub name: String,
    pub sub: String,
    pub end: End,
    /// A coloured square in front.
    pub dot: Option<Rgba>,
}

pub(crate) fn line(name: &str, sub: &str, end: End) -> Line {
    Line { name: name.into(), sub: sub.into(), end, dot: None }
}

/// The column rows go in, and how far down it we are.
pub(crate) struct Column {
    pub x: f32,
    pub y: f32,
    pub w: f32,
}

const RAIL: f32 = 272.0;
const CHIPS: f32 = 72.0;
const INSET: f32 = 24.0;

/// "3.4 MB"
fn size(bytes: u64) -> String {
    match bytes {
        0..1_000_000 => format!("{} KB", bytes.div_ceil(1000)),
        1_000_000..1_000_000_000 => format!("{:.1} MB", bytes as f64 / 1e6),
        _ => format!("{:.1} GB", bytes as f64 / 1e9),
    }
}

impl App {
    /// Whether a switch is on.
    pub(crate) fn is_on(&self, s: Set) -> bool {
        let p = &self.shelf.prefs;
        match s {
            Set::Tidy => p.tidy,
            Set::Graphs => p.graphs,
            Set::Hide => p.hide,
            Set::Still => p.still,
            Set::Awake => p.awake,
            Set::StarsFirst => p.stars_first,
            Set::Safe => p.safe,
            Set::Party => p.party,
            Set::Sums => p.sums,
            Set::Find => p.find,
            Set::Progress => p.progress,
            Set::LiveSums => p.live_sums,
            Set::Room => p.room,
            Set::Finger => self.shelf.kit.finger,
            Set::Flipped => self.shelf.flipped,
            _ => false,
        }
    }

    fn set(&mut self, s: Set) {
        let was = self.is_on(s);
        let p = &mut self.shelf.prefs;
        match s {
            Set::Theme(t) => p.theme = t,
            Set::Template(t) => p.template = t,
            Set::Tint(t) => p.tint = t,
            Set::Dated(d) => p.dated = d,
            Set::Button(b) => p.button = b,
            Set::Steady(k) => p.steady = k,
            Set::Neaten(k) => p.neaten = k,
            Set::Cards(k) => p.cards = k,
            Set::Keep(k) => p.keep = k,
            Set::Answers(a) => p.answers = a,
            Set::Bar(k) => p.bar = k,
            Set::Tidy => p.tidy ^= true,
            Set::Graphs => p.graphs ^= true,
            Set::Hide => p.hide ^= true,
            Set::Still => p.still ^= true,
            Set::Awake => p.awake ^= true,
            Set::StarsFirst => p.stars_first ^= true,
            Set::Safe => p.safe ^= true,
            Set::Party => p.party ^= true,
            Set::Sums => p.sums ^= true,
            Set::Find => p.find ^= true,
            Set::Progress => p.progress ^= true,
            Set::LiveSums => p.live_sums ^= true,
            Set::Room => p.room ^= true,
            Set::Finger => self.shelf.kit.finger ^= true,
            Set::Flipped => self.shelf.flipped ^= true,
            Set::Sort(s) => self.shelf.sort = s,
        }
        if was != self.is_on(s) {
            let mut e = Ease::at(was as u8 as f32);
            e.go(!was as u8 as f32, self.now, 0.16);
            self.flip = Some((s, e));
        }
        self.shelf_changed();
        if s == Set::Still {
            self.say(if self.shelf.prefs.still { "Zoom locked" } else { "Zoom unlocked" });
        }
    }

    pub(crate) fn tap_settings(&mut self, h: Hit) {
        match h {
            Hit::Settings(t) => self.open_settings(t),
            Hit::Set(s) => self.set(s),
            Hit::ChangePin => self.ask_pin(Goal::Set),
            Hit::DropPin => self.ask_pin(Goal::Drop),
            Hit::Backup => {
                // The archive includes retained pictures and recordings
                // even if a damaged note could not be loaded. A configured
                // PIN must protect the whole backup, not just visible notes.
                if self.shelf.prefs.pin.is_some() || self.notes.iter().any(|n| n.locked) {
                    self.ask_pin(Goal::Backup);
                } else {
                    self.backup_notes();
                }
            }
            Hit::Unpack => self.asks.push(Ask::Restore),
            Hit::ResetSettings => {
                let p = std::mem::take(&mut self.shelf.prefs);
                self.shelf.prefs = Prefs { pin: p.pin, pens: p.pens, inks: p.inks, ..Prefs::default() };
                self.shelf.kit.finger = false;
                self.shelf_changed();
                self.say("Settings reset");
            }
            Hit::ExplainerPreset(k) => self.pick_explainer_preset(k),
            Hit::ExplainerLoadModels => self.request_explainer_models(),
            Hit::ExplainerPickModel(k) => self.pick_explainer_model(k),
            Hit::ExplainerModelTab(k) => self.pick_explainer_model_tab(k),
            Hit::ExplainerModelFilter => {
                let current = self.explain_models_filter.clone();
                self.type_into(Field::ExplainerModelFilter, current);
            }
            Hit::ExplainerModelClearFilter => self.clear_explainer_model_filter(),
            Hit::ExplainerModelMore => self.more_explainer_models(),
            Hit::ExplainerCustom => {
                // A listed provider's address is no start for a custom one.
                let current = if self.explainer_preset_shown().is_some() {
                    String::new()
                } else {
                    self.explain_endpoint.clone().unwrap_or_else(|| self.explainer.base_url.clone())
                };
                self.explainer_error.clear();
                self.type_into(Field::ExplainerEndpoint, current);
            }
            Hit::ExplainerEndpoint => {
                let current = self
                    .explain_endpoint
                    .clone()
                    .unwrap_or_else(|| self.explainer.base_url.clone());
                self.explainer_error.clear();
                self.type_into(Field::ExplainerEndpoint, current);
            }
            Hit::ExplainerModel => {
                let current = self
                    .explain_model
                    .clone()
                    .unwrap_or_else(|| self.explainer.model.clone());
                self.explainer_error.clear();
                self.type_into(Field::ExplainerModel, current);
            }
            Hit::ExplainerKey => {
                // A saved key is never shown again, so this starts empty.
                self.explainer_error.clear();
                self.type_into(Field::ExplainerKey, String::new());
            }
            Hit::ExplainerSaveSettings => self.save_explainer_settings(),
            Hit::ExplainerRemoveKey => self.remove_explainer_key(),
            Hit::ReaderDownload => self.start_reader_download(),
            Hit::ReaderDownloadCancel => self.cancel_reader_download(),
            Hit::ReaderEnable => self.enable_reader(),
            Hit::ReaderDisable => self.disable_reader(),
            Hit::ReaderDelete => self.delete_reader(),
            Hit::PlayDemo => self.play_demo(),
            Hit::GoQuestion(n, q) => {
                self.visit(n);
                if self.screen == Screen::Note(n) {
                    self.look_at(Some(q));
                }
            }
            _ => {}
        }
    }

    // ---- the page ----

    pub(crate) fn draw_settings(&mut self) {
        self.bare();
        let (w, h) = (self.w, self.h);
        let wide = w >= 900.0;
        let left = if wide { RAIL } else { 0.0 };
        let top = HEAD + if wide { 0.0 } else { CHIPS };
        let room = (w - left - 2.0 * INSET).min(720.0);
        let mut c = Column { x: (left + (w - left - room) / 2.0).round(), y: top + 12.0 - self.topic_y, w: room };
        let title = self.topic.face().1;
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 34.0, c.x, c.y + 40.0, TEXT, title);
        c.y += 64.0;
        match self.topic {
            Topic::Ai => self.draw_ai(&mut c),
            Topic::Look => self.draw_look(&mut c),
            Topic::Writing => self.draw_writing(&mut c),
            Topic::Notes => self.draw_new_notes(&mut c),
            Topic::Lock => self.draw_lock(&mut c),
            Topic::Backup => self.draw_backup(&mut c),
            Topic::About => self.draw_about(&mut c),
        }
        self.topic_tall = c.y + self.topic_y + 40.0;
        let most = (self.topic_tall - h).max(0.0);
        if self.topic_y > most {
            self.topic_y = most;
            self.dirty = true;
        }

        // The bar and the topics, over whatever scrolled under them.
        let l = &mut self.scene.ui;
        l.fill(rect(0.0, 0.0, w, top), BASE);
        l.fill(rect(0.0, top - EDGE, w, EDGE), TEXT);
        icon(l, BACK, 34.0, HEAD / 2.0, 1.05, TEXT);
        l.text(&mut self.scene.text, Face::SemiBold, 20.0, 64.0, HEAD / 2.0 + 7.0, TEXT, "Settings");
        self.hit(rect(0.0, 0.0, w, top), Hit::Chrome);
        self.hit(rect(8.0, 6.0, 52.0, 52.0), Hit::Home);
        if wide {
            let l = &mut self.scene.ui;
            l.fill(rect(0.0, HEAD, RAIL, h), BASE);
            l.fill(rect(RAIL - EDGE, HEAD - EDGE, EDGE, h), TEXT);
            self.hit(rect(0.0, HEAD, RAIL, h), Hit::Chrome);
        }
        for (i, t) in TOPICS.into_iter().enumerate() {
            let (glyph, name, short) = t.face();
            let on = t == self.topic;
            let face = if on { Face::SemiBold } else { Face::Regular };
            let l = &mut self.scene.ui;
            let r = if wide {
                let r = rect(12.0, HEAD + 14.0 + i as f32 * 56.0, RAIL - 24.0, 50.0);
                if on {
                    l.chosen(r, 14.0);
                }
                icon(l, glyph, r.x + 28.0, r.y + 25.0, 0.95, on_pick(on));
                l.text(&mut self.scene.text, face, 17.0, r.x + 56.0, r.y + 31.0, on_pick(on), name);
                r
            } else {
                let cell = (w - 16.0) / TOPICS.len() as f32;
                let r = rect(8.0 + i as f32 * cell, HEAD, cell, CHIPS - 8.0);
                if on {
                    l.chosen(r.grow(-2.0), 12.0);
                }
                icon(l, glyph, r.x + cell / 2.0, r.y + 24.0, 0.85, on_pick(on));
                l.text_mid(&mut self.scene.text, face, 13.0, r.x + cell / 2.0, r.y + 52.0, on_pick(on), short);
                r
            };
            self.hit(r, Hit::Settings(t));
        }
    }

    /// A card of rows, with a small heading.
    pub(crate) fn group(&mut self, c: &mut Column, name: &str, lines: Vec<Line>) {
        const PAD: f32 = 20.0;
        if !name.is_empty() {
            self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.0, c.x + 4.0, c.y + 18.0, SOFT, name);
            c.y += 32.0;
        }
        // How much room each row's end takes, how tall the row is, and its small print.
        let t = &self.scene.text;
        let plans: Vec<(f32, f32, bool, Vec<String>)> = lines
            .iter()
            .map(|l| {
                let end = match &l.end {
                    End::Switch(_) => 52.0,
                    End::Pick(v) => v.iter().map(|p| t.width(Face::SemiBold, 15.0, p.0) + 28.0).fold(64.0, f32::max) * v.len() as f32,
                    End::Go(_) => 16.0,
                    End::Word(s) => t.width(Face::Regular, 16.0, s),
                    End::Soon => t.width(Face::Regular, 14.0, "Not ready yet") + 24.0,
                };
                // Choices that would squeeze the words go underneath.
                let under = matches!(l.end, End::Pick(_)) && end > c.w * 0.52;
                let dot = if l.dot.is_some() { 28.0 } else { 0.0 };
                let room = c.w - 2.0 * PAD - dot - if under { 0.0 } else { end + 20.0 };
                let sub = if l.sub.is_empty() { Vec::new() } else { t.wrap(Face::Regular, 15.0, &l.sub, room) };
                let words = 22.0 + sub.len() as f32 * 21.0;
                (end.min(c.w - 2.0 * PAD), (words + 34.0).max(60.0) + if under { 54.0 } else { 0.0 }, under, sub)
            })
            .collect();
        let all = rect(c.x, c.y, c.w, plans.iter().map(|p| p.1).sum());
        self.scene.ui.card(all, 16.0);
        let mut y = c.y;
        for (i, (line, (end, h, under, sub))) in lines.into_iter().zip(plans).enumerate() {
            let r = rect(c.x, y, c.w, h);
            let l = &mut self.scene.ui;
            let t = &mut self.scene.text;
            if i > 0 {
                l.fill(rect(r.x + PAD, y, r.w - 2.0 * PAD, 1.0), LINE);
            }
            let words = 22.0 + sub.len() as f32 * 21.0;
            let band = if under { h - 54.0 } else { h };
            let mut x = r.x + PAD;
            let mid = y + band / 2.0;
            if let Some(dot) = line.dot {
                l.round(rect(x, mid - 7.0, 14.0, 14.0), 4.0, 0.0, dot, dot);
                x += 28.0;
            }
            let soft = matches!(line.end, End::Soon);
            let first = mid - words / 2.0 + 17.0;
            let name = t.fit(Face::SemiBold, 17.0, &line.name, r.right() - PAD - x - if under { 0.0 } else { end + 12.0 });
            l.text(t, Face::SemiBold, 17.0, x, first, if soft { SOFT } else { TEXT }, &name);
            for (k, s) in sub.iter().enumerate() {
                l.text(t, Face::Regular, 15.0, x, first + 22.0 + k as f32 * 21.0, SOFT, s.trim_end());
            }
            let right = r.right() - PAD;
            match line.end {
                End::Switch(s) => {
                    let k = match self.flip {
                        Some((f, e)) if f == s => e.now(self.now),
                        _ => self.is_on(s) as u8 as f32,
                    };
                    let b = rect(right - 52.0, mid - 15.0, 52.0, 30.0);
                    let l = &mut self.scene.ui;
                    let on = k > 0.5;
                    l.round(b, 15.0, EDGE, if on { PICK } else { LINE }, TEXT);
                    let knob = rect(b.x + 5.0 + 22.0 * k, b.y + 5.0, 20.0, 20.0);
                    l.round(knob, 10.0, EDGE, CARD, TEXT);
                    self.hit(r, Hit::Set(s));
                }
                End::Pick(v) => {
                    let b = if under { rect(r.x + PAD, r.bottom() - 60.0, r.w - 2.0 * PAD, 42.0) } else { rect(right - end, mid - 21.0, end, 42.0) };
                    self.choices(b, &v);
                }
                End::Go(hit) => {
                    icon(&mut self.scene.ui, NEXT, right - 8.0, mid, 0.75, TEXT);
                    self.hit(r, hit);
                }
                End::Word(s) => {
                    self.scene.ui.text(&mut self.scene.text, Face::Regular, 16.0, right - end, mid + 6.0, SOFT, &s);
                }
                End::Soon => {
                    let b = rect(right - end, mid - 14.0, end, 28.0);
                    let l = &mut self.scene.ui;
                    l.round(b, 14.0, 1.0, CARD, IDLE);
                    l.text_mid(&mut self.scene.text, Face::Regular, 14.0, b.x + end / 2.0, mid + 5.0, SOFT, "Not ready yet");
                }
            }
            y += h;
        }
        c.y = all.bottom() + 28.0;
    }

    /// Small print, over as many lines as it needs.
    pub(crate) fn note_under(&mut self, c: &mut Column, s: &str) {
        for s in self.scene.text.wrap(Face::Regular, 15.0, s, c.w - 8.0) {
            self.scene.ui.text(&mut self.scene.text, Face::Regular, 15.0, c.x + 4.0, c.y + 10.0, SOFT, s.trim_end());
            c.y += 21.0;
        }
        c.y += 18.0;
    }

    fn draw_look(&mut self, c: &mut Column) {
        let p = &self.shelf.prefs;
        let (theme, cards, view, night) = (p.theme, p.cards, self.shelf.view, self.can.dark);
        let mut all = vec![("Light", Theme::Light), ("Dark", Theme::Dark)];
        if night {
            all.push(("Match tablet", Theme::Tablet));
        }
        // A little window for each.
        let gap = 16.0;
        let w = ((c.w - gap * 2.0) / 3.0).min(220.0);
        let h = (w * 0.62).round();
        for (i, (name, t)) in all.into_iter().enumerate() {
            let on = t == theme;
            let r = rect(c.x + i as f32 * (w + gap), c.y, w, h);
            let l = &mut self.scene.ui;
            if on {
                l.block(r, 12.0);
            }
            // A hair off the app's own colours, so these stay as they are.
            for (k, dark) in [(0.0, t == Theme::Dark), (0.5, t != Theme::Light)] {
                let half = rect(r.x + r.w * k, r.y, r.w / 2.0, r.h);
                let (base, card, line) = if dark { (rgb(0x141815), rgb(0x1f2521), rgb(0xf1f5f1)) } else { (rgb(0xf4f6f2), rgb(0xfffffe), rgb(0x0a0e0b)) };
                l.fill(half, base);
                l.fill(rect(half.x, r.y + h * 0.2, half.w, 1.0), line);
                let m = half.w * 0.16;
                l.round(rect(half.x + m, r.y + h * 0.32, half.w - 2.0 * m, h * 0.46), 5.0, 1.0, card, line);
                l.round(rect(half.x + m, r.y + h * 0.85, half.w * 0.4, 4.0), 2.0, 0.0, line, line);
            }
            l.crop(r, 12.0, BASE, TEXT, on);
            l.text_mid(&mut self.scene.text, if on { Face::SemiBold } else { Face::Regular }, 16.0, r.x + w / 2.0, r.bottom() + 32.0, TEXT, name);
            self.hit(rect(r.x, r.y, w, h + 44.0), Hit::Set(Set::Theme(t)));
        }
        c.y += h + 68.0;
        let pick = |i: u8, name: &'static str| (name, Hit::Set(Set::Cards(i)), cards == i);
        let see = |v: View, name: &'static str| (name, Hit::Look(v), view == v);
        self.group(
            c,
            "Your notes",
            vec![
                line("Show as", "", End::Pick(vec![see(View::Grid, "Covers"), see(View::List, "List"), see(View::Blocks, "Blocks")])),
                line("Cover size", "", End::Pick(vec![pick(0, "Small"), pick(1, "Medium"), pick(2, "Large")])),
                line("Favorites first", "", End::Switch(Set::StarsFirst)),
            ],
        );
    }

    fn draw_writing(&mut self, c: &mut Column) {
        let p = &self.shelf.prefs;
        let (button, steady, neaten) = (p.button, p.steady, p.neaten);
        let b = |k: Button, name: &'static str| (name, Hit::Set(Set::Button(k)), button == k);
        let s = |k: u8, name: &'static str| (name, Hit::Set(Set::Steady(k)), steady == k);
        let neat = (0..crate::neaten::NAMES.len() as u8).map(|k| (crate::neaten::NAMES[k as usize], Hit::Set(Set::Neaten(k)), neaten == k)).collect();
        self.group(
            c,
            "Pen",
            vec![
                line("Pen button", "While you hold it down", End::Pick(vec![b(Button::Erase, "Erase"), b(Button::Select, "Select"), b(Button::Highlight, "Highlight"), b(Button::Nothing, "Nothing")])),
                line("Steady my lines", "The line trails the pen to even out a shaky hand", End::Pick(vec![s(0, "Off"), s(1, "Some"), s(2, "A lot")])),
                line("Neaten handwriting", "Smooths each stroke as you lift the pen", End::Pick(neat)),
                line("Tidy shapes", "Hold the pen still at the end of a line or shape", End::Switch(Set::Tidy)),
                line("Tidy graphs", "Rough axes and curves straighten themselves out", End::Switch(Set::Graphs)),
                line("Draw with a finger", "Two fingers still scroll", End::Switch(Set::Finger)),
            ],
        );
        let mut lines = vec![
            line("Hide tools while writing", "They come back when you stop", End::Switch(Set::Hide)),
            line("Lock zoom", "Two fingers scroll but don't zoom", End::Switch(Set::Still)),
        ];
        if self.can.awake {
            lines.push(line("Keep the screen on", "While a note is open", End::Switch(Set::Awake)));
        }
        self.group(c, "Page", lines);
    }

    fn draw_new_notes(&mut self, c: &mut Column) {
        let p = &self.shelf.prefs;
        let (template, tint, dated) = (p.template, p.tint, p.dated);
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.0, c.x + 4.0, c.y + 18.0, SOFT, "Paper");
        c.y += 32.0;
        let h = self.papers_tall(c.w - 32.0) + 16.0;
        self.scene.ui.card(rect(c.x, c.y, c.w, h), 16.0);
        self.papers(c.x + 16.0, c.y + 12.0, c.w - 32.0, h - 16.0, template, tint, |t| Hit::Set(Set::Template(t)), |k| Hit::Set(Set::Tint(k)));
        c.y += h + 28.0;
        let pick = |on: bool, name: &'static str| (name, Hit::Set(Set::Dated(on)), dated == on);
        self.group(c, "", vec![line("Name", "", End::Pick(vec![pick(false, "Untitled"), pick(true, "Today's date")]))]);
    }

    fn papers_tall(&self, w: f32) -> f32 {
        let rows = TEMPLATES.len().div_ceil(if w < 420.0 { 4 } else { 5 });
        rows as f32 * 112.0 + 76.0
    }

    /// Every kind of paper, and the colours it comes in.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn papers(&mut self, x: f32, y: f32, w: f32, h: f32, template: Template, tint: u8, pick: impl Fn(Template) -> Hit, dye: impl Fn(u8) -> Hit) {
        let cols = if w < 420.0 { 4 } else { 5 };
        let rows = TEMPLATES.len().div_ceil(cols) as f32;
        let natural = rows * 112.0 + 76.0;
        let sy = (h / natural).clamp(0.25, 1.0);
        let row_h = 112.0 * sy;
        let cell = w / cols as f32;
        let paper = TINTS[tint as usize % TINTS.len()];
        for (k, (t, name)) in TEMPLATES.into_iter().enumerate() {
            let on = t == template;
            let c = rect(x + (k % cols) as f32 * cell, y + (k / cols) as f32 * row_h, cell, (row_h - 4.0 * sy).max(8.0)).grow(-2.0);
            let label = self.scene.text.fit(if on { Face::SemiBold } else { Face::Regular }, 14.0, name, (c.w - 4.0).max(12.0));
            let l = &mut self.scene.ui;
            if on {
                l.chosen(c, 12.0);
            }
            let pw = 64.0f32.min((c.w - 6.0).max(8.0));
            let ph = (68.0 * sy).max(8.0);
            let r = rect(c.x + (c.w - pw) / 2.0, c.y + 7.0 * sy, pw, ph);
            l.fill(r, paper);
            let k = if matches!(t, Template::Cornell | Template::Music | Template::Todo | Template::Columns) { 0.058 } else { 0.36 };
            rule(l, r, t, k, paper);
            l.crop(r, (8.0 * sy).min(pw * 0.25), if on { PICK } else { CARD }, on_pick(on), false);
            l.text_mid(&mut self.scene.text, if on { Face::SemiBold } else { Face::Regular }, 14.0, c.x + c.w / 2.0, c.y + 95.0 * sy, on_pick(on), &label);
            self.hit(c, pick(t));
        }
        let y = y + rows * row_h;
        self.scene.ui.fill(rect(x + 4.0, y + 6.0 * sy, w - 8.0, 1.0), LINE);
        let cell = (w / TINTS.len() as f32).min(64.0);
        let sh = (56.0 * sy).max(16.0);
        for (k, paint) in TINTS.into_iter().enumerate() {
            let r = rect(x + k as f32 * cell, y + 14.0 * sy, cell, sh);
            self.swatch(r, paint, k == tint as usize);
            self.hit(r, dye(k as u8));
        }
    }

    fn draw_lock(&mut self, c: &mut Column) {
        let has = self.shelf.prefs.pin.is_some();
        let locked = self.notes.iter().filter(|n| n.locked && n.trashed.is_none()).count();
        let mut lines = vec![line(if has { "Change PIN" } else { "Set a PIN" }, if has { "" } else { "Four numbers that open your locked notes" }, End::Go(Hit::ChangePin))];
        if has {
            lines.push(line("Remove PIN", "Unlocks every note", End::Go(Hit::Sure(Sure::DropPin))));
            lines.push(line("Locked notes", "", End::Word(locked.to_string())));
        }
        self.group(c, "", lines);
        self.note_under(c, "To lock a note, hold it and choose Lock. Its cover and contents stay hidden until you enter your PIN, and it locks again after a minute away.");
        self.note_under(c, "The PIN is only a screen lock, not encryption. Someone with the note files or a backup can read them, even if locked.");
    }

    fn draw_backup(&mut self, c: &mut Column) {
        let binned = self.notes.iter().filter(|n| n.trashed.is_some()).count();
        let keep = self.shelf.prefs.keep;
        let notes = self.notes.len() - binned;
        let mut lines = vec![line("On this tablet", &format!("{notes} {}", if notes == 1 { "note" } else { "notes" }), End::Word(size(self.room)))];
        if self.can.backup {
            lines.push(line("Back up everything", "Unencrypted ZIP, including locked notes", End::Go(Hit::Backup)));
            lines.push(line("Bring back a backup", "Adds notes. Keeps your PIN if already set.", End::Go(Hit::Unpack)));
        }
        self.group(c, "Your notes", lines);
        if self.can.backup {
            self.note_under(c, "If you've set a PIN, enter it to export. The ZIP itself is readable without a PIN, so keep it private. Restored locked notes use your PIN or, if none, the backup's PIN.");
        }
        let k = |d: u16, name: &'static str| (name, Hit::Set(Set::Keep(d)), keep == d);
        let mut lines = vec![line("Empty by itself", "", End::Pick(vec![k(7, "After 7 days"), k(30, "After 30 days"), k(0, "Never")]))];
        if binned > 0 {
            let s = if binned == 1 { "1 note in it".into() } else { format!("{binned} notes in it") };
            lines.push(line("Empty now", &s, End::Go(Hit::Sure(Sure::EmptyTrash))));
        }
        self.group(c, "Trash", lines);
    }

    fn draw_about(&mut self, c: &mut Column) {
        self.group(
            c,
            "",
            vec![
                line("SmartNotes", "Your notes and ink stay on this tablet. Nothing is sent unless you ask.", End::Word(env!("CARGO_PKG_VERSION").into())),
                line("Reset settings", "Your notes, pens and PIN stay", End::Go(Hit::Sure(Sure::ResetSettings))),
            ],
        );
        let tip = |name: &str, how: &str| line(name, "", End::Word(how.into()));
        self.group(
            c,
            "Shortcuts",
            vec![
                tip("Undo", "Tap with two fingers"),
                tip("Redo", "Tap with three fingers"),
                tip("Zoom", "Pinch"),
                tip("Straight line", "Hold the pen still at the end"),
                tip("Check a graph", "Hold and drag an equation"),
                tip("A note's menu", "Hold the note"),
                tip("Paste", "Hold a finger on the page"),
                tip("A tool's settings", "Tap the tool again"),
            ],
        );
    }
}

pub(crate) const TEMPLATES: [(Template, &str); 10] = [
    (Template::Blank, "Blank"),
    (Template::Dots, "Dots"),
    (Template::Lines, "Lines"),
    (Template::Narrow, "Narrow"),
    (Template::Grid, "Grid"),
    (Template::Graph, "Graph"),
    (Template::Cornell, "Cornell"),
    (Template::Columns, "Columns"),
    (Template::Todo, "To-do"),
    (Template::Music, "Music"),
];
