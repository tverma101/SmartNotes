//! A note and everything on its pages. Nothing here draws.
use crate::check::LineState;
use crate::draw::{rect, Rect};
use crate::theme::{Rgba, PAPER, TINTS};
use serde::{Deserialize, Serialize};
use std::cell::{RefCell, RefMut};
use std::collections::HashMap;
use std::sync::Arc;

pub const PAGE_W: f32 = 1128.0;
pub const PAGE_H: f32 = 1500.0;
pub const PAGE_GAP: f32 = 28.0;
pub const STRIDE: f32 = PAGE_H + PAGE_GAP;
const ROOM: f32 = 36.0;
const GAP: f32 = 28.0;

pub type Id = u64;

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Point {
    pub x: f32,
    pub y: f32,
    pub r: f32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Nib {
    Ball,
    Fountain,
    Brush,
    Pencil,
    Marker,
}

/// A demo stroke's line, kept with the stroke so a scripted scene replays.
/// Live reader results belong to the note instead.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Reading { pub line: u8, pub wrong: bool }

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Side {
    #[default]
    Left,
    Middle,
    Right,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum List {
    #[default]
    None,
    Dots,
    Numbers,
    Checks,
}

/// How a text box is set.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Look {
    pub bold: bool,
    pub under: bool,
    pub strike: bool,
    /// Coloured behind.
    pub fill: bool,
    pub side: Side,
    pub list: List,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Body {
    Ink { points: Vec<Point>, nib: Nib, color: Rgba },
    /// `ticks` has a bit for each ticked line of a checklist.
    Words { text: String, size: f32, color: Rgba, look: Look, ticks: u64 },
    Picture(Id),
    Graph(Graph),
    /// Says a drawn graph should be of this typed equation. `at` is where on it
    /// the equation was dropped, 0 to 1. `worth` is how much each tick counts.
    Link { text: String, at: [f32; 2], worth: f32 },
    // A saved note knows these by their order, so new ones go last.
}

/// An equation's graph, and which part of it shows.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Graph {
    pub text: String,
    /// The middle, and how far it reaches to either side of that.
    pub mid: [f32; 2],
    pub half: f32,
    /// How many times further up and down the same distance goes.
    pub tall: f32,
    pub color: Rgba,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Item {
    pub body: Body,
    pub bounds: Rect,
    pub alive: bool,
    pub question: Option<usize>,
    pub reading: Option<Reading>,
    /// Which recording was running when it was made, and how far in.
    pub heard: Option<(Id, f32)>,
}

impl Item {
    pub fn new(body: Body, bounds: Rect) -> Self {
        Item { body, bounds, alive: true, question: None, reading: None, heard: None }
    }
    pub fn ink(points: Vec<Point>, nib: Nib, color: Rgba) -> Self {
        let b = around(&points);
        Item::new(Body::Ink { points, nib, color }, b)
    }
    /// The same stroke along other points.
    pub fn retrace(&mut self, new: Vec<Point>) {
        self.bounds = around(&new);
        if let Body::Ink { points, .. } = &mut self.body {
            *points = new;
        }
    }
    /// Turns ink about (ox, oy). Nothing else turns.
    pub fn turn(&mut self, by: f32, ox: f32, oy: f32) {
        let Body::Ink { points, .. } = &mut self.body else { return };
        let (s, c) = by.sin_cos();
        for p in points.iter_mut() {
            let (x, y) = (p.x - ox, p.y - oy);
            (p.x, p.y) = (ox + x * c - y * s, oy + x * s + y * c);
        }
        self.bounds = around(points);
    }
    /// Pen strokes, which are what questions read.
    pub fn is_writing(&self) -> bool {
        matches!(self.body, Body::Ink { nib, .. } if nib != Nib::Marker)
    }
    pub fn points(&self) -> &[Point] {
        match &self.body {
            Body::Ink { points, .. } => points,
            _ => &[],
        }
    }
    pub fn shift(&mut self, dx: f32, dy: f32) {
        self.bounds.x += dx;
        self.bounds.y += dy;
        if let Body::Ink { points, .. } = &mut self.body {
            for p in points {
                p.x += dx;
                p.y += dy;
            }
        }
    }
    /// Grows or shrinks about (ox, oy).
    pub fn scale(&mut self, k: f32, ox: f32, oy: f32) {
        let b = &mut self.bounds;
        *b = rect(ox + (b.x - ox) * k, oy + (b.y - oy) * k, b.w * k, b.h * k);
        match &mut self.body {
            Body::Ink { points, .. } => points.iter_mut().for_each(|p| *p = Point { x: ox + (p.x - ox) * k, y: oy + (p.y - oy) * k, r: p.r * k }),
            Body::Words { size, .. } => *size *= k,
            _ => {}
        }
    }
    pub fn recolor(&mut self, c: Rgba) {
        match &mut self.body {
            Body::Ink { color, .. } | Body::Words { color, .. } | Body::Graph(Graph { color, .. }) => *color = c,
            _ => {}
        }
    }
    pub fn middle(&self) -> [f32; 2] {
        [self.bounds.x + self.bounds.w / 2.0, self.bounds.y + self.bounds.h / 2.0]
    }
    pub fn touches(&self, x: f32, y: f32, reach: f32) -> bool {
        if !self.bounds.grow(reach + 8.0).has(x, y) {
            return false;
        }
        let near = |a: &Point, b: &Point| {
            let (dx, dy) = (b.x - a.x, b.y - a.y);
            let t = (((x - a.x) * dx + (y - a.y) * dy) / (dx * dx + dy * dy).max(1e-6)).clamp(0.0, 1.0);
            (x - a.x - dx * t).hypot(y - a.y - dy * t) < reach + a.r
        };
        match self.points() {
            [] => !matches!(self.body, Body::Link { .. }) && self.bounds.has(x, y),
            [p] => near(p, p),
            ps => ps.windows(2).any(|s| near(&s[0], &s[1])),
        }
    }
}

pub(crate) fn around(points: &[Point]) -> Rect {
    let mut b: Option<Rect> = None;
    for p in points {
        let r = rect(p.x, p.y, 0.0, 0.0);
        b = Some(b.map_or(r, |b| b.union(&r)));
    }
    b.unwrap_or_default()
}

/// How many strokes each demo line has once it is finished, and its hint.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Script {
    pub lines: Vec<usize>,
    pub hint: String,
    pub answer: String,
    pub ignored: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Question {
    pub frame: Rect,
    pub alive: bool,
    pub script: Option<Script>,
    /// The writer's own "I'm done with this box", not a checker verdict.
    #[serde(default)]
    pub completed: bool,
    /// Show confidently read lines as typeset math instead of ink. The ink
    /// stays; this is only how the lines are drawn.
    #[serde(default)]
    pub formatted: bool,
    /// A printed row the writer explicitly accepted as this question's
    /// premise, bound to its source page, region and text layer. Valid
    /// only while every part of that binding still holds (see
    /// `valid_premise`); a stale premise is never used.
    #[serde(default)]
    pub premise: Option<Premise>,
    /// A long-division scaffold placed inside this box (CHK-10). Its
    /// cells are the verified source of each role in the division
    /// record; a worksheet (script) question never carries one.
    #[serde(default)]
    pub division: Option<crate::scaffold::DivScaffold>,
}

/// One verified printed row on a page: exact text-layer text and its
/// region within the page, in page units from the page's top-left.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SpanText {
    pub text: String,
    pub region: Rect,
}

/// A page's verified printed rows and a fingerprint of the whole text
/// layer as extracted. Only rows the extractor could prove are stored;
/// everything else on the page simply offers no premise.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PageText {
    pub spans: Vec<SpanText>,
    pub fingerprint: u64,
}

/// A printed premise the writer accepted: the exact row, where it was
/// read from, and fingerprints of the page picture and text layer it
/// was read from. Any change to page, picture, layer, region or frame
/// containment invalidates it (see `valid_premise`).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Premise {
    pub page: usize,
    pub back: Id,
    pub layer: u64,
    /// Absolute note coordinates of the printed row.
    pub region: Rect,
    pub text: String,
    pub fingerprint: u64,
}

/// Why a printed row was refused as a premise.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PremiseError {
    /// Not a live, unscripted question.
    NotQuestion,
    /// The page has no proven text layer.
    NoLayer,
    /// No such row on the page.
    NoSpan,
    /// The row lies (partly) outside the question's frame.
    OutsideFrame,
    /// The row is labelled as an answer, solution or key.
    LabelledAnswer,
    /// The row sits in or below a worked-example block.
    WorkedExample,
    /// The row is longer than a line the checker can take.
    TooLong,
}

pub(crate) fn premise_hash(page: usize, back: Id, layer: u64, region: Rect, text: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut put = |v: u64| {
        h ^= v;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    };
    put(page as u64);
    put(back);
    put(layer);
    put((region.x * 64.0).round() as i64 as u64);
    put((region.y * 64.0).round() as i64 as u64);
    put((region.w * 64.0).round() as i64 as u64);
    put((region.h * 64.0).round() as i64 as u64);
    for b in text.bytes() {
        put(b as u64);
    }
    h
}

/// How a printed row presents itself, in its first words. Only the
/// refusal labels matter: an answer, solution, key or example row is
/// never a prompt, whatever the writer tapped.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum RowLabel {
    Answer,
    Example,
    Other,
}

pub(crate) fn row_label(text: &str) -> RowLabel {
    let mut words = text
        .split(|c: char| !(c.is_alphanumeric() || c == '\''))
        .filter(|w| !w.is_empty())
        .map(|w| w.to_lowercase());
    // Skip a leading question number such as "1" or "2a".
    let first = match words.next() {
        Some(w)
            if w.chars().all(|c| c.is_ascii_digit())
                || (w.len() == 2
                    && w.as_bytes()[0].is_ascii_digit()
                    && w.as_bytes()[1].is_ascii_alphabetic()) =>
        {
            match words.next() {
                Some(w) => w,
                None => return RowLabel::Other,
            }
        }
        Some(w) => w,
        None => return RowLabel::Other,
    };
    match first.as_str() {
        "answer" | "answers" | "solution" | "solutions" | "key" => RowLabel::Answer,
        "example" | "examples" => RowLabel::Example,
        "worked" => match words.next() {
            Some(w) if w == "example" || w == "examples" => RowLabel::Example,
            _ => RowLabel::Other,
        },
        _ => RowLabel::Other,
    }
}

/// A text layer's fingerprint after its rows were remapped (room layout
/// bands, an opened gap): derived from the previous layer's fingerprint
/// and the rows that remain, so any remapping changes the binding.
pub(crate) fn remapped_layer_fingerprint(old: u64, spans: &[SpanText]) -> u64 {
    let mut h = old ^ 0x9e37_79b9_7f4a_7c15;
    let mut put = |v: u64| {
        h ^= v;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    };
    put(spans.len() as u64);
    for s in spans {
        put((s.region.x * 64.0).round() as i64 as u64);
        put((s.region.y * 64.0).round() as i64 as u64);
        put((s.region.w * 64.0).round() as i64 as u64);
        put((s.region.h * 64.0).round() as i64 as u64);
        for b in s.text.bytes() {
            put(b as u64);
        }
        put(0xff);
    }
    h
}

fn contains_rect(outer: Rect, inner: Rect) -> bool {
    let eps = 0.05;
    inner.x >= outer.x - eps
        && inner.y >= outer.y - eps
        && inner.right() <= outer.right() + eps
        && inner.bottom() <= outer.bottom() + eps
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum State {
    /// Not read by a checker.
    Unread,
    Reading,
    Right,
    Wrong,
    /// True wherever both sides are defined, but the written domains
    /// differ (a domain-only trigonometric identity).
    DomainOnly,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Line {
    pub top: f32,
    pub bottom: f32,
    pub left: f32,
    pub right: f32,
    pub state: State,
    /// Changes when this line's ink changes, not when the view moves.
    pub fingerprint: u64,
}

/// One question's ink, grouped into rows. Grouping is the expensive half
/// of `Note::lines`, so a caller that draws the same page again reuses it
/// and stamps the verdicts on it.
#[derive(Clone, Debug, Default)]
pub struct Rows {
    /// Item index of each writing stroke of the question, in item order.
    pub ids: Vec<usize>,
    /// The box round `ids`, if the question has any ink.
    pub bounds: Option<crate::draw::Rect>,
    /// The rows those strokes make, top to bottom.
    pub groups: Vec<crate::lines::Group>,
    /// Whether `groups` has been built for `ids`.
    grouped: bool,
}

impl Rows {
    /// Whether `groups` has been built for `ids`. A caller that finds it
    /// false must group before reading the rows.
    pub fn grouped(&self) -> bool {
        self.grouped
    }

    /// The box round `ids`, from the strokes they name.
    pub fn measure(&mut self, items: &[Item]) {
        self.bounds = self.ids.iter().map(|&k| items[k].bounds).reduce(|a, b| a.union(&b));
    }

    /// Groups `ids` against `items`. Only the strokes named by `ids` are
    /// read, so a caller can fill `ids` in its own walk over the page.
    pub fn group(&mut self, items: &[Item]) {
        self.measure(items);
        let refs: Vec<&Item> = self.ids.iter().map(|&k| &items[k]).collect();
        self.groups = crate::lines::group(&refs);
        self.grouped = true;
    }
}

/// A note's ink. Read it through `Deref`; the only way to change it is
/// `Note::items_mut`, which bumps the revision in the same call.
mod ink {
    use super::Item;
    use serde::{Deserialize, Serialize};

    #[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
    #[serde(transparent)]
    pub(super) struct Items(Vec<Item>);

    impl Items {
        /// The strokes, ready to change. `rev` goes up in the same call,
        /// so no cache can keep a grouping of ink that has since moved.
        pub(super) fn edit<'a>(&'a mut self, rev: &'a mut u32) -> &'a mut Vec<Item> {
            *rev += 1;
            &mut self.0
        }
    }

    impl std::ops::Deref for Items {
        type Target = [Item];
        fn deref(&self) -> &[Item] {
            &self.0
        }
    }
}

use ink::Items;

/// A page, with the PDF page or picture behind it if it has one.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Page {
    pub back: Option<Id>,
    pub starred: bool,
    /// The page picture's proven text layer, when it was imported from a
    /// born-digital PDF. None for pictures, scans and demo pages.
    #[serde(default)]
    pub text: Option<PageText>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum Template {
    Blank,
    #[default]
    Dots,
    Lines,
    Grid,
    Narrow,
    Cornell,
    Music,
    Todo,
    Columns,
    Graph,
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Clip {
    pub id: Id,
    pub seconds: u32,
}

#[derive(Clone, Debug)]
pub struct Content {
    pages: Vec<Page>,
    items: Vec<Item>,
    questions: Vec<Question>,
}

/// One undo step. Doing it twice puts things back, so redo is the same step.
#[derive(Clone, Debug)]
pub enum Undo {
    /// Items that appear or disappear.
    Flip(Vec<usize>),
    /// Items as they were.
    Swap(Vec<(usize, Item)>),
    /// A drawn stroke and the worksheet frame it grew, kept only in memory.
    WorksheetInk { item: usize, question: usize, frame: Rect },
    /// A stroke, the boxes its question's growth changed, and the things
    /// that growth pushed down, each as they were. Kept only in memory.
    Grown { item: usize, frames: Vec<(usize, Rect)>, items: Vec<(usize, Item)> },
    Frame(usize),
    /// The writer's completion mark on one question.
    Completed(usize),
    /// One question's typeset-or-ink choice.
    Formatted(usize),
    /// Writer-typed reading corrections as they were, swapped back on
    /// redo. One correction edit is one step.
    Corrections(Vec<crate::reading::Correction>),
    All(Box<Content>),
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Note {
    pub id: Id,
    pub name: String,
    pub color: Rgba,
    pub folder: Option<Id>,
    pub starred: bool,
    /// Seconds since 1970.
    pub edited: u64,
    pub made: u64,
    pub tags: Vec<String>,
    pub locked: bool,
    pub trashed: Option<u64>,
    pub template: Template,
    pub tint: u8,
    pub demo: bool,
    pub pages: Vec<Page>,
    items: Items,
    pub questions: Vec<Question>,
    pub clips: Vec<Clip>,
    #[serde(skip)]
    pub done: Vec<Undo>,
    #[serde(skip)]
    pub undone: Vec<Undo>,
    /// Goes up with every ink edit, through the one edit door, so caches
    /// keyed on it never see ink that has since moved. Other note changes
    /// leave it alone and keep their warm caches.
    #[serde(skip)]
    rev: u32,
    #[serde(skip)]
    pub unsaved: bool,
    /// Reader results for the open note, per question. Never saved. Read it
    /// through `line_states()`; every change goes through a method that
    /// bumps the page-copy generation.
    #[serde(skip)]
    line_states: HashMap<usize, Vec<LineState>>,
    /// Confident transcript lines behind the reader results. Never saved.
    #[serde(skip)]
    pub line_texts: HashMap<usize, Vec<String>>,
    /// The exact ink each verdict above was made for, per question. A
    /// verdict stays only while its question's live signature still
    /// matches, so editing one question never drops an unchanged sibling.
    #[serde(skip)]
    pub line_sigs: HashMap<usize, crate::read::Sig>,
    /// Live answers for boxed lines, aligned with `line_states`. Never saved.
    #[serde(skip)]
    pub line_answers: HashMap<usize, Vec<Option<String>>>,
    /// Reader results for loose handwriting, per automatic question key.
    /// Never saved, and the keys are derived from the ink each session.
    #[serde(skip)]
    pub auto_states: HashMap<u64, Vec<LineState>>,
    /// Confident transcript lines behind the automatic results. Never saved.
    #[serde(skip)]
    pub auto_texts: HashMap<u64, Vec<String>>,
    /// Live answers for loose lines, aligned with `auto_states`. Never saved.
    #[serde(skip)]
    pub auto_answers: HashMap<u64, Vec<Option<String>>>,
    /// The stamp each automatic verdict was made for, per question key.
    #[serde(skip)]
    pub auto_stamps: HashMap<u64, u64>,
    /// Lines the writer typed over a reading that was wrong or missing,
    /// keyed by the ink itself (see `reading`). Kept out of the note's
    /// main saved payload; the store carries them as small records
    /// after it, so older code still opens the note.
    #[serde(skip)]
    pub corrections: Vec<crate::reading::Correction>,
    /// Reader alternatives behind the boxed results above, aligned with
    /// `line_texts`. Never saved.
    #[serde(skip)]
    pub line_alternatives: HashMap<usize, Vec<Vec<String>>>,
    /// Reader alternatives behind the automatic results above, aligned
    /// with `auto_texts`. Never saved.
    #[serde(skip)]
    pub auto_alternatives: HashMap<u64, Vec<Vec<String>>>,
    /// Goes up when reader verdicts change, so page copies redraw.
    #[serde(skip)]
    states: u32,
    /// Every question's ids and box for the revision they were built for.
    /// Never saved. An ink edit bumps `rev`, so a stale row can never be seen.
    #[serde(skip)]
    pub rows: RefCell<RowCache>,
}

/// Every question's ids and box for one revision, with the rows a caller
/// has asked to group so far. `Note::fill_rows` is the only writer.
#[derive(Clone, Debug, Default)]
pub struct RowCache {
    rev: Option<u32>,
    rows: Vec<Arc<Rows>>,
}

pub fn page_at(y: f32) -> usize {
    ((y + PAGE_GAP / 2.0) / STRIDE).max(0.0) as usize
}

pub fn page_rect(i: usize) -> Rect {
    rect(0.0, i as f32 * STRIDE, PAGE_W, PAGE_H)
}

fn contains_ink(f: Rect, start: [f32; 2], b: Rect) -> bool {
    f.has(start[0], start[1]) && f.x <= b.x && b.right() <= f.right() && f.y <= b.y && b.bottom() <= f.bottom()
}

/// What a reader verdict means for the line it was made on.
fn verdict(state: &LineState) -> State {
    match state {
        LineState::Proven
        | LineState::Recovered
        | LineState::Limit { .. }
        | LineState::Derivative { .. }
        | LineState::Trig { .. }
        | LineState::Unit
        | LineState::Application
        | LineState::Integral { .. }
        | LineState::Definite
        | LineState::Improper { .. }
        | LineState::Area
        | LineState::Series { .. }
        | LineState::Discrete
        | LineState::Given
        | LineState::Probability
        | LineState::LongDivision
        | LineState::Stats => State::Right,
        LineState::Wrong { .. } | LineState::Carried { .. } => State::Wrong,
        LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => State::DomainOnly,
        LineState::Premise | LineState::Unsupported(_) => State::Unread,
    }
}

impl Note {
    pub fn blank(id: Id, name: &str, color: Rgba) -> Self {
        Note { id, name: name.into(), color, pages: vec![Page::default()], ..Default::default() }
    }
    /// The colour of the page under `y`. A worksheet's page is white
    /// whatever paper the rest of the note is on.
    pub fn paper_at(&self, y: f32) -> Rgba {
        match self.pages.get(page_at(y)) {
            Some(p) if p.back.is_some() => PAPER,
            _ => TINTS[self.tint as usize % TINTS.len()],
        }
    }
    pub fn bottom(&self) -> f32 {
        self.pages.len() as f32 * STRIDE - PAGE_GAP
    }
    pub fn alive(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.questions.len()).filter(|&q| self.questions[q].alive)
    }
    pub fn live_items(&self) -> impl Iterator<Item = &Item> {
        self.items.iter().filter(|i| i.alive)
    }
    /// 1-based number shown on the tab.
    pub fn number(&self, q: usize) -> usize {
        self.alive().position(|i| i == q).map_or(0, |n| n + 1)
    }
    pub fn at(&self, x: f32, y: f32) -> Option<usize> {
        self.alive().find(|&q| self.questions[q].frame.has(x, y))
    }
    pub fn in_question(&self, q: usize) -> impl Iterator<Item = &Item> {
        self.writing().filter(move |&(g, _)| g == q).map(|(_, k)| &self.items[k])
    }

    /// Every live writing stroke of every question, with the question it
    /// answers, in item order. This is the one copy of the rule.
    pub(crate) fn writing(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.items.iter().enumerate().filter(|(_, s)| s.alive && s.is_writing()).filter_map(|(k, s)| Some((s.question?, k)))
    }

    /// Rows of handwriting, top to bottom. A fraction stays one row.
    pub fn lines(&self, q: usize) -> Vec<Line> {
        self.stamped(q, &self.rows(q))
    }

    /// Question `q`'s ids and box, without grouping them. A caller that
    /// only needs to know whether the box has ink reads this.
    pub fn row(&self, q: usize) -> Option<Arc<Rows>> {
        self.fill_rows().rows.get(q).cloned()
    }

    /// Question `q`'s rows, grouped once per revision. Every question's
    /// ids and box come from one walk; only the questions a caller asks
    /// for are grouped. This is the one owner of that work.
    pub fn rows(&self, q: usize) -> Arc<Rows> {
        let mut cache = self.fill_rows();
        let Some(rows) = cache.rows.get_mut(q) else { return Arc::default() };
        if !rows.grouped() {
            Arc::make_mut(rows).group(&self.items);
        }
        Arc::clone(rows)
    }

    /// The box round each question's ink, from the one walk.
    pub fn boxes(&self) -> Vec<Option<Rect>> {
        self.fill_rows().rows.iter().map(|r| r.bounds).collect()
    }

    /// Fills the cache for this revision, keeping the rows already grouped.
    fn fill_rows(&self) -> RefMut<'_, RowCache> {
        let mut cache = self.rows.borrow_mut();
        if cache.rev != Some(self.rev) || cache.rows.len() != self.questions.len() {
            let mut rows: Vec<Arc<Rows>> = (0..self.questions.len()).map(|_| Arc::new(Rows::default())).collect();
            for (q, k) in self.writing() {
                if let Some(rows) = rows.get_mut(q) {
                    Arc::make_mut(rows).ids.push(k);
                }
            }
            for rows in &mut rows {
                Arc::make_mut(rows).measure(&self.items);
            }
            *cache = RowCache { rev: Some(self.rev), rows };
        }
        cache
    }

    /// Whether question `q`'s rows are already grouped for this revision.
    #[cfg(test)]
    pub(crate) fn rows_grouped(&self, q: usize) -> bool {
        self.rows.borrow().rows.get(q).is_some_and(|r| r.grouped())
    }

    /// The note's ink, in item order. Read-only: every change goes
    /// through `items_mut`, which bumps the revision.
    pub fn items(&self) -> &[Item] {
        &self.items
    }

    /// The ink revision caches were built for. It moves only when ink is
    /// edited; `items_mut` is the only door, and it cannot be written from
    /// outside the model.
    pub fn rev(&self) -> u32 {
        self.rev
    }

    /// The reader generation page copies key on.
    pub(crate) fn states_rev(&self) -> u32 {
        self.states
    }

    /// Notes that reader verdicts changed, so solved corners redraw.
    fn states_changed(&mut self) {
        self.states += 1;
    }

    /// Reader results for the open note, per question. Read-only: every
    /// live change goes through a method that bumps the generation.
    pub fn line_states(&self) -> &HashMap<usize, Vec<LineState>> {
        &self.line_states
    }

    /// Stores one question's reader verdicts and bumps the page-copy
    /// generation, so cached thumbnails repaint. A count that matches
    /// neither the question's rows nor its transcript is refused, so a
    /// short answer cannot mark a box green.
    #[doc(hidden)]
    pub fn set_line_states(&mut self, q: usize, states: Vec<LineState>) -> bool {
        let rows = self.lines(q).len();
        let text_rows = self.line_texts.get(&q).map_or(0, Vec::len);
        if states.len() != rows && states.len() != text_rows {
            return false;
        }
        self.line_states.insert(q, states);
        self.states_changed();
        true
    }

    /// Keeps only the verdicts named in `keep`, and bumps the generation.
    /// Returns the questions that lost their verdicts.
    pub(crate) fn retain_verdicts(&mut self, keep: &[usize]) -> Vec<usize> {
        let had: Vec<usize> = self.line_sigs.keys().copied().collect();
        self.line_states.retain(|q, _| keep.contains(q));
        self.line_texts.retain(|q, _| keep.contains(q));
        self.line_alternatives.retain(|q, _| keep.contains(q));
        self.line_answers.retain(|q, _| keep.contains(q));
        self.line_sigs.retain(|q, _| keep.contains(q));
        self.states_changed();
        had.into_iter().filter(|q| !keep.contains(q)).collect()
    }

    /// Drops every reader verdict and the generation with it.
    pub(crate) fn forget_verdicts(&mut self) {
        self.line_states.clear();
        self.line_texts.clear();
        self.line_sigs.clear();
        self.line_answers.clear();
        self.line_alternatives.clear();
        self.states_changed();
    }

    /// Drops what the reader made of loose handwriting.
    pub(crate) fn forget_loose(&mut self) {
        self.auto_states.clear();
        self.auto_texts.clear();
        self.auto_answers.clear();
        self.auto_stamps.clear();
        self.auto_alternatives.clear();
    }

    /// The note's ink, ready to change. Bumps `rev` in the same call, so
    /// every cache keyed on it (the rows and the drawn ink) sees the edit.
    pub fn items_mut(&mut self) -> &mut Vec<Item> {
        self.items.edit(&mut self.rev)
    }

    /// The rows of question `q`, stamped with what is known about them.
    /// `rows` must be the one `rows(q)` gives for this note.
    pub fn stamped(&self, q: usize, rows: &Rows) -> Vec<Line> {
        if q >= self.questions.len() {
            return Vec::new();
        }
        let groups = &rows.groups;
        // A division scaffold's placement is part of what a reading
        // means: mixing it into every fingerprint makes installing,
        // replacing or removing one change the question's stamp, so
        // the scheduler re-reads the same ink under the new roles.
        let scaffold_hash = self.questions[q].division.map(|d| d.hash()).unwrap_or(0);
        let mut lines: Vec<Line> = groups
            .iter()
            .map(|g| Line { top: g.top, bottom: g.bottom, left: g.left, right: g.right, state: State::Unread, fingerprint: g.fingerprint ^ scaffold_hash })
            .collect();
        let Some(script) = &self.questions[q].script else {
            if let Some(states) = self.line_states.get(&q) {
                for (line, state) in lines.iter_mut().zip(states) {
                    line.state = verdict(state);
                }
            }
            return lines;
        };
        for (i, (l, g)) in lines.iter_mut().zip(groups).enumerate() {
            let (mut count, mut wrong, mut known) = (0, false, true);
            for &k in &g.strokes {
                let s = &self.items[rows.ids[k]];
                count += 1;
                known &= s.reading.is_some_and(|r| r.line as usize == i);
                wrong |= s.reading.is_some_and(|r| r.wrong);
            }
            let need = script.lines.get(i).copied().unwrap_or(usize::MAX);
            l.state = match () {
                _ if !known => State::Unread,
                _ if wrong && script.ignored => State::Unread,
                _ if count < need => State::Reading,
                _ if wrong => State::Wrong,
                _ if count == need => State::Right,
                _ => State::Unread,
            };
        }
        lines
    }

    /// Whether the reader proved every line of an unscripted question.
    fn seen_solved(&self, q: usize) -> bool {
        self.line_states.get(&q).is_some_and(|states| {
            !states.is_empty()
                && states.len() == self.lines(q).len()
                && states.iter().all(|state| verdict(state) == State::Right)
        })
    }

    pub fn solved(&self, q: usize) -> bool {
        let Some(question) = self.questions.get(q) else { return false };
        match &question.script {
            Some(s) => {
                let lines = self.lines(q);
                lines.len() == s.lines.len() && lines.iter().all(|l| l.state == State::Right)
            }
            None => self.seen_solved(q),
        }
    }

    pub fn state(&self, q: usize) -> State {
        let lines = self.lines(q);
        if lines.iter().any(|l| l.state == State::Wrong) {
            return State::Wrong;
        }
        if self.solved(q) {
            State::Right
        } else if lines.iter().any(|l| l.state != State::Unread) {
            State::Reading
        } else {
            State::Unread
        }
    }

    // ---- changes ----

    pub fn record(&mut self, u: Undo) {
        self.done.push(u);
        self.undone.clear();
    }

    /// Puts an item on the page without an undo step.
    pub fn place(&mut self, s: Item) -> usize {
        self.place_pushing(s).0
    }

    /// Places an item, and returns with it everything that its question's
    /// growth pushed down, as it was.
    fn place_pushing(&mut self, mut s: Item) -> (usize, Vec<(usize, Item)>) {
        let [x, y] = s.middle();
        s.question = if s.is_writing() { self.at(x, y) } else { None };
        if s.is_writing() {
            if let Some(first) = s.points().first() {
                let page = page_at(first.y);
                let printed = self.pages.get(page).is_some_and(|p| p.back.is_some());
                if printed {
                    s.question = self.at(first.x, first.y).filter(|&q| {
                        let f = self.questions[q].frame;
                        page_at(f.y) == page && contains_ink(f, [first.x, first.y], s.bounds)
                    });
                } else if s.question.is_some_and(|q| {
                    // A printed page's box reaches a blank page only when it
                    // was carried onto it: then it takes ink wholly inside.
                    self.printed(q) && !contains_ink(self.questions[q].frame, [first.x, first.y], s.bounds)
                }) {
                    s.question = None;
                }
            }
        }
        let (q, bottom) = (s.question, s.bounds.bottom());
        self.items.edit(&mut self.rev).push(s);
        let id = self.items.len() - 1;
        let pushed = match q.filter(|&q| !self.printed(q)) {
            Some(q) => self.make_room(q, bottom + ROOM, id),
            None => Vec::new(),
        };
        self.cover();
        (id, pushed)
    }

    /// Whether a question sits on a printed page.
    pub(crate) fn printed(&self, q: usize) -> bool {
        self.questions.get(q).and_then(|q| self.pages.get(page_at(q.frame.y))).is_some_and(|p| p.back.is_some())
    }

    pub fn add(&mut self, s: Item) -> usize {
        let frames: Vec<Rect> = self.questions.iter().map(|q| q.frame).collect();
        let (item, items) = self.place_pushing(s);
        let frames: Vec<(usize, Rect)> = frames.into_iter().enumerate().filter(|(q, f)| self.questions[*q].frame != *f).collect();
        // Taking the stroke back also takes back the room it made.
        self.record(if frames.is_empty() && items.is_empty() { Undo::Flip(vec![item]) } else { Undo::Grown { item, frames, items } });
        item
    }

    /// A stroke drawn by hand, starting at `start` in note coordinates.
    /// On a printed page a writing stroke keeps the question it starts in,
    /// growing that frame into free room when the stroke crosses its edges.
    /// Returns the item and whether such a stroke could not fit safely.
    pub(crate) fn add_drawn_ink(&mut self, mut s: Item, start: [f32; 2]) -> (usize, bool) {
        let page = page_at(start[1]);
        let question = self.worksheet_question(start);
        if !s.is_writing() || question.is_none() && !self.pages.get(page).is_some_and(|p| p.back.is_some()) {
            return (self.add(s), false);
        }
        let resized = question.and_then(|q| self.worksheet_room(q, s.bounds));
        s.question = question.filter(|_| resized.is_some());
        let item = self.items.len();
        let bottom = s.bounds.bottom();
        self.items.edit(&mut self.rev).push(s);
        self.cover();
        while bottom > page_rect(self.pages.len()).y {
            self.pages.push(Page::default());
        }
        if let (Some(question), Some(next)) = (question, resized) {
            let frame = std::mem::replace(&mut self.questions[question].frame, next);
            self.record(Undo::WorksheetInk { item, question, frame });
        } else {
            self.record(Undo::Flip(vec![item]));
        }
        (item, question.is_some() && resized.is_none())
    }

    /// The printed question a pen stroke starting at `start` answers: the
    /// box it starts in, or the one it starts just below, in its blank
    /// space. A box carried onto the next page still counts there.
    pub(crate) fn worksheet_question(&self, start: [f32; 2]) -> Option<usize> {
        match self.at(start[0], start[1]) {
            Some(q) => self.printed(q).then_some(q),
            None => self.below_question(start).filter(|&q| self.printed(q)),
        }
    }

    /// The question whose box `start` sits just below, on the same page and
    /// within the box's width: the nearest box above it, within a few lines.
    fn below_question(&self, start: [f32; 2]) -> Option<usize> {
        const BELOW: f32 = 480.0;
        let page = page_at(start[1]);
        let mut best: Option<(f32, usize)> = None;
        for (i, q) in self.questions.iter().enumerate() {
            if !q.alive {
                continue;
            }
            let f = q.frame;
            if page_at(f.bottom()) != page || f.bottom() > start[1] || start[0] < f.x || start[0] > f.right() || start[1] - f.bottom() > BELOW {
                continue;
            }
            if best.is_none_or(|(b, _)| f.bottom() > b) {
                best = Some((f.bottom(), i));
            }
        }
        best.map(|(_, i)| i)
    }

    /// How far down question `q`'s box could reach to take in ink at `b`
    /// before another box or the end of the page.
    pub(crate) fn room_end(&self, q: usize, b: Rect) -> f32 {
        let f = self.questions[q].frame;
        let (left, right) = (f.x.min(b.x - 12.0), f.right().max(b.right() + 12.0));
        self.alive()
            .filter(|&o| o != q)
            .map(|o| self.questions[o].frame)
            .filter(|g| g.y >= f.bottom() && g.x < right && left < g.right())
            .map(|g| g.y - 8.0)
            .fold(page_rect(page_at(f.bottom())).bottom(), f32::min)
    }

    /// The frame a worksheet card would need for a stroke inside it, or
    /// None when the stroke cannot fit without covering print or a neighbour.
    /// The top stays put: the printed prompt is the anchor.
    pub(crate) fn worksheet_room(&self, q: usize, b: Rect) -> Option<Rect> {
        let f = self.questions[q].frame;
        let page = page_rect(page_at(f.bottom()));
        if b.y < f.y {
            return None;
        }
        let required = f.union(&b);
        if required.x < page.x || required.right() > page.right() || required.bottom() > page.bottom() {
            return None;
        }
        let left = f.x.min(b.x - 12.0).max(page.x);
        let right = f.right().max(b.right() + 12.0).min(page.right());
        let limit = self
            .alive()
            .filter(|&other| other != q)
            .map(|other| self.questions[other].frame)
            .filter(|g| g.y >= f.bottom() && g.x < right && left < g.right())
            .map(|g| g.y - 8.0)
            .fold(page.bottom(), f32::min);
        let bottom = f.bottom().max(b.bottom() + ROOM).min(limit).max(required.bottom());
        let preferred = rect(left, f.y, right - left, bottom - f.y);
        let fits = |candidate: &Rect| self.alive().filter(|&other| other != q).all(|other| !candidate.overlaps(&self.questions[other].frame));
        if fits(&preferred) {
            return Some(preferred);
        }
        if fits(&required) {
            return Some(required);
        }
        None
    }

    /// Opens `extra` units of blank space at `cut` (absolute y) on `page`:
    /// everything below the cut on that page moves down, flowing onto new
    /// pages inserted after it when it no longer fits, and later pages
    /// follow theirs down. When `grow` names a question, its box grows by
    /// `extra` instead of moving, and its ink stays with it. `force_page`
    /// inserts a page even when nothing below moved, for a printed page
    /// whose picture overflows. Returns the inserted page indices, or None
    /// without changing anything when the space cannot open safely: a box
    /// straddling the cut, a box taller than a page, or a grown box that
    /// would leave its page.
    pub fn insert_space(&mut self, page: usize, cut: f32, extra: f32, grow: Option<usize>, force_page: bool) -> Option<Vec<usize>> {
        if !extra.is_finite() || extra <= 0.0 || page >= self.pages.len() {
            return None;
        }
        let pr = page_rect(page);
        if cut < pr.y || cut > pr.bottom() {
            return None;
        }
        if let Some(q) = grow {
            let f = self.questions.get(q)?.frame;
            if !self.questions[q].alive || page_at(f.y) != page || (f.bottom() - cut).abs() > 1.0 || f.bottom() + extra > pr.bottom() - 4.0 {
                return None;
            }
        }
        for (i, q) in self.questions.iter().enumerate() {
            if !q.alive || Some(i) == grow {
                continue;
            }
            let f = q.frame;
            if f.y < cut && cut < f.bottom() {
                return None;
            }
            if page_at(f.y) == page && f.y >= cut && f.h > PAGE_H {
                return None;
            }
        }
        // How far each box on this page moves, and how many fresh pages the
        // overflow needs. A box moves with its print: when only its tail
        // would cross the page edge it stays and is clamped at the edge,
        // and a box pushed wholly past the edge flows whole onto the next
        // page. On a printed page the caller splits the picture at the
        // same line, sending every row below PAGE_H - extra to the top of
        // the next canvas, so a flowed box must land by extra + PAGE_GAP:
        // its page-relative top there is its old top minus PAGE_H - extra,
        // which keeps its print (and its ink, shifted by the same dy) at
        // the same offset inside the box. Extra is at most a few hundred
        // units, so nothing here flows past one page boundary.
        if extra >= PAGE_H {
            return None;
        }
        let mut frame_dy = vec![0.0f32; self.questions.len()];
        let mut clamped = vec![false; self.questions.len()];
        let mut slots: i64 = 0;
        for (i, q) in self.questions.iter().enumerate() {
            if !q.alive || Some(i) == grow {
                continue;
            }
            let f = q.frame;
            if page_at(f.y) != page || f.y < cut {
                continue;
            }
            let flows = f.y - pr.y + extra >= PAGE_H;
            let dy = if flows { extra + PAGE_GAP } else { extra };
            if flows {
                slots = slots.max(1);
            }
            clamped[i] = !flows && f.bottom() + dy > pr.bottom() - 4.0;
            // A clamped box keeps its print only while its ink still fits
            // inside the clamped edge. Ink left outside the box, or past
            // the page, would be stranded between pages, so refuse the
            // whole move instead. (The caller checks the same for print,
            // which the model cannot see.)
            if clamped[i]
                && self.items.iter().any(|s| {
                    s.alive
                        && s.question == Some(i)
                        && s.bounds.bottom() + dy > pr.bottom() - 4.0
                })
            {
                return None;
            }
            frame_dy[i] = dy;
        }
        let mut loose_dy = vec![0.0f32; self.items.len()];
        for (k, s) in self.items.iter().enumerate() {
            if !s.alive || s.question.is_some() {
                continue;
            }
            let mid = s.middle()[1];
            if page_at(mid) == page && mid >= cut {
                let over = page_at(mid + extra).saturating_sub(page) as i64;
                slots = slots.max(over);
                // Crossing onto the next page lands by the same offset as
                // a flowed box, so loose ink stays over the print it sits
                // on; staying moves by plain extra.
                loose_dy[k] = if over == 0 { extra } else { extra + PAGE_GAP };
            }
        }
        let inserted = (slots.max(0) as usize).max(if force_page { 1 } else { 0 });
        let later = STRIDE * inserted as f32;
        // The text layer follows the picture split the caller performs
        // at the same cut: rows above the cut stay, rows below it move
        // down by `extra` with their print, rows the split sends to the
        // next canvas go to that page's top, and a row torn by either
        // line is dropped rather than left pointing at other print. (A
        // premise bound before the split still dies with the picture's
        // new number; this keeps any later acceptance honest.)
        let mut overflow_layer: Option<PageText> = None;
        if let Some(layer) = self.pages[page].text.take() {
            let cut_y = cut - pr.y;
            let boundary = PAGE_H - extra;
            let mut here: Vec<SpanText> = Vec::new();
            let mut next: Vec<SpanText> = Vec::new();
            for span in layer.spans {
                let (top, bottom) = (span.region.y, span.region.bottom());
                if bottom <= cut_y {
                    here.push(span);
                } else if top >= cut_y && bottom <= boundary {
                    here.push(SpanText { region: rect(span.region.x, top + extra, span.region.w, span.region.h), ..span });
                } else if top >= boundary {
                    next.push(SpanText { region: rect(span.region.x, top - boundary, span.region.w, span.region.h), ..span });
                }
            }
            let fp = remapped_layer_fingerprint(layer.fingerprint, &here);
            self.pages[page].text = Some(PageText { spans: here, fingerprint: fp });
            if !next.is_empty() {
                let fp = remapped_layer_fingerprint(layer.fingerprint, &next);
                overflow_layer = Some(PageText { spans: next, fingerprint: fp });
            }
        }
        for (i, q) in self.questions.iter_mut().enumerate() {
            if q.alive && page_at(q.frame.y) > page {
                frame_dy[i] = later;
            }
        }
        for _ in 0..inserted {
            self.pages.insert(page + 1, Page::default());
        }
        if let (Some(layer), Some(next_page)) = (overflow_layer, self.pages.get_mut(page + 1)) {
            next_page.text = Some(layer);
        }
        if let Some(q) = grow {
            self.questions[q].frame.h += extra;
        }
        for (i, q) in self.questions.iter_mut().enumerate() {
            q.frame.y += frame_dy[i];
            if clamped[i] {
                let max_bottom = page_rect(page_at(q.frame.y)).bottom() - 4.0;
                if q.frame.bottom() > max_bottom {
                    q.frame.h = (max_bottom - q.frame.y).max(20.0);
                }
            }
        }
        for (k, s) in self.items.edit(&mut self.rev).iter_mut().enumerate() {
            if !s.alive {
                continue;
            }
            let dy = match s.question {
                Some(q) => frame_dy.get(q).copied().unwrap_or(0.0),
                None if loose_dy[k] != 0.0 => loose_dy[k],
                None if page_at(s.middle()[1]) > page => later,
                None => 0.0,
            };
            if dy != 0.0 {
                s.shift(0.0, dy);
            }
        }
        Some((0..inserted).map(|j| page + 1 + j).collect())
    }

    /// Carries a printed question's box onto a blank page of its own, when
    /// its page has no more room: the page after it when that is still
    /// empty, or a fresh one put there. The print stays where it is and
    /// every later page keeps its own things on it.
    pub(crate) fn carry_over(&mut self, q: usize, room: f32) {
        let f = self.questions[q].frame;
        let page = page_at(f.bottom());
        let next = page + 1;
        let empty = self.pages.get(next).is_some_and(|p| p.back.is_none())
            && !self.alive().any(|o| page_at(self.questions[o].frame.y) == next)
            && !self.live_items().any(|s| s.question != Some(q) && (page_at(s.bounds.y) == next || page_at(s.bounds.bottom()) == next));
        if !empty {
            self.pages.insert(next.min(self.pages.len()), Page::default());
            let moves: Vec<bool> = self.questions.iter().map(|o| page_at(o.frame.y) > page).collect();
            for (o, moves) in self.questions.iter_mut().zip(&moves) {
                if *moves {
                    o.frame.y += STRIDE;
                }
            }
            for s in self.items.edit(&mut self.rev) {
                let moves = match s.question {
                    Some(o) => moves[o],
                    None => page_at(s.middle()[1]) > page,
                };
                if moves {
                    s.shift(0.0, STRIDE);
                }
            }
        }
        self.questions[q].frame.h = page_rect(next).y + room.min(PAGE_H - 8.0) - f.y;
    }

    /// Binds accepted premises again after an operation moved whole rows of
    /// print and their questions together. `before` holds each question's
    /// valid premise and its box's top beforehand. A premise is kept only
    /// when the very same row, in the same place in its box, is on the
    /// page now; otherwise it stays stale and unused.
    pub(crate) fn rebind_premises(&mut self, before: &[Option<(Premise, f32)>]) {
        for (q, old) in before.iter().enumerate() {
            let (Some((p, top)), Some(question)) = (old, self.questions.get(q)) else { continue };
            let page = page_at(question.frame.y);
            let (Some(back), Some(layer)) = (self.pages.get(page).and_then(|p| p.back), self.pages.get(page).and_then(|p| p.text.as_ref())) else { continue };
            let want = rect(p.region.x, p.region.y + question.frame.y - top, p.region.w, p.region.h);
            let pr = page_rect(page);
            let same = |s: &&SpanText| {
                let r = s.region;
                s.text == p.text && (r.x + pr.x - want.x).abs() < 0.5 && (r.y + pr.y - want.y).abs() < 0.5 && (r.w - want.w).abs() < 0.5 && (r.h - want.h).abs() < 0.5
            };
            let Some(row) = layer.spans.iter().find(same) else { continue };
            let region = rect(pr.x + row.region.x, pr.y + row.region.y, row.region.w, row.region.h);
            let (layer, text) = (layer.fingerprint, p.text.clone());
            let fingerprint = premise_hash(page, back, layer, region, &text);
            self.questions[q].premise = Some(Premise { page, back, layer, region, text, fingerprint });
        }
    }

    /// Each question's valid premise and box top, for `rebind_premises`.
    pub(crate) fn bound_premises(&self) -> Vec<Option<(Premise, f32)>> {
        (0..self.questions.len()).map(|q| Some((self.valid_premise(q)?.clone(), self.questions[q].frame.y))).collect()
    }

    /// Enough pages for everything on them.
    fn cover(&mut self) {
        let items = self.live_items().map(|i| i.middle()[1]);
        let low = self.alive().map(|q| self.questions[q].frame.bottom() - PAGE_GAP).chain(items).fold(0.0, f32::max);
        while self.pages.len() <= page_at(low) {
            self.pages.push(Page::default());
        }
    }

    /// Frames on a plain page grow as you write towards the bottom. What is
    /// in the way below moves down as one piece, boxes with everything in
    /// them and loose ink, words and pictures alike, until a blank stretch
    /// takes up the move. `new` is the stroke being written, which stays.
    /// Returns every item that moved, as it was.
    fn make_room(&mut self, q: usize, bottom: f32, new: usize) -> Vec<(usize, Item)> {
        let f = self.questions[q].frame;
        if f.bottom() >= bottom {
            return Vec::new();
        }
        self.questions[q].frame.h = bottom - f.y;
        // A box and what is in it move together, or the words and graphs in
        // a pushed question would be left behind.
        let box_of = |s: &Item| {
            let [x, y] = s.middle();
            s.question.or_else(|| self.alive().find(|&o| self.questions[o].frame.has(x, y)))
        };
        let boxed: Vec<Option<usize>> = self.items.iter().map(box_of).collect();
        let mut below: Vec<(Rect, Option<usize>, usize)> = self
            .alive()
            .filter(|&o| o != q && self.questions[o].frame.y > f.y)
            .map(|o| (self.questions[o].frame, Some(o), 0))
            .chain(
                self.items
                    .iter()
                    .enumerate()
                    .filter(|&(k, s)| k != new && s.alive && boxed[k].is_none() && s.bounds.y >= f.bottom())
                    .map(|(k, s)| (s.bounds, None, k)),
            )
            .collect();
        below.sort_by(|a, b| a.0.y.total_cmp(&b.0.y));
        let wide = |g: &Rect| g.x < f.right() && f.x < g.right();
        let Some(dy) = below.iter().filter(|b| wide(&b.0)).map(|b| bottom + GAP - b.0.y).reduce(f32::max).filter(|dy| *dy > 0.0) else {
            return Vec::new();
        };
        let mut shift = vec![false; self.questions.len()];
        let mut kept = Vec::new();
        // Something not itself in the way only moves when what moved before
        // it would land on it, or is loose ink close beside it: the rest of
        // the same word.
        let mut moved: Vec<(Rect, bool)> = Vec::new();
        for (r, o, k) in below {
            let hit = wide(&r) && r.y < bottom + GAP
                || moved.iter().any(|(m, loose)| {
                    let beside = if *loose && o.is_none() { 40.0 } else { 0.0 };
                    m.x - beside < r.right() && r.x < m.right() + beside && r.y < m.bottom() + dy + GAP / 2.0
                });
            if !hit {
                continue;
            }
            moved.push((r, o.is_none()));
            match o {
                Some(o) => {
                    shift[o] = true;
                    self.questions[o].frame.y += dy;
                }
                None => {
                    kept.push((k, self.items[k].clone()));
                    self.items.edit(&mut self.rev)[k].shift(0.0, dy);
                }
            }
        }
        for (k, o) in boxed.iter().enumerate() {
            if k != new && o.is_some_and(|o| shift[o]) {
                kept.push((k, self.items[k].clone()));
                self.items.edit(&mut self.rev)[k].shift(0.0, dy);
            }
        }
        kept
    }

    /// Frames a question. Returns None if it would cover another one.
    pub fn frame(&mut self, r: Rect) -> Option<usize> {
        if self.alive().any(|q| self.questions[q].frame.overlaps(&r)) {
            return None;
        }
        self.questions.push(Question { frame: r, alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        let q = self.questions.len() - 1;
        self.adopt();
        self.cover();
        self.record(Undo::Frame(q));
        Some(q)
    }

    /// Boxes questions found on a page, in the page's own units, leaving out
    /// any that would cover a box already there. Makes no undo step.
    pub fn box_found(&mut self, page: usize, found: &[Rect]) -> usize {
        let top = page_rect(page).y;
        let mut made = 0;
        for r in found {
            let r = rect(r.x, r.y + top, r.w, r.h);
            if self.alive().any(|q| self.questions[q].frame.overlaps(&r)) {
                continue;
            }
            self.questions.push(Question { frame: r, alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
            made += 1;
        }
        if made > 0 {
            self.in_order();
        }
        made
    }

    /// Numbers questions in reading order: page by page, row by row, left to right.
    /// Only safe inside an undo step that keeps everything.
    fn in_order(&mut self) {
        let mut by: Vec<usize> = (0..self.questions.len()).collect();
        by.sort_by(|&a, &b| self.questions[a].frame.y.total_cmp(&self.questions[b].frame.y));
        let mut row = (0, f32::MIN);
        let mut keyed: Vec<(usize, f32, usize)> = by
            .into_iter()
            .map(|q| {
                let f = self.questions[q].frame;
                if f.y > row.1 + 40.0 {
                    row = (row.0 + 1, f.y);
                }
                (row.0, f.x, q)
            })
            .collect();
        keyed.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.total_cmp(&b.1)));
        let old = std::mem::take(&mut self.questions);
        self.questions = keyed.iter().map(|k| old[k.2].clone()).collect();
        self.adopt();
    }

    /// Everything on the pages, to hand back to `changed_since` as one undo step.
    pub fn keep(&self) -> Content {
        Content { pages: self.pages.clone(), items: self.items.to_vec(), questions: self.questions.clone() }
    }

    /// Puts everything back as `keep` found it, with no undo step.
    pub(crate) fn put_back(&mut self, old: Content) {
        *self.items.edit(&mut self.rev) = old.items;
        (self.pages, self.questions) = (old.pages, old.questions);
    }

    pub fn changed_since(&mut self, old: Content) {
        self.record(Undo::All(Box::new(old)));
    }

    /// Whether anything is written in a question yet. Says nothing about right or wrong.
    pub fn answered(&self, q: usize) -> bool {
        self.in_question(q).next().is_some()
    }

    /// Whether the writer marked this question done. Never inferred from ink,
    /// a transcript or a checker verdict.
    pub fn completed(&self, q: usize) -> bool {
        self.questions.get(q).is_some_and(|q| q.alive && q.completed)
    }

    pub fn completed_count(&self) -> usize {
        self.alive().filter(|&q| self.questions[q].completed).count()
    }

    /// A real worksheet: at least one box, none of them a scripted demo.
    pub fn worksheet(&self) -> bool {
        self.alive().next().is_some() && self.alive().all(|q| self.questions[q].script.is_none())
    }

    /// Sets the writer's own completion mark. Real worksheets only: a scripted
    /// demo question is not something the writer answered.
    pub fn set_completed(&mut self, q: usize, done: bool) -> bool {
        let Some(question) = self.questions.get_mut(q) else { return false };
        if !question.alive || question.script.is_some() || question.completed == done {
            return false;
        }
        question.completed = done;
        self.record(Undo::Completed(q));
        true
    }

    /// Whether this question's lines are shown typeset instead of ink.
    pub fn formatted(&self, q: usize) -> bool {
        self.questions.get(q).is_some_and(|q| q.alive && q.formatted)
    }

    /// Sets how one question is drawn. Display only: it never changes a
    /// transcript or a verdict, and the ink itself is kept either way.
    pub fn set_formatted(&mut self, q: usize, on: bool) -> bool {
        let Some(question) = self.questions.get_mut(q) else { return false };
        if !question.alive || question.formatted == on {
            return false;
        }
        question.formatted = on;
        self.record(Undo::Formatted(q));
        true
    }

    /// The question's accepted printed premise, but only while its whole
    /// binding still holds: same page, same page picture, same text
    /// layer fingerprint, the exact row still present at the exact
    /// region, and that region still inside the question's frame. Any
    /// change - the page replaced, the PDF re-imported, the frame moved
    /// off the row - makes it invalid, and an invalid premise is never
    /// used, so the following ink simply stays grey.
    pub fn valid_premise(&self, q: usize) -> Option<&Premise> {
        let question = self.questions.get(q)?;
        if !question.alive || question.script.is_some() {
            return None;
        }
        let premise = question.premise.as_ref()?;
        if page_at(question.frame.y) != premise.page {
            return None;
        }
        let page = self.pages.get(premise.page)?;
        if page.back != Some(premise.back) {
            return None;
        }
        let layer = page.text.as_ref()?;
        if layer.fingerprint != premise.layer {
            return None;
        }
        let pr = page_rect(premise.page);
        let local = rect(
            premise.region.x - pr.x,
            premise.region.y - pr.y,
            premise.region.w,
            premise.region.h,
        );
        if !layer
            .spans
            .iter()
            .any(|s| s.region == local && s.text == premise.text)
        {
            return None;
        }
        if premise.fingerprint
            != premise_hash(
                premise.page,
                premise.back,
                premise.layer,
                premise.region,
                &premise.text,
            )
        {
            return None;
        }
        if !contains_rect(question.frame, premise.region) {
            return None;
        }
        Some(premise)
    }

    /// The exact text of the question's valid premise, if any.
    pub fn premise_text(&self, q: usize) -> Option<&str> {
        self.valid_premise(q).map(|p| p.text.as_str())
    }

    /// Fingerprint of the valid premise for read stamps and signatures;
    /// 0 when there is none. Changes whenever the premise text or its
    /// binding changes, so verdicts made under an old premise are dropped.
    pub fn premise_fingerprint(&self, q: usize) -> u64 {
        self.valid_premise(q).map(|p| p.fingerprint).unwrap_or(0)
    }

    /// Accepts one printed row of the question's page as its premise.
    /// The row's text is exact text-layer text; its role as the prompt is
    /// verified by this explicit act, and refused when the row is
    /// labelled as an answer, solution or key, when it sits in or below
    /// a worked-example block inside the frame, or when it lies outside
    /// the frame. Without this act nothing printed is ever a premise.
    pub fn set_premise(&mut self, q: usize, span: usize) -> Result<(), PremiseError> {
        let Some(question) = self.questions.get(q) else {
            return Err(PremiseError::NotQuestion);
        };
        if !question.alive || question.script.is_some() {
            return Err(PremiseError::NotQuestion);
        }
        let frame = question.frame;
        let page_no = page_at(frame.y);
        let (Some(page), Some(layer)) = (
            self.pages.get(page_no),
            self.pages.get(page_no).and_then(|p| p.text.as_ref()),
        ) else {
            return Err(PremiseError::NoLayer);
        };
        let Some(row) = layer.spans.get(span) else {
            return Err(PremiseError::NoSpan);
        };
        let pr = page_rect(page_no);
        let region = rect(
            pr.x + row.region.x,
            pr.y + row.region.y,
            row.region.w,
            row.region.h,
        );
        if !contains_rect(frame, region) {
            return Err(PremiseError::OutsideFrame);
        }
        match row_label(&row.text) {
            RowLabel::Answer => return Err(PremiseError::LabelledAnswer),
            RowLabel::Example => return Err(PremiseError::WorkedExample),
            RowLabel::Other => {}
        }
        // A worked-example (or answer) block above the row inside the
        // same frame refuses everything below it: rows there are the
        // example's working, not this question's prompt.
        let mut nearest: Option<(f32, RowLabel)> = None;
        for other in &layer.spans {
            if other.region.y >= row.region.y {
                continue;
            }
            let abs = rect(
                pr.x + other.region.x,
                pr.y + other.region.y,
                other.region.w,
                other.region.h,
            );
            if !contains_rect(frame, abs) {
                continue;
            }
            let label = row_label(&other.text);
            if label != RowLabel::Other && nearest.is_none_or(|(y, _)| other.region.y > y) {
                nearest = Some((other.region.y, label));
            }
        }
        match nearest {
            Some((_, RowLabel::Example)) => return Err(PremiseError::WorkedExample),
            Some((_, RowLabel::Answer)) => return Err(PremiseError::LabelledAnswer),
            _ => {}
        }
        if row.text.trim().is_empty() {
            return Err(PremiseError::NoSpan);
        }
        if row.text.len() > crate::math::MAX_LINE_BYTES {
            return Err(PremiseError::TooLong);
        }
        let (Some(back), fingerprint_layer) = (page.back, layer.fingerprint) else {
            return Err(PremiseError::NoLayer);
        };
        let text = row.text.clone();
        let fingerprint = premise_hash(page_no, back, fingerprint_layer, region, &text);
        let before = Content {
            pages: self.pages.clone(),
            items: self.items.to_vec(),
            questions: self.questions.clone(),
        };
        if let Some(question) = self.questions.get_mut(q) {
            question.premise = Some(Premise { page: page_no, back, layer: fingerprint_layer, region, text, fingerprint });
        }
        self.record(Undo::All(Box::new(before)));
        Ok(())
    }

    /// Drops the question's premise, valid or stale. Undoable.
    pub fn remove_premise(&mut self, q: usize) -> bool {
        if self
            .questions
            .get(q)
            .is_none_or(|question| question.premise.is_none())
        {
            return false;
        }
        let before = Content {
            pages: self.pages.clone(),
            items: self.items.to_vec(),
            questions: self.questions.clone(),
        };
        if let Some(question) = self.questions.get_mut(q) {
            question.premise = None;
        }
        self.record(Undo::All(Box::new(before)));
        true
    }

    pub fn unframe(&mut self, q: usize) {
        match self.questions.get_mut(q) {
            Some(question) => question.alive = false,
            None => return,
        }
        self.adopt();
        self.record(Undo::Frame(q));
    }

    /// Works out again which question each stroke belongs to.
    pub fn adopt(&mut self) {
        let frames: Vec<(usize, Rect)> = self.alive().map(|q| (q, self.questions[q].frame)).collect();
        let pages = &self.pages;
        for s in self.items.edit(&mut self.rev).iter_mut() {
            let [x, y] = s.middle();
            let first_on_printed = s.points().first().is_some_and(|p| {
                pages.get(page_at(p.y)).is_some_and(|pg| pg.back.is_some())
            });
            let has_first = !s.points().is_empty();
            let by_middle = || {
                frames
                    .iter()
                    .find(|(_, f)| {
                        f.has(x, y)
                            && !(has_first && !first_on_printed
                                && pages.get(page_at(f.y)).is_some_and(|pg| pg.back.is_some())
                                && !s.points().first().is_some_and(|p| contains_ink(*f, [p.x, p.y], s.bounds)))
                    })
                    .map(|f| f.0)
            };
            s.question = if !s.is_writing() {
                None
            } else if let Some(first) = s.points().first() {
                let (fx, fy, b) = (first.x, first.y, s.bounds);
                let page = page_at(fy);
                if pages.get(page).is_some_and(|p| p.back.is_some()) {
                    frames.iter().find(|(_, f)| page_at(f.y) == page && contains_ink(*f, [fx, fy], b)).map(|f| f.0)
                } else {
                    by_middle()
                }
            } else {
                by_middle()
            };
        }
    }

    fn toggle(&mut self, u: &mut Undo) {
        match u {
            Undo::Flip(ids) => {
                let items = self.items.edit(&mut self.rev);
                ids.iter().for_each(|&i| items[i].alive ^= true);
            }
            Undo::Swap(old) => {
                let items = self.items.edit(&mut self.rev);
                old.iter_mut().for_each(|(i, o)| std::mem::swap(&mut items[*i], o));
            }
            Undo::WorksheetInk { item, question, frame } => {
                let items = self.items.edit(&mut self.rev);
                items[*item].alive ^= true;
                std::mem::swap(&mut self.questions[*question].frame, frame);
                items[*item].question = items[*item].alive.then_some(*question);
            }
            Undo::Grown { item, frames, items } => {
                let ink = self.items.edit(&mut self.rev);
                ink[*item].alive ^= true;
                items.iter_mut().for_each(|(i, o)| std::mem::swap(&mut ink[*i], o));
                frames.iter_mut().for_each(|(q, f)| std::mem::swap(&mut self.questions[*q].frame, f));
            }
            Undo::Frame(q) => {
                self.questions[*q].alive ^= true;
                self.adopt();
            }
            // An undo stack can hold a question index a later swap has
            // since shrunk away; toggling a missing question is a no-op.
            Undo::Completed(q) => {
                if let Some(question) = self.questions.get_mut(*q) {
                    question.completed ^= true;
                }
            }
            Undo::Formatted(q) => {
                if let Some(question) = self.questions.get_mut(*q) {
                    question.formatted ^= true;
                }
            }
            Undo::Corrections(old) => {
                std::mem::swap(&mut self.corrections, old);
            }
            Undo::All(c) => {
                std::mem::swap(&mut self.pages, &mut c.pages);
                std::mem::swap(&mut *self.items.edit(&mut self.rev), &mut c.items);
                std::mem::swap(&mut self.questions, &mut c.questions);
            }
        }
    }

    pub fn undo(&mut self) -> bool {
        let Some(mut u) = self.done.pop() else { return false };
        self.toggle(&mut u);
        self.undone.push(u);
        true
    }

    pub fn redo(&mut self) -> bool {
        let Some(mut u) = self.undone.pop() else { return false };
        self.toggle(&mut u);
        self.done.push(u);
        true
    }

    /// Rebuilds the note from a new order of its pages. None is a blank page,
    /// a page named twice is copied, and one left out is removed.
    pub fn arrange(&mut self, order: &[Option<usize>]) {
        let old = Content { pages: self.pages.clone(), items: self.items.to_vec(), questions: self.questions.clone() };
        self.pages.clear();
        self.items.edit(&mut self.rev).clear();
        self.questions.clear();
        for (to, from) in order.iter().enumerate() {
            let Some(from) = *from else {
                self.pages.push(Page::default());
                continue;
            };
            self.pages.push(old.pages[from].clone());
            let dy = (to as f32 - from as f32) * STRIDE;
            let mut moved = vec![None; old.questions.len()];
            for (k, q) in old.questions.iter().enumerate().filter(|(_, q)| q.alive && page_at(q.frame.y) == from) {
                let mut q = q.clone();
                // A box carried onto the next page ends at its own page when
                // that page no longer follows it.
                let end = page_at(q.frame.bottom());
                let follows = (from..=end).enumerate().take_while(|&(k, p)| order.get(to + k) == Some(&Some(p))).count();
                if from + follows <= end && old.pages[from].back.is_some() {
                    q.frame.h = page_rect(from + follows - 1).bottom() - 8.0 - q.frame.y;
                }
                q.frame.y += dy;
                // A premise follows its page and print: it stays bound
                // only to the page it was read from, shifted with the
                // frame. A premise bound elsewhere is dropped.
                if let Some(p) = q.premise.as_mut() {
                    if p.page == from {
                        p.page = to;
                        p.region.y += dy;
                        p.fingerprint =
                            premise_hash(p.page, p.back, p.layer, p.region, &p.text.clone());
                    } else {
                        q.premise = None;
                    }
                }
                moved[k] = Some(self.questions.len());
                self.questions.push(q);
            }
            for i in old.items.iter().filter(|i| i.alive && page_at(i.middle()[1]) == from) {
                let mut i = i.clone();
                i.shift(0.0, dy);
                i.question = i.question.and_then(|q| moved[q]);
                self.items.edit(&mut self.rev).push(i);
            }
        }
        self.record(Undo::All(Box::new(old)));
    }

    /// Drops everything undo was holding, for saving.
    pub fn tidy(&self) -> Note {
        let mut n = self.clone();
        n.items.edit(&mut n.rev).retain(|i| i.alive);
        n.forget_verdicts();
        n.forget_loose();
        crate::reading::prune_orphans(&mut n);
        n
    }

    /// Boxing may renumber the questions: carry each verdict to the box
    /// now holding the same ink, matched by signature rather than index.
    /// Verdicts whose ink moved or vanished are dropped.
    pub fn remap_verdicts(&mut self, before: &[Option<crate::read::Sig>]) {
        if self.line_sigs.is_empty() {
            return;
        }
        let after: Vec<Option<crate::read::Sig>> = (0..self.questions.len())
            .map(|q| self.questions[q].alive.then(|| crate::read::signature(self, q)))
            .collect();
        let mut used = vec![false; after.len()];
        let mut states: HashMap<usize, Vec<LineState>> = HashMap::new();
        let mut texts: HashMap<usize, Vec<String>> = HashMap::new();
        let mut alternatives: HashMap<usize, Vec<Vec<String>>> = HashMap::new();
        let mut answers: HashMap<usize, Vec<Option<String>>> = HashMap::new();
        let mut sigs: HashMap<usize, crate::read::Sig> = HashMap::new();
        for (old_q, sig) in std::mem::take(&mut self.line_sigs) {
            if !before.get(old_q).is_some_and(|b| b.as_ref() == Some(&sig)) {
                continue;
            }
            let Some(new_q) = after.iter().enumerate().find(|(q, a)| !used[*q] && a.as_ref() == Some(&sig)).map(|(q, _)| q) else {
                continue;
            };
            used[new_q] = true;
            if let Some(s) = self.line_states.remove(&old_q) {
                states.insert(new_q, s);
            }
            if let Some(t) = self.line_texts.remove(&old_q) {
                texts.insert(new_q, t);
            }
            if let Some(t) = self.line_alternatives.remove(&old_q) {
                alternatives.insert(new_q, t);
            }
            if let Some(a) = self.line_answers.remove(&old_q) {
                answers.insert(new_q, a);
            }
            sigs.insert(new_q, sig);
        }
        self.line_states = states;
        self.line_texts = texts;
        self.line_alternatives = alternatives;
        self.line_answers = answers;
        self.line_sigs = sigs;
        self.states_changed();
    }

    /// Whether a search finds it. A locked note keeps what's in it to itself.
    /// A caller that scans the library lowers the word once and passes it
    /// here; a raw word is lowered here, so both give the same answer.
    pub fn mentions(&self, word: &str) -> bool {
        let lowered = if word.is_ascii() {
            word.bytes().any(|b| b.is_ascii_uppercase())
        } else {
            word.chars().any(|c| c.to_lowercase().ne(std::iter::once(c)))
        };
        let word = if lowered { std::borrow::Cow::Owned(word.to_lowercase()) } else { std::borrow::Cow::Borrowed(word) };
        let has = |s: &str| contains(s, &word);
        // A tag is searched as `#tag`. A word without a `#` can only match
        // inside the tag itself, so the `#` is not built for it.
        let tag = |t: &str| if word.starts_with('#') { has(&format!("#{t}")) } else { has(t) };
        if has(&self.name) || self.tags.iter().any(|t| tag(t)) {
            return true;
        }
        !self.locked && self.live_items().any(|i| matches!(&i.body, Body::Words { text, .. } if has(text)))
    }
}

/// Whether `s`, lowered, contains `word`, which is already lowered. ASCII
/// text is compared in place, so a scan of the library allocates nothing.
fn contains(s: &str, word: &str) -> bool {
    if s.is_ascii() && word.is_ascii() {
        word.is_empty() || s.as_bytes().windows(word.len()).any(|w| w.eq_ignore_ascii_case(word.as_bytes()))
    } else {
        s.to_lowercase().contains(word)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changing_verdicts_bumps_the_page_copy_generation() {
        let mut n = Note::blank(1, "verdicts", crate::theme::INK);
        n.questions.push(Question { frame: crate::draw::rect(0.0, 0.0, 400.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        let mut item = Item::ink(vec![Point { x: 40.0, y: 80.0, r: 2.0 }, Point { x: 140.0, y: 80.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
        item.question = Some(0);
        n.items_mut().push(item);
        let before = n.states_rev();
        assert!(n.set_line_states(0, vec![LineState::Proven]));
        assert_eq!(n.line_states()[&0], [LineState::Proven]);
        assert_eq!(n.states_rev(), before + 1, "a new verdict moves the page-copy stamp");
        n.retain_verdicts(&[]);
        assert!(n.line_states().is_empty());
        assert_eq!(n.states_rev(), before + 2, "dropping verdicts moves it again");
        n.forget_verdicts();
        assert_eq!(n.states_rev(), before + 3, "clearing verdicts moves it too");
    }

    #[test]
    fn a_short_verdict_does_not_mark_a_box_green() {
        let mut n = Note::blank(2, "short verdict", crate::theme::INK);
        n.questions.push(Question { frame: crate::draw::rect(0.0, 0.0, 400.0, 400.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        for y in [80.0, 180.0] {
            let mut item = Item::ink(vec![Point { x: 40.0, y, r: 2.0 }, Point { x: 140.0, y, r: 2.0 }], Nib::Ball, crate::theme::INK);
            item.question = Some(0);
            n.items_mut().push(item);
        }
        assert_eq!(n.lines(0).len(), 2);
        assert!(!n.set_line_states(0, vec![LineState::Proven]), "a short answer is refused");
        assert!(n.line_states().is_empty());
        assert!(!n.solved(0), "the box stays grey");
    }

    #[test]
    fn a_questions_rows_name_the_strokes_it_holds() {
        let mut n = Note::blank(1, "sheet", crate::theme::INK);
        n.questions = (0..2)
            .map(|k| Question {
                frame: crate::draw::rect(0.0, k as f32 * 400.0, 500.0, 300.0),
                alive: true,
                script: None,
                completed: false,
                formatted: false,
                premise: None,
                division: None,
            })
            .collect();
        let ink = |x: f32, nib: Nib| Item::ink(vec![Point { x, y: 10.0, r: 2.0 }, Point { x: x + 1.0, y: 12.0, r: 2.0 }], nib, crate::theme::INK);
        // Question 0 holds items 0 and 2. Item 3 is dead, item 4 is a
        // highlighter, and item 1 belongs to question 1.
        for (x, q, nib, alive) in [(10.0, 0, Nib::Ball, true), (20.0, 1, Nib::Ball, true), (30.0, 0, Nib::Ball, true), (40.0, 0, Nib::Ball, false), (50.0, 0, Nib::Marker, true)] {
            let mut it = ink(x, nib);
            it.question = Some(q);
            it.alive = alive;
            n.items_mut().push(it);
        }
        assert_eq!(n.rows(0).ids, [0, 2], "the rows name the question's live handwriting");
        assert_eq!(n.rows(1).ids, [1]);
        assert_eq!(n.in_question(0).map(|s| s.bounds.x).collect::<Vec<_>>(), [10.0, 30.0], "the reader sees the same strokes");
        assert_eq!(n.in_question(1).count(), 1);
    }

    #[test]
    fn a_notes_rows_all_come_from_one_pass() {
        let mut n = Note::blank(1, "sheet", crate::theme::INK);
        n.questions = (0..3).map(|k| Question { frame: crate::draw::rect(0.0, k as f32 * 400.0, 500.0, 300.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None }).collect();
        let ink = |x: f32, y: f32| Item::ink(vec![Point { x, y, r: 2.0 }, Point { x: x + 1.0, y: y + 2.0, r: 2.0 }], Nib::Ball, crate::theme::INK);
        // Strokes of three questions, interleaved, with one dead stroke and
        // one that answers no question.
        for (k, q) in [(0, 2), (1, 0), (2, 1), (3, 0), (4, 2), (5, 2)] {
            let mut it = ink(10.0 * k as f32, 100.0 + 20.0 * k as f32);
            it.question = Some(q);
            it.alive = k != 3;
            n.items_mut().push(it);
        }
        n.items_mut().push(ink(900.0, 900.0)); // answers no question, and sits outside every box
        let boxes = n.boxes();
        assert_eq!(boxes.len(), 3, "one entry per question");
        assert_eq!(n.row(0).unwrap().ids, [1], "only the strokes that answer question 0");
        assert_eq!(n.row(2).unwrap().ids, [0, 4, 5], "only the strokes that answer question 2");
        for (q, &b) in boxes.iter().enumerate() {
            let one = n.rows(q);
            let want = one.ids.iter().map(|&k| n.items[k].bounds).reduce(|a, b| a.union(&b));
            assert_eq!(n.row(q).unwrap().ids, one.ids, "the one pass names the same strokes as the single question");
            assert_eq!(b, want, "the one pass keeps the box round that question's ink");
        }
    }

    #[test]
    fn a_search_ignores_case_and_the_hash_on_a_tag() {
        let mut n = Note::blank(1, "Photosynthesis", crate::theme::INK);
        n.tags = vec!["biology".into()];
        assert!(n.mentions("photo"), "a name matches in any case");
        assert!(n.mentions("synt"), "a name matches inside a word");
        assert!(n.mentions("bio"), "a tag matches without its #");
        assert!(n.mentions("#bio"), "a tag matches with its #");
        assert!(!n.mentions("#photosynthesis"), "a name is not a tag");
        assert!(!n.mentions("chemistry"));
    }

    #[test]
    fn a_search_compares_non_ascii_text_lowered() {
        let mut n = Note::blank(1, "ÉCOLE", crate::theme::INK);
        n.tags = vec!["Été".into()];
        assert!(n.mentions("école"), "a non-ASCII name is lowered");
        assert!(n.mentions("été"), "a non-ASCII tag is lowered");
        assert!(!n.mentions("ecole"), "an accent is not dropped");
    }

    #[test]
    fn a_raw_search_word_is_lowered_here() {
        let n = Note::blank(1, "ÉCOLE", crate::theme::INK);
        assert!(n.mentions("École"), "a raw word is lowered by mentions itself");
        assert!(n.mentions("ÉCOLE"));
    }
}
