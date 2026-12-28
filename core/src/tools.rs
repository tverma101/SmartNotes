//! What the pen does with each tool.
use crate::app::*;
use crate::draw::{rect, Rect};
use crate::formula::Formula;
use crate::model::{page_at, Body, Item, Nib, Note, Point, Undo, PAGE_W, STRIDE};
use crate::shapes::{self, Shape};
use crate::settings::Button;
use crate::theme::Rgba;
use crate::words::{self, LEAD};

pub(crate) enum Live {
    Draw {
        points: Vec<Point>,
        /// Original pen-down position in note coordinates, before tidying.
        start: [f32; 2],
        nib: Nib,
        color: Rgba,
        /// Vertical move caused by an open hint.
        dy: f32,
        /// Where and since when the pen has been resting.
        still: (f32, f32, f64),
        /// Already turned into a shape by holding still.
        held: bool,
    },
    Shape { from: [f32; 2], to: [f32; 2] },
    Erase { gone: Vec<usize>, made: Vec<usize>, at: [f32; 2] },
    Loop(Vec<[f32; 2]>),
    /// Dragging or resizing what's selected.
    Grab { from: [f32; 2], grip: Grip, before: Vec<(usize, Item)> },
    Words { from: [f32; 2] },
    Frame { from: [f32; 2], to: [f32; 2] },
    /// A drag that started on a worksheet box's visible grow handle,
    /// below its bottom edge. This is the only pen gesture that grows a
    /// box: a pen stroke anywhere else, on or near the edge included, is
    /// always ink, so writing at the last line of a box can never be
    /// eaten by an invisible zone.
    Grow { q: usize, from: [f32; 2], to: [f32; 2] },
}

/// How a selection is being held.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Grip {
    Move,
    Scale,
    Turn,
}

impl Live {
    pub fn replay(points: Vec<Point>) -> Live {
        let start = [points[0].x, points[0].y];
        Live::Draw { points, start, nib: Nib::Ball, color: crate::theme::INK, dy: 0.0, still: (0.0, 0.0, 0.0), held: true }
    }
}

pub(crate) struct Selection {
    pub ids: Vec<usize>,
    pub bounds: Rect,
}

/// Opening a hint spreads the page apart below that line.
#[derive(Clone, Copy, Default)]
pub(crate) struct Gap {
    pub q: Option<usize>,
    pub cut: f32,
    pub by: f32,
    frame: Rect,
    push: f32,
}

impl Gap {
    pub fn open(n: &Note, q: usize, l: usize, by: f32) -> Gap {
        let Some(frame) = n.questions.get(q).map(|q| q.frame) else { return Gap::default() };
        let lines = n.lines(q);
        let Some(line) = lines.get(l) else { return Gap::default() };
        let next = n
            .alive()
            .map(|o| n.questions[o].frame)
            .filter(|g| g.y >= frame.bottom() && g.x < frame.right() && frame.x < g.right())
            .map(|g| g.y)
            .fold(f32::MAX, f32::min);
        let push = (frame.bottom() + by + 28.0 - next).max(0.0);
        let cut = lines.get(l + 1).map_or(line.bottom + 16.0, |m| (line.bottom + m.top) / 2.0);
        Gap { q: Some(q), cut, by, frame, push }
    }
    /// How far down something moves while the hint is open.
    pub fn shift(&self, q: Option<usize>, x: f32, y: f32) -> f32 {
        match self.q {
            None => 0.0,
            Some(_) if q == self.q => if y > self.cut { self.by } else { 0.0 },
            _ if y >= self.frame.bottom() && x < self.frame.right() && x >= self.frame.x => self.push,
            _ => 0.0,
        }
    }
    /// Undoes `shift` for a touch. None inside the gap itself.
    fn unshift(&self, note: &Note, x: f32, y: f32) -> Option<f32> {
        if self.q.is_none() {
            return Some(0.0);
        }
        let mut f = self.frame;
        f.h += self.by;
        if !f.has(x, y) {
            return Some(self.shift(note.at(x, y - self.push), x, y - self.push));
        }
        match () {
            _ if y <= self.cut => Some(0.0),
            _ if y < self.cut + self.by => None,
            _ => Some(self.by),
        }
    }
}

/// How wide a nib draws here, given pen pressure and direction.
fn width(nib: Nib, size: f32, pressure: f32, dir: [f32; 2]) -> f32 {
    let p = pressure.clamp(0.0, 1.0);
    match nib {
        Nib::Ball => size * (0.8 + 0.4 * p),
        Nib::Fountain => size * (0.35 + 1.35 * p),
        // A flat nib held at 45 degrees.
        Nib::Brush => {
            let l = dir[0].hypot(dir[1]);
            let across = if l < 1e-3 { 0.6 } else { ((dir[0] + dir[1]) / l * std::f32::consts::FRAC_1_SQRT_2).abs() };
            size * (0.35 + 1.5 * across) * (0.6 + 0.8 * p)
        }
        Nib::Pencil => size * (0.7 + 0.8 * p),
        Nib::Marker => size,
    }
}

impl App {
    pub(crate) fn begin(&mut self, p: &Pointer) {
        // A page still gliding would drag the ink along under the pen.
        self.travel = None;
        if self.live.as_ref().is_some_and(|l| l.0 != p.id) {
            // Another pointer's drag gives way, and puts back what it had
            // already changed. What was selected still is.
            let ids = self.selection.take().map(|s| s.ids);
            self.cancel();
            ids.into_iter().for_each(|ids| self.select(ids));
        }
        let [x, y] = self.camera.to_world(p.x, p.y);
        let kit = self.shelf.kit;
        let tool = match (p.kind, self.shelf.prefs.button) {
            // Something the pen's button selected, taken hold of.
            _ if self.selection.is_some() && self.on_selection(p.x, p.y) => Tool::Lasso,
            (Kind::Eraser, _) | (Kind::Button, Button::Erase) => Tool::Eraser,
            (Kind::Button, Button::Select) => Tool::Lasso,
            (Kind::Button, Button::Highlight) => Tool::Marker,
            _ => self.tool,
        };
        if tool != Tool::Lasso {
            self.selection = None;
        }
        let ink = |app: &App, nib: Nib, color: Rgba, size: f32| {
            let dy = app.note().and_then(|n| app.gap().unshift(n, x, y))?;
            let r = width(nib, size, p.pressure, [0.0, 0.0]);
            Some(Live::Draw { points: vec![Point { x, y, r }], start: [x, y - dy], nib, color, dy, still: (p.x, p.y, app.now), held: false })
        };
        let pen = SIZES[kit.sizes[kit.nib as usize % 4] as usize];
        // Only a drag starting on a box's visible grow handle grows it.
        // Every other pen stroke is ink, wherever it starts.
        let on_handle = if tool == Tool::Pen { self.handle_question(p) } else { None };
        let live = match on_handle {
            Some(q) => Some(Live::Grow { q, from: [x, y], to: [x, y] }),
            None => match tool {
            Tool::Pen => ink(self, kit.nib, kit.color, pen),
            Tool::Marker => ink(self, Nib::Marker, kit.marker, MARKER_SIZES[kit.marker_size as usize]),
            Tool::Shape if kit.shape == Shape::Any => ink(self, Nib::Ball, kit.color, pen),
            Tool::Shape => Some(Live::Shape { from: [x, y], to: [x, y] }),
            Tool::Eraser => Some(Live::Erase { gone: Vec::new(), made: Vec::new(), at: [x, y] }),
            Tool::Lasso => self.grab(p),
            Tool::Words => Some(Live::Words { from: [p.x, p.y] }),
            Tool::Question => Some(Live::Frame { from: [x, y], to: [x, y] }),
            },
        };
        let Some(live) = live else { return };
        self.aid.starting();
        self.live_ribbon = None;
        self.live = Some((p.id, live));
        // Never hide the top bar during drawing; when hiding is enabled,
        // only tuck the bottom dock if the stroke moves under it.
        if tool == Tool::Eraser {
            self.extend(p);
        }
    }

    /// Takes hold of the selection, or starts a new loop.
    fn grab(&mut self, p: &Pointer) -> Option<Live> {
        let [x, y] = self.camera.to_world(p.x, p.y);
        if let Some(s) = self.selection.as_ref().filter(|_| self.on_selection(p.x, p.y)) {
            let n = self.note()?;
            let before = s.ids.iter().map(|&i| (i, n.items()[i].clone())).collect();
            let grip = match () {
                _ if self.on_corner(p.x, p.y) => Grip::Scale,
                _ if self.on_turner(p.x, p.y) => Grip::Turn,
                _ => Grip::Move,
            };
            return Some(Live::Grab { from: [x, y], grip, before });
        }
        self.selection = None;
        Some(Live::Loop(vec![[x, y]]))
    }

    /// On the corner that resizes the selection.
    fn on_corner(&self, x: f32, y: f32) -> bool {
        self.selection.as_ref().is_some_and(|s| {
            let b = self.camera.to_screen(s.bounds.grow(10.0));
            (x - b.right()).hypot(y - b.bottom()) < 30.0
        })
    }

    /// On the corner that turns it, which only ink has.
    fn on_turner(&self, x: f32, y: f32) -> bool {
        let (Some(s), Some(n)) = (&self.selection, self.note()) else { return false };
        let b = self.camera.to_screen(s.bounds.grow(10.0));
        (x - b.x).hypot(y - b.bottom()) < 26.0 && s.ids.iter().all(|&i| matches!(n.items()[i].body, Body::Ink { .. }))
    }

    pub(crate) fn on_selection(&self, x: f32, y: f32) -> bool {
        self.on_corner(x, y) || self.on_turner(x, y) || self.selection.as_ref().is_some_and(|s| self.camera.to_screen(s.bounds.grow(16.0)).has(x, y))
    }

    pub(crate) fn extend(&mut self, p: &Pointer) {
        let [x, y] = self.camera.to_world(p.x, p.y);
        let (gap, kit, now) = (self.gap(), self.shelf.kit, self.now);
        // The line follows behind an unsteady pen, and catches up as it lifts.
        let pull = if p.phase == Phase::Up { 1.0 } else { [1.0, 0.5, 0.25][self.shelf.prefs.steady as usize % 3] };
        self.dirty = true;
        let Some((_, live)) = &mut self.live else { return };
        match live {
            Live::Draw { points, nib, still, held, .. } => {
                if (p.x - still.0).hypot(p.y - still.1) > 3.5 {
                    *still = (p.x, p.y, now);
                }
                if *held {
                    return;
                }
                let q = points[points.len() - 1];
                let pull = if *nib == Nib::Marker && kit.straight { 1.0 } else { pull };
                let (x, y) = (q.x + (x - q.x) * pull, q.y + (y - q.y) * pull);
                let d = [x - q.x, y - q.y];
                if d[0].hypot(d[1]) <= 0.35 {
                    return;
                }
                let size = match *nib {
                    Nib::Marker => MARKER_SIZES[kit.marker_size as usize],
                    n => SIZES[kit.sizes[n as usize] as usize],
                };
                let pressure = if p.kind == Kind::Mouse { 0.5 } else { p.pressure };
                let r = width(*nib, size, pressure, d);
                if *nib == Nib::Marker && kit.straight {
                    self.live_ribbon = None;
                    points.truncate(1);
                    // Nearly level is level.
                    let y = if (y - points[0].y).abs() < (x - points[0].x).abs() * 0.12 { points[0].y } else { y };
                    points.push(Point { x, y, r });
                } else {
                    // Sudden changes in pressure would show as bumps.
                    points.push(Point { x, y, r: q.r + (r - q.r) * 0.4 });
                }
            }
            Live::Shape { to, .. } | Live::Frame { to, .. } => *to = [x, y],
            Live::Grow { to, .. } => *to = [x, y],
            Live::Loop(path) => path.push([x, y]),
            Live::Words { .. } => {}
            Live::Grab { from, grip, before } => {
                let (from, grip) = (*from, *grip);
                let moved: Vec<(usize, Item)> = {
                    let mut b = before[0].1.bounds;
                    before.iter().for_each(|i| b = b.union(&i.1.bounds));
                    let k = ((x - b.x).hypot(y - b.y) / (from[0] - b.x).hypot(from[1] - b.y).max(1.0)).clamp(0.1, 8.0);
                    let mid = [b.x + b.w / 2.0, b.y + b.h / 2.0];
                    let angle = |p: [f32; 2]| (p[1] - mid[1]).atan2(p[0] - mid[0]);
                    let turn = angle([x, y]) - angle(from);
                    // Settles on a straight quarter turn when close to one.
                    let quarter = (turn / std::f32::consts::FRAC_PI_2).round() * std::f32::consts::FRAC_PI_2;
                    let turn = if (turn - quarter).abs() < 0.04 { quarter } else { turn };
                    before
                        .iter()
                        .map(|(i, item)| {
                            let mut item = item.clone();
                            match grip {
                                Grip::Scale => item.scale(k, b.x, b.y),
                                Grip::Turn => item.turn(turn, mid[0], mid[1]),
                                Grip::Move => item.shift(x - from[0], y - from[1]),
                            }
                            (*i, item)
                        })
                        .collect()
                };
                let ids = moved.iter().map(|m| m.0).collect();
                if let Some(n) = self.note_mut() {
                    // The rows are grouped by revision, so a moved stroke
                    // must move its row too, or the marks lag the drag.
                    let items = n.items_ink_mut();
                    moved.into_iter().for_each(|(i, item)| {
                        if let Some(slot) = items.get_mut(i) {
                            *slot = item;
                        }
                    });
                    n.unsaved = true;
                }
                self.ink_stale = true;
                self.select(ids);
            }
            Live::Erase { at, .. } => {
                // Fast strokes skip; cover the ground in between.
                let was = std::mem::replace(at, [x, y]);
                let steps = ((was[0] - x).hypot(was[1] - y) / 6.0).ceil().clamp(1.0, 40.0) as usize;
                let mut hit = false;
                for k in 1..=steps {
                    let t = k as f32 / steps as f32;
                    hit |= self.rub_at(was[0] + (x - was[0]) * t, was[1] + (y - was[1]) * t, gap);
                }
                if hit {
                    self.ink_changed();
                }
            }
        }
    }

    fn rub_at(&mut self, x: f32, y: f32, gap: Gap) -> bool {
        let (kit, zoom) = (self.shelf.kit, self.camera.zoom);
        let Screen::Note(i) = self.screen else { return false };
        let Some((_, Live::Erase { gone, made, .. })) = &mut self.live else { return false };
        let reach = RUB_SIZES[kit.rub_size as usize] / zoom.max(0.5) * if kit.rub { 1.0 } else { 0.6 };
        let n = &mut self.notes[i];
        let mut hit = false;
        for k in 0..n.items().len() {
            let s = &n.items()[k];
            let Body::Ink { points, nib, color } = &s.body else { continue };
            if kit.rub_marker && *nib != Nib::Marker {
                continue;
            }
            let [mx, my] = s.middle();
            let y = y - gap.shift(s.question, mx, my);
            if !s.alive || !s.touches(x, y, reach) {
                continue;
            }
            let pieces = if kit.rub {
                match shapes::rub(points, x, y, reach) {
                    Some(v) => v.into_iter().map(|p| Item { question: s.question, reading: s.reading, heard: s.heard, ..Item::ink(p, *nib, *color) }).collect(),
                    None => continue,
                }
            } else {
                Vec::new()
            };
            n.items_ink_mut()[k].alive = false;
            hit = true;
            match made.iter().position(|&m| m == k) {
                Some(at) => {
                    made.remove(at);
                }
                None => gone.push(k),
            }
            for piece in pieces {
                made.push(n.items().len());
                n.items_ink_mut().push(piece);
            }
        }
        hit
    }

    /// Holding the pen still at the end of a stroke tidies it into a shape.
    pub(crate) fn hold_shape(&mut self, after: f64) {
        let now = self.now;
        if let Some((_, Live::Draw { points, still, held, nib, .. })) = &mut self.live {
            if !*held && *nib != Nib::Marker && now >= still.2 + after {
                if let Some(s) = shapes::tidy(points) {
                    *points = s;
                    *held = true;
                    self.live_ribbon = None;
                } else {
                    still.2 = f64::INFINITY;
                }
                self.dirty = true;
            }
        }
    }

    /// Finishes a drag or a rub that has already changed the note, before
    /// a button changes it too: undo steps only line up one after another.
    pub(crate) fn settle(&mut self) {
        if matches!(self.live, Some((_, Live::Grab { .. } | Live::Erase { .. }))) {
            self.end();
        }
    }

    /// Drops whatever the pen was doing.
    pub(crate) fn cancel(&mut self) {
        let Some((_, live)) = self.live.take() else { return };
        self.live_ribbon = None;
        self.chrome_at = Some(self.now);
        if let Some(n) = self.note_mut() {
            let items = n.items_ink_mut();
            match live {
                Live::Erase { gone, made, .. } => {
                    gone.iter().for_each(|&i| {
                        if let Some(it) = items.get_mut(i) {
                            it.alive = true;
                        }
                    });
                    made.iter().for_each(|&i| {
                        if let Some(it) = items.get_mut(i) {
                            it.alive = false;
                        }
                    });
                }
                Live::Grab { before, .. } => before.into_iter().for_each(|(i, b)| {
                    if let Some(it) = items.get_mut(i) {
                        *it = b;
                    }
                }),
                _ => {}
            }
        }
        self.selection = None;
        self.ink_changed();
    }

    pub(crate) fn end(&mut self) {
        let Some((_, live)) = self.live.take() else { return };
        self.live_ribbon = None;
        self.chrome_at = Some(self.now + CHROME_BACK);
        let (kit, tool, neaten) = (self.shelf.kit, self.tool, self.shelf.prefs.neaten);
        let heard = self.recording.and_then(|(id, since)| since.map(|since| (id, (self.now - since) as f32)));
        if let Live::Grow { q, from, to } = &live {
            let extra = (to[1] - from[1]).clamp(0.0, crate::room::ROOM_MAX);
            if extra >= 8.0 {
                self.add_room(*q, extra);
            } else {
                // The grip is not paper, so a stroke there is not ink;
                // say what it does rather than drop it silently.
                self.say("Drag the grip down to make room.");
            }
            return;
        }
        let div_kind = self.div_kind;
        let reader_on = self.reader_active();
        let Some(n) = self.note_mut() else { return };
        let mut drag_note: Option<String> = None;
        let mut drag_question: Option<usize> = None;
        match live {
            Live::Draw { mut points, start, nib, color, dy, held, .. } => {
                if tool == Tool::Shape && nib != Nib::Marker {
                    points = shapes::tidy(&points).unwrap_or(points);
                } else if tool == Tool::Pen && nib != Nib::Marker && !held {
                    // A shape held into place is already as neat as it gets.
                    points = crate::neaten::neaten(&points, neaten);
                }
                let mut s = Item { heard, ..Item::ink(points, nib, color) };
                s.shift(0.0, -dy);
                let (id, cramped) = n.add_drawn_ink(s, start);
                if reader_on && tool == Tool::Pen && nib != Nib::Marker {
                    let page = page_at(start[1]);
                    let blank_page = !n.pages.get(page).is_some_and(|p| p.back.is_some());
                    if blank_page && n.items()[id].question.is_none() && !n.has_manual_question_on(page) {
                        let (q, created) = n.ensure_auto_region(page);
                        if n.items()[id].question.is_none() {
                            n.items_mut()[id].question = Some(q);
                        }
                        if created {
                            drag_question = Some(q);
                        }
                    }
                }
                self.ink_changed();
                if cramped {
                    self.say("No room in this question. Undo or move your ink.");
                }
                if nib != Nib::Marker && tool == Tool::Pen {
                    self.drew(id);
                }
            }
            Live::Shape { from, to } => {
                if (from[0] - to[0]).hypot(from[1] - to[1]) > 8.0 {
                    let r = SIZES[kit.sizes[kit.nib as usize % 4] as usize];
                    let parts = shapes::stretch(kit.shape, from, to, r);
                    let ids = parts.into_iter().map(|p| n.place(Item::ink(p, Nib::Ball, kit.color))).collect();
                    n.record(Undo::Flip(ids));
                    self.ink_changed();
                }
            }
            Live::Erase { mut gone, made, .. } => {
                gone.extend(made);
                if !gone.is_empty() {
                    n.record(Undo::Flip(gone));
                    self.ink_changed();
                }
            }
            Live::Grab { before, .. } => {
                if before.iter().all(|(i, _)| *i < n.items().len())
                    && before.iter().any(|(i, b)| n.items()[*i] != *b)
                {
                    n.record(Undo::Swap(before));
                    n.adopt();
                    n.cover();
                    self.ink_changed();
                }
                self.chrome_at = (self.chrome.to == 0.0).then_some(self.now);
            }
            Live::Loop(path) => self.lasso(&path),
            Live::Words { from } => {
                self.chrome_at = (self.chrome.to == 0.0).then_some(self.now);
                let [x, y] = self.camera.to_world(from[0], from[1]);
                if !self.tick_at(x, y) {
                    self.words_at(x, y);
                }
            }
            Live::Frame { from, to } => {
                // A drag wholly inside an existing question places the
                // long-division scaffold there instead of boxing a new
                // question: the rectangle the user chose is the verified
                // source of every cell role (CHK-10). Dragging the same
                // rectangle again removes it; either way it is one undo
                // step, and the changed stamp schedules a re-read.
                let drag = crate::draw::rect(from[0].min(to[0]), from[1].min(to[1]), (from[0] - to[0]).abs(), (from[1] - to[1]).abs());
                let host = n.alive().find(|&q| {
                    let f = n.questions[q].frame;
                    !n.questions[q].auto
                        && f.x <= drag.x
                        && f.y <= drag.y
                        && drag.right() <= f.right()
                        && drag.bottom() <= f.bottom()
                });
                match host {
                    Some(q) => {
                        let frame = n.questions[q].frame;
                        let rel = crate::draw::rect(drag.x - frame.x, drag.y - frame.y, drag.w, drag.h);
                        let (min_w, min_h) = crate::scaffold::DivScaffold::min_size(div_kind);
                        if n.questions[q].script.is_some() {
                            drag_note = Some("A division scaffold cannot go on a worksheet question.".into());
                        } else if drag.w < min_w || drag.h < min_h {
                            drag_note = Some("That space is too small for a division scaffold. Drag a taller box.".into());
                        } else {
                            let old = n.keep();
                            let same = n.questions[q].division.is_some_and(|d| {
                                (d.rel.x - rel.x).abs() < 2.0
                                    && (d.rel.y - rel.y).abs() < 2.0
                                    && (d.rel.w - rel.w).abs() < 2.0
                                    && (d.rel.h - rel.h).abs() < 2.0
                            });
                            n.questions[q].division = if same {
                                None
                            } else {
                                Some(crate::scaffold::DivScaffold { kind: div_kind, rel })
                            };
                            n.changed_since(old);
                            drag_question = Some(q);
                            drag_note = Some(if same {
                                "Division scaffold removed.".into()
                            } else {
                                "Division scaffold placed. Write the divisor, dividend and quotient in their cells.".into()
                            });
                        }
                    }
                    None => {
                        if let Some(q) = n.frame(Self::framed(from, to)) {
                            drag_question = Some(q);
                        }
                    }
                }
            }
            // Handled above, where the note is not borrowed yet.
            Live::Grow { .. } => {}
        }
        if let Some(q) = drag_question {
            self.question_ink_changed(q);
        }
        if let Some(message) = drag_note {
            self.say(&message);
        }
    }

    /// The box a Question drag makes. A bare tap makes a full-width one.
    pub(crate) fn framed(a: [f32; 2], b: [f32; 2]) -> Rect {
        let grid = |v: f32| (v / 12.0).round() * 12.0;
        let top = (a[1].min(b[1]) / STRIDE).floor().max(0.0) * STRIDE + 24.0;
        if (a[0] - b[0]).hypot(a[1] - b[1]) < 24.0 {
            return rect(48.0, grid(a[1]).max(top), PAGE_W - 96.0, 240.0);
        }
        let x = grid(a[0].min(b[0]).clamp(24.0, PAGE_W - 220.0));
        let y = grid(a[1].min(b[1])).max(top);
        rect(x, y, grid((a[0] - b[0]).abs()).max(192.0).min(PAGE_W - 24.0 - x), grid((a[1] - b[1]).abs()).max(120.0))
    }

    // ---- selecting ----

    pub(crate) fn lasso(&mut self, path: &[[f32; 2]]) {
        let Some(n) = self.note() else { return };
        let (first, last) = (path[0], path[path.len() - 1]);
        let mut b = rect(first[0], first[1], 0.0, 0.0);
        path.iter().for_each(|p| b = b.union(&rect(p[0], p[1], 0.0, 0.0)));
        let alive = (0..n.items().len()).filter(|&i| n.items()[i].alive);
        let ids: Vec<usize> = if b.w.max(b.h) * self.camera.zoom < 10.0 {
            // A tap takes the top thing under it.
            alive.rev().find(|&i| n.items()[i].touches(first[0], first[1], 10.0)).into_iter().collect()
        } else {
            let corners = [first, [last[0], first[1]], last, [first[0], last[1]]];
            let ring: &[[f32; 2]] = if self.shelf.kit.lasso_box { &corners } else { path };
            let inside = |x: f32, y: f32| {
                (0..ring.len()).fold(false, |odd, i| {
                    let (p, q) = (ring[i], ring[(i + 1) % ring.len()]);
                    odd ^ ((p[1] > y) != (q[1] > y) && x < (q[0] - p[0]) * (y - p[1]) / (q[1] - p[1]) + p[0])
                })
            };
            alive
                .filter(|&i| {
                    let s = &n.items()[i];
                    let [x, y] = s.middle();
                    match s.points() {
                        [] => inside(x, y),
                        p => p.iter().filter(|p| inside(p.x, p.y)).count() * 5 >= p.len() * 3,
                    }
                })
                .collect()
        };
        // What links a graph to its equation only goes along with the graph.
        let only = ids.iter().all(|&i| matches!(n.items()[i].body, Body::Link { .. }));
        let ids = if only { Vec::new() } else { ids };
        self.chrome_at = Some(self.now);
        self.select(ids);
    }

    pub(crate) fn select(&mut self, ids: Vec<usize>) {
        self.dirty = true;
        let Some(n) = self.note() else { return };
        let ids: Vec<usize> = ids.into_iter().filter(|&i| n.items().get(i).is_some_and(|it| it.alive)).collect();
        let mut b: Option<Rect> = None;
        for &i in &ids {
            let r = n.items()[i].bounds;
            b = Some(b.map_or(r, |b| b.union(&r)));
        }
        self.selection = if ids.is_empty() { None } else { b.map(|bounds| Selection { ids, bounds }) };
    }

    /// Copies live items, or leaves the existing clipboard alone if none remain.
    pub(crate) fn copy_selected(&mut self) -> bool {
        let (Some(s), Some(n)) = (&self.selection, self.note()) else { return false };
        let copied: Vec<Item> = s
            .ids
            .iter()
            .filter(|&&i| n.items().get(i).is_some_and(|it| it.alive))
            .map(|&i| Item { reading: None, question: None, heard: None, ..n.items()[i].clone() })
            .collect();
        if copied.is_empty() {
            return false;
        }
        self.clipboard = copied;
        true
    }

    pub(crate) fn delete_selected(&mut self) {
        let Some(s) = self.selection.take() else { return };
        if let Some(n) = self.note_mut() {
            let ids: Vec<usize> = s.ids.into_iter().filter(|&i| n.items().get(i).is_some_and(|it| it.alive)).collect();
            if ids.is_empty() {
                return;
            }
            let items = n.items_mut();
            ids.iter().for_each(|&i| items[i].alive = false);
            n.record(Undo::Flip(ids));
        }
        self.ink_changed();
    }

    pub(crate) fn recolor(&mut self, c: Rgba) {
        let Some(s) = &self.selection else { return };
        let ids: Vec<usize> = {
            let Some(n) = self.note() else { return };
            s.ids.iter().copied().filter(|&i| n.items().get(i).is_some_and(|it| it.alive)).collect()
        };
        if ids.is_empty() {
            return;
        }
        if let Some(n) = self.note_mut() {
            let before = ids.iter().map(|&i| (i, n.items()[i].clone())).collect();
            let items = n.items_ink_mut();
            ids.iter().for_each(|&i| items[i].recolor(c));
            n.record(Undo::Swap(before));
        }
        self.ink_changed();
    }

    /// Aligns the baselines of the selected handwritten lines, when the
    /// grouping and the distances are unambiguous. One undo step, and only
    /// existing points move: nothing becomes text and nothing is added.
    pub fn tidy_selection(&mut self) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        let Some(s) = &self.selection else { return false };
        let ids = s.ids.clone();
        let items: Vec<(usize, &Item)> = ids
            .iter()
            .filter_map(|&k| Some((k, self.notes.get(i)?.items().get(k).filter(|it| it.alive && it.is_writing())?)))
            .collect();
        let moves = crate::clean::tidy(&items);
        if moves.is_empty() {
            return false;
        }
        let n = &mut self.notes[i];
        let before = moves.iter().map(|(k, _)| (*k, n.items()[*k].clone())).collect();
        let items = n.items_ink_mut();
        for (k, points) in moves {
            items[k].retrace(points);
        }
        n.record(Undo::Swap(before));
        self.select(ids);
        self.ink_changed();
        true
    }

    /// Puts the clipboard's middle at `at`, or moves it by `at`.
    pub(crate) fn paste(&mut self, at: [f32; 2], by: bool) {
        let Some(first) = self.clipboard.first() else { return };
        let mut b = first.bounds;
        self.clipboard.iter().for_each(|i| b = b.union(&i.bounds));
        let (dx, dy) = if by { (at[0], at[1]) } else { (at[0] - b.x - b.w / 2.0, at[1] - b.y - b.h / 2.0) };
        let items = self.clipboard.clone();
        let Some(n) = self.note_mut() else { return };
        let ids: Vec<usize> = items
            .into_iter()
            .map(|mut i| {
                i.shift(dx, dy);
                n.place(i)
            })
            .collect();
        n.record(Undo::Flip(ids.clone()));
        self.ink_changed();
        self.tool = Tool::Lasso;
        self.select(ids);
    }

    // ---- text boxes ----

    /// Edits the text box here, or starts one.
    pub(crate) fn words_at(&mut self, x: f32, y: f32) {
        self.words_edit_at(x, y, None);
    }

    /// Edits a text box with the caret at a character, or at the end.
    pub(crate) fn words_edit_at(&mut self, x: f32, y: f32, caret: Option<usize>) {
        let old = self.note().and_then(|n| {
            (0..n.items().len()).rev().find(|&i| n.items()[i].alive && matches!(n.items()[i].body, Body::Words { .. }) && n.items()[i].bounds.grow(8.0).has(x, y))
        });
        self.edit_words(old, x, y, caret);
    }

    /// Edits the text box `old`, or a new one here.
    pub(crate) fn edit_words(&mut self, old: Option<usize>, x: f32, y: f32, caret: Option<usize>) {
        // Editing and a card cannot both own the same paragraph.
        if self.word_hint.take().is_some() {
            self.hint_open.go(0.0, self.now, 0.25);
        }
        let kit = self.shelf.kit;
        let size = WORD_SIZES[kit.words as usize];
        let Some(n) = self.note_mut() else { return };
        let (k, was) = match old {
            Some(k) => (k, Some(Box::new(n.items()[k].clone()))),
            None => {
                let x = x.clamp(16.0, PAGE_W - 160.0);
                let bounds = rect(x, y - size * 0.7, (PAGE_W - 32.0 - x).min(560.0), size * LEAD);
                let body = Body::Words { text: String::new(), size, color: kit.color, look: kit.look, ticks: 0 };
                (n.place(Item::new(body, bounds)), None)
            }
        };
        let Body::Words { text, .. } = &n.items()[k].body else { return };
        let text = text.clone();
        let caret = caret.unwrap_or_else(|| text.chars().count());
        self.type_into_at(Field::Words(k, was), text, caret);
        self.show_caret(0.12);
    }

    /// Keeps the line being typed clear of the on-screen keyboard, moving it
    /// up with `room` below it, in window heights, and of the tools, which go
    /// to the top to get out of its way. Nothing moves under a writing pen.
    fn show_caret(&mut self, room: f32) {
        let Some(Typing { field: Field::Words(k, _), caret, .. }) = &self.typing else { return };
        let Some(item) = self.note().and_then(|n| n.items().get(*k)).filter(|_| self.live.is_none()) else { return };
        let Body::Words { text, size, look, .. } = &item.body else { return };
        let (_, y) = words::caret_spot(&self.scene.text, text, *size, look, &item.bounds, *caret);
        let at = y * self.camera.zoom + self.camera.y;
        let low = self.h * 0.46 - size * LEAD * self.camera.zoom;
        let clear = self.head() + self.foot() + 24.0;
        if at > low {
            self.camera.y -= at - (low - self.h * room).max(clear);
        } else if at < clear {
            self.camera.y += clear - at;
        }
    }

    pub(crate) fn set_words(&mut self, k: usize, new: String) {
        let Screen::Note(i) = self.screen else { return };
        let Some(item) = self.notes[i].items_mut().get_mut(k) else { return };
        if let Body::Words { text, size, look, ticks, .. } = &mut item.body {
            *text = new;
            let lines = text.split('\n').count() as u32;
            // Lines that went take their ticks with them.
            *ticks &= u64::MAX.checked_shr(64u32.saturating_sub(lines)).unwrap_or(0);
            item.bounds.h = words::runs(&self.scene.text, text, *size, look, *ticks, item.bounds.w, false).len() as f32 * *size * LEAD;
        }
        self.notes[i].cover();
        self.touch(i);
        self.show_caret(0.0);
    }

    /// What was made from an equation changes when it does.
    fn follow(n: &mut Note, swap: &mut Vec<(usize, Item)>) {
        let (k, was) = &swap[0];
        let (Body::Words { text: old, .. }, Body::Words { text: new, .. }) = (&was.body, &n.items()[*k].body) else { return };
        let (old, new, page) = (old.trim().to_string(), new.trim().to_string(), page_at(was.bounds.y));
        if old == new || Formula::read(&new).is_none() {
            return;
        }
        for (i, item) in n.items_mut().iter_mut().enumerate().filter(|(_, i)| i.alive && page_at(i.bounds.y) == page) {
            let before = item.clone();
            let b = item.bounds;
            match &mut item.body {
                Body::Graph(g) if g.text == old => g.retitle(&new, b),
                Body::Link { text, .. } if *text == old => *text = new.clone(),
                _ => continue,
            }
            swap.push((i, before));
        }
    }

    /// Ticks the checklist box here, if there is one.
    pub(crate) fn tick_at(&mut self, x: f32, y: f32) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        let n = &mut self.notes[i];
        let t = &self.scene.text;
        let found = (0..n.items().len()).rev().filter(|&k| n.items()[k].alive).find_map(|k| match &n.items()[k].body {
            Body::Words { text, size, look, .. } => words::check_at(t, text, *size, look, &n.items()[k].bounds, x, y).map(|line| (k, line)),
            _ => None,
        });
        let Some((k, line)) = found else { return false };
        let was = n.items()[k].clone();
        if let Body::Words { ticks, .. } = &mut n.items_ink_mut()[k].body {
            *ticks ^= 1 << line;
        }
        n.record(Undo::Swap(vec![(k, was)]));
        self.ink_changed();
        true
    }

    /// Applies the tool's size, weight and colour to the box being edited.
    pub(crate) fn style_words(&mut self) {
        let kit = self.shelf.kit;
        let Some(Typing { field: Field::Words(k, _), text, .. }) = &self.typing else { return };
        let (k, text) = (*k, text.clone());
        if let Some(Body::Words { size, color, look, .. }) = self.note_mut().and_then(|n| n.items_mut().get_mut(k)).map(|i| &mut i.body) {
            (*size, *color, *look) = (WORD_SIZES[kit.words as usize], kit.color, kit.look);
        }
        self.set_words(k, text);
    }

    pub(crate) fn finish_words(&mut self, k: usize, was: Option<Box<Item>>, empty: bool) {
        let Some(n) = self.note_mut() else { return };
        if k >= n.items().len() {
            return;
        }
        match was {
            None if empty => n.items_mut()[k].alive = false,
            None => n.record(Undo::Flip(vec![k])),
            Some(w) if empty => {
                // Keep the original item in the Swap entry so Undo restores the
                // text that was cleared rather than reviving an empty box.
                n.items_mut()[k].alive = false;
                n.record(Undo::Swap(vec![(k, *w)]));
            }
            Some(w) if *w != n.items()[k] => {
                let mut swap = vec![(k, *w)];
                Self::follow(n, &mut swap);
                n.record(Undo::Swap(swap));
            }
            Some(_) => return,
        }
        self.ink_changed();
    }
}
